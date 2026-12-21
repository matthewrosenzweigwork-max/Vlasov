module

public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Impl.LaneM.Packet.BoundaryDeriv
public import KineticRiesz.Impl.LaneY.Packet.BStarKernel
public import KineticRiesz.Impl.LaneY.Packet.BStarNorms
public import KineticRiesz.Impl.LaneY.Packet.BStarSteps
public import KineticRiesz.Impl.LaneY.Packet.BStarAbstract

/-! # lem:packet S-C3 (`b_star_absorption`): the boundary-map bounds `b_k^*` (source l.7399-7426, node P11)
Author: Lane Y (Claude Sonnet 5.5), 2026-12-16. Integration owner: H. Reviewer: Q.
Plan: Workers/H/notes/P12_P16_SPLIT.txt (S-C3; Amendments 1-8); statement record: Workers/Y/notes/SC3_STATEMENT.txt.
Input: the S-C2 identities `KineticRiesz.Impl.LaneM.Packet.boundary_deriv_identities_conformal` (staged, R313, Q PASS-WITH-NOTES),
the staged P4 kernel bound `G_τ ≤ τ - u` (through `greenKernel_le`) and the staged P1 integral `∫_0^u (1-v)^(s-1-δ) dv ≤ 1/(s-δ)`.

Setting: `Z_u(ξ) = Y_u(ξ, W(ξ,y))` with `Z'' = λ (1-u)^(s-2) E_u(Z_u)`, `Z_0 = ξ`, `Z_τ = y`, `0 < τ < 1`, `Z`, `E` jointly `C³` on `[0,τ] × Pos d`
(the hypotheses of S-C2), and `‖D^j E_v‖ ≤ M (1-v)^(-δ)` for `j = 1, 2, 3` (source l.7332-7340; `M` absorbs the source's constant `C`).
For fixed `ξ` put `b^*[g] = sup_{0 ≤ u < τ} g(u)/(τ-u)` (`bStar`).
* `b_star_inequalities`: the four sups are FINITE (proved, no finiteness hypothesis) and satisfy the three inequalities of l.7409-7419, with the
  explicit absolute constant `C = 3`, `ε = |λ| M/(s-δ)`:  `bs ≤ 3ε (bs + 1/τ)`, `bs ≤ 3ε b1`, `b1 ≤ bs + 1/τ`, `b2 ≤ 3ε (b2 + b1²)`,
  `b3 ≤ 3ε (b3 + b1³ + b1 b2)`, where `bs` is the SHIFTED first sup (`‖D Z_u - (1-u/τ) I‖/(τ-u)`) and `b1` is the source's `b_1^* = sup ‖D Z_u‖/(τ-u)`.
* `b_star_absorption`: for `1/2 ≤ τ < 1` and `3|λ|M/(s-δ) ≤ 1/2` (the source's "C_M λ small"), `D Z_u = (1-u/τ)(I + R)` with `‖R‖ ≤ 6|λ|M/(s-δ)` and
  `‖D²Z_u‖ + ‖D³Z_u‖ ≤ 864 |λ| M/(s-δ) (τ-u)` for all `u ∈ [0,τ]` (source `eq:boundarymap`). -/

set_option autoImplicit false

public section

open Set MeasureTheory intervalIntegral

namespace KineticRiesz.Impl.LaneY.Packet

open KineticRiesz.Impl.LaneM.Packet (boundary_deriv_identities_conformal bd_slice_iteratedFDeriv_continuousOn
  bd_continuousOn_fderiv)

/-- `0 • L = 0` for a continuous linear map (the generic `zero_smul` does not unify with `ContinuousLinearMap.instSMul` here). -/
theorem zero_smul_clm {d : ℕ} (L : Pos d →L[ℝ] Pos d) : (0 : ℝ) • L = 0 := by
  ext x
  simp

/-- **S-C3, part 1.**  Finiteness of the four sups `b^*` and the three absorption inequalities (source l.7405-7419). -/
theorem b_star_inequalities {d : ℕ} {τ s δ lam M : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (hδ : δ < s)
    {y : Pos d} {Z E : ℝ → Pos d → Pos d}
    (hZ : ContDiffOn ℝ 3 (fun p : ℝ × Pos d => Z p.1 p.2) (Icc 0 τ ×ˢ univ))
    (hE : ContDiffOn ℝ 3 (fun p : ℝ × Pos d => E p.1 p.2) (Icc 0 τ ×ˢ univ))
    (hode : ∀ ξ : Pos d, ∀ u ∈ Icc (0 : ℝ) τ,
      derivWithin (derivWithin (fun w => Z w ξ) (Icc 0 τ)) (Icc 0 τ) u =
        (lam * (1 - u) ^ (s - 2)) • E u (Z u ξ))
    (h0 : ∀ ξ : Pos d, Z 0 ξ = ξ) (hτy : ∀ ξ : Pos d, Z τ ξ = y)
    (hEb : ∀ v ∈ Icc (0 : ℝ) τ, ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ x : Pos d,
      ‖iteratedFDeriv ℝ j (E v) x‖ ≤ M * (1 - v) ^ (-δ)) (ξ : Pos d) :
    BddAbove (gapQuotSet τ (fun u => ‖fderiv ℝ (Z u) ξ - (1 - u / τ) • ContinuousLinearMap.id ℝ (Pos d)‖)) ∧
    BddAbove (gapQuotSet τ (fun u => ‖fderiv ℝ (Z u) ξ‖)) ∧
    BddAbove (gapQuotSet τ (fun u => ‖iteratedFDeriv ℝ 2 (Z u) ξ‖)) ∧
    BddAbove (gapQuotSet τ (fun u => ‖iteratedFDeriv ℝ 3 (Z u) ξ‖)) ∧
    bStar τ (fun u => ‖fderiv ℝ (Z u) ξ - (1 - u / τ) • ContinuousLinearMap.id ℝ (Pos d)‖) ≤
      3 * |lam| * M / (s - δ) * (bStar τ (fun u => ‖fderiv ℝ (Z u) ξ - (1 - u / τ) • ContinuousLinearMap.id ℝ (Pos d)‖) + 1 / τ) ∧
    bStar τ (fun u => ‖fderiv ℝ (Z u) ξ - (1 - u / τ) • ContinuousLinearMap.id ℝ (Pos d)‖) ≤
      3 * |lam| * M / (s - δ) * bStar τ (fun u => ‖fderiv ℝ (Z u) ξ‖) ∧
    bStar τ (fun u => ‖fderiv ℝ (Z u) ξ‖) ≤
      bStar τ (fun u => ‖fderiv ℝ (Z u) ξ - (1 - u / τ) • ContinuousLinearMap.id ℝ (Pos d)‖) + 1 / τ ∧
    bStar τ (fun u => ‖iteratedFDeriv ℝ 2 (Z u) ξ‖) ≤
      3 * |lam| * M / (s - δ) * (bStar τ (fun u => ‖iteratedFDeriv ℝ 2 (Z u) ξ‖) +
        bStar τ (fun u => ‖fderiv ℝ (Z u) ξ‖) ^ 2) ∧
    bStar τ (fun u => ‖iteratedFDeriv ℝ 3 (Z u) ξ‖) ≤
      3 * |lam| * M / (s - δ) * (bStar τ (fun u => ‖iteratedFDeriv ℝ 3 (Z u) ξ‖) +
        bStar τ (fun u => ‖fderiv ℝ (Z u) ξ‖) ^ 3 +
        bStar τ (fun u => ‖fderiv ℝ (Z u) ξ‖) * bStar τ (fun u => ‖iteratedFDeriv ℝ 2 (Z u) ξ‖)) := by
  have hM0 : 0 ≤ M := M_nonneg_of_bound hτ hEb
  have hF1 : ∀ v ∈ Icc (0 : ℝ) τ, ‖fderiv ℝ (E v) (Z v ξ)‖ ≤ M * (1 - v) ^ (-δ) := fun v hv => by
    simpa using hEb v hv 1 le_rfl (by norm_num) (Z v ξ)
  have hF2 : ∀ v ∈ Icc (0 : ℝ) τ, ‖iteratedFDeriv ℝ 2 (E v) (Z v ξ)‖ ≤ M * (1 - v) ^ (-δ) :=
    fun v hv => hEb v hv 2 (by norm_num) (by norm_num) _
  have hF3 : ∀ v ∈ Icc (0 : ℝ) τ, ‖iteratedFDeriv ℝ 3 (E v) (Z v ξ)‖ ≤ M * (1 - v) ^ (-δ) :=
    fun v hv => hEb v hv 3 (by norm_num) (by norm_num) _
  have hid := boundary_deriv_identities_conformal (s := s) (lam := lam) hτ hτ1 hZ hE hode h0 hτy
  obtain ⟨hD1τ, hD2τ, hD3τ⟩ := deriv_zero_at_tau hτy ξ
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) τ) := uniqueDiffOn_Icc hτ
  have hZ3 : ContDiffOn ℝ ((3 : ℕ) : WithTop ℕ∞) (fun p : ℝ × Pos d => Z p.1 p.2) (Icc 0 τ ×ˢ univ) := by
    exact_mod_cast hZ
  have hcj : ∀ j : ℕ, j ≤ 3 → ContinuousOn (fun v => iteratedFDeriv ℝ j (Z v) ξ) (Icc 0 τ) :=
    fun j hj => (bd_slice_iteratedFDeriv_continuousOn hU j hj hZ3).comp
      (f := fun v : ℝ => (v, ξ)) (continuousOn_id.prodMk continuousOn_const)
      (fun v hv => ⟨hv, mem_univ ξ⟩)
  have hc1 : ContinuousOn (fun u => ‖fderiv ℝ (Z u) ξ‖) (Icc 0 τ) :=
    (((bd_continuousOn_fderiv (bd_slice_iteratedFDeriv_continuousOn hU 1 (n := 3) (by norm_num) hZ3)).comp
      (f := fun v : ℝ => (v, ξ)) (continuousOn_id.prodMk continuousOn_const)
      (fun v hv => ⟨hv, mem_univ ξ⟩))).norm
  have hshift : ∀ u ∈ Ico (0 : ℝ) τ, ‖fderiv ℝ (Z u) ξ‖ / (τ - u) ≤
      ‖fderiv ℝ (Z u) ξ - (1 - u / τ) • ContinuousLinearMap.id ℝ (Pos d)‖ / (τ - u) + 1 / τ := by
    intro u hu
    have hpos : 0 < τ - u := by linarith [hu.2]
    have hc : 0 ≤ 1 - u / τ := by rw [sub_nonneg, div_le_one hτ]; exact hu.2.le
    have h := norm_le_shift_add (fderiv ℝ (Z u) ξ) hc
    have e : (1 - u / τ) / (τ - u) = 1 / τ := by
      have := hpos.ne'
      have := hτ.ne'
      field_simp
    calc ‖fderiv ℝ (Z u) ξ‖ / (τ - u)
        ≤ (‖fderiv ℝ (Z u) ξ - (1 - u / τ) • ContinuousLinearMap.id ℝ (Pos d)‖ + (1 - u / τ)) / (τ - u) :=
          div_le_div_of_nonneg_right h hpos.le
      _ = _ := by rw [add_div, e]
  exact absorption_scheme (g1s := fun u => ‖fderiv ℝ (Z u) ξ - (1 - u / τ) • ContinuousLinearMap.id ℝ (Pos d)‖)
    (g1 := fun u => ‖fderiv ℝ (Z u) ξ‖) (g2 := fun u => ‖iteratedFDeriv ℝ 2 (Z u) ξ‖)
    (g3 := fun u => ‖iteratedFDeriv ℝ 3 (Z u) ξ‖) hτ hτ1 hδ hM0
    (fun u => norm_nonneg _) (fun u => norm_nonneg _) (fun u => norm_nonneg _) (fun u => norm_nonneg _)
    (by show ‖fderiv ℝ (Z τ) ξ‖ ≤ 0; rw [hD1τ, norm_zero])
    (by show ‖iteratedFDeriv ℝ 2 (Z τ) ξ‖ ≤ 0; rw [hD2τ, norm_zero])
    (by show ‖iteratedFDeriv ℝ 3 (Z τ) ξ‖ ≤ 0; rw [hD3τ, norm_zero])
    hc1 (hcj 2 (by norm_num)).norm (hcj 3 (by norm_num)).norm hshift
    (step1 hτ hτ1 ξ hF1 fun u hu => (hid u hu ξ).1)
    (step2 hτ hτ1 hM0 ξ hF1 hF2 fun u hu => (hid u hu ξ).2.1)
    (step3 hτ hτ1 hM0 ξ hF1 hF2 hF3 fun u hu => (hid u hu ξ).2.2)

/-- **S-C3 (`b_star_absorption`), part 2: the boundary-map bounds `eq:boundarymap`** (source l.7399-7426).
For `1/2 ≤ τ < 1` and `3|λ|M/(s-δ) ≤ 1/2` ("`C_M λ` small"): `D_ξ Z_u = (1-u/τ)(I + R)` with `‖R‖ ≤ 6|λ|M/(s-δ)` (the `O_M(λ)` term) and
`‖D²_ξ Z_u‖ + ‖D³_ξ Z_u‖ ≤ 864 |λ| M/(s-δ) (τ-u)` for every `u ∈ [0,τ]`. -/
theorem b_star_absorption {d : ℕ} {τ s δ lam M : ℝ} (hτ2 : 1 / 2 ≤ τ) (hτ1 : τ < 1) (hδ : δ < s)
    (hsmall : 3 * |lam| * M / (s - δ) ≤ 1 / 2)
    {y : Pos d} {Z E : ℝ → Pos d → Pos d}
    (hZ : ContDiffOn ℝ 3 (fun p : ℝ × Pos d => Z p.1 p.2) (Icc 0 τ ×ˢ univ))
    (hE : ContDiffOn ℝ 3 (fun p : ℝ × Pos d => E p.1 p.2) (Icc 0 τ ×ˢ univ))
    (hode : ∀ ξ : Pos d, ∀ u ∈ Icc (0 : ℝ) τ,
      derivWithin (derivWithin (fun w => Z w ξ) (Icc 0 τ)) (Icc 0 τ) u =
        (lam * (1 - u) ^ (s - 2)) • E u (Z u ξ))
    (h0 : ∀ ξ : Pos d, Z 0 ξ = ξ) (hτy : ∀ ξ : Pos d, Z τ ξ = y)
    (hEb : ∀ v ∈ Icc (0 : ℝ) τ, ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ x : Pos d,
      ‖iteratedFDeriv ℝ j (E v) x‖ ≤ M * (1 - v) ^ (-δ)) (ξ : Pos d) :
    ∀ u ∈ Icc (0 : ℝ) τ,
      (∃ R : Pos d →L[ℝ] Pos d, ‖R‖ ≤ 6 * |lam| * M / (s - δ) ∧
        fderiv ℝ (Z u) ξ = (1 - u / τ) • (ContinuousLinearMap.id ℝ (Pos d) + R)) ∧
      ‖iteratedFDeriv ℝ 2 (Z u) ξ‖ + ‖iteratedFDeriv ℝ 3 (Z u) ξ‖ ≤
        864 * |lam| * M / (s - δ) * (τ - u) := by
  have hτ : 0 < τ := by linarith
  obtain ⟨hbs_fin, hb1_fin, hb2_fin, hb3_fin, h1, h1a, h1b, h2, h3⟩ :=
    b_star_inequalities hτ hτ1 hδ hZ hE hode h0 hτy hEb ξ
  have hM0 : 0 ≤ M := M_nonneg_of_bound hτ hEb
  have hsδ : 0 < s - δ := sub_pos.mpr hδ
  obtain ⟨hD1τ, hD2τ, hD3τ⟩ := deriv_zero_at_tau hτy ξ
  have he0 : 0 ≤ 3 * |lam| * M / (s - δ) := div_nonneg (by positivity) hsδ.le
  have hbs0 := bStar_nonneg hτ hbs_fin (g := fun u => ‖fderiv ℝ (Z u) ξ - (1 - u / τ) • ContinuousLinearMap.id ℝ (Pos d)‖) fun u _ => norm_nonneg _
  have hb10 := bStar_nonneg hτ hb1_fin (g := fun u => ‖fderiv ℝ (Z u) ξ‖) fun u _ => norm_nonneg _
  have hb20 := bStar_nonneg hτ hb2_fin (g := fun u => ‖iteratedFDeriv ℝ 2 (Z u) ξ‖) fun u _ => norm_nonneg _
  have hb30 := bStar_nonneg hτ hb3_fin (g := fun u => ‖iteratedFDeriv ℝ 3 (Z u) ξ‖) fun u _ => norm_nonneg _
  obtain ⟨hr1, hr23⟩ := absorb_real he0 hsmall hτ2 hb10 hb20 hb30 h1a h1b h2 h3
  intro u hu
  refine ⟨?_, ?_⟩
  · rcases hu.2.lt_or_eq with hlt | heq
    · have hpos : 0 < 1 - u / τ := by rw [sub_pos, div_lt_one hτ]; exact hlt
      have hgs := le_bStar_mul hbs_fin
        (g := fun u => ‖fderiv ℝ (Z u) ξ - (1 - u / τ) • ContinuousLinearMap.id ℝ (Pos d)‖)
        (by show ‖fderiv ℝ (Z τ) ξ - (1 - τ / τ) • ContinuousLinearMap.id ℝ (Pos d)‖ ≤ 0
            rw [hD1τ, div_self hτ.ne', sub_self, zero_smul_clm, sub_zero, norm_zero]) hu
      refine ⟨(1 - u / τ)⁻¹ • (fderiv ℝ (Z u) ξ - (1 - u / τ) • ContinuousLinearMap.id ℝ (Pos d)), ?_, ?_⟩
      · rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le]
        have hτu : τ - u = τ * (1 - u / τ) := by field_simp
        have : ‖fderiv ℝ (Z u) ξ - (1 - u / τ) • ContinuousLinearMap.id ℝ (Pos d)‖ ≤
            bStar τ (fun u => ‖fderiv ℝ (Z u) ξ - (1 - u / τ) • ContinuousLinearMap.id ℝ (Pos d)‖) *
              (τ * (1 - u / τ)) := hτu ▸ hgs
        calc (1 - u / τ)⁻¹ * ‖fderiv ℝ (Z u) ξ - (1 - u / τ) • ContinuousLinearMap.id ℝ (Pos d)‖
            ≤ (1 - u / τ)⁻¹ * (bStar τ (fun u => ‖fderiv ℝ (Z u) ξ - (1 - u / τ) •
                ContinuousLinearMap.id ℝ (Pos d)‖) * (τ * (1 - u / τ))) :=
              mul_le_mul_of_nonneg_left this (inv_nonneg.2 hpos.le)
          _ = τ * bStar τ (fun u => ‖fderiv ℝ (Z u) ξ - (1 - u / τ) •
                ContinuousLinearMap.id ℝ (Pos d)‖) := by field_simp
          _ ≤ 2 * (3 * |lam| * M / (s - δ)) := hr1
          _ = 6 * |lam| * M / (s - δ) := by ring
      · rw [smul_add, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_sub_cancel]
    · refine ⟨0, ?_, ?_⟩
      · simp only [norm_zero]
        positivity
      · rw [heq, hD1τ, div_self hτ.ne', sub_self, zero_smul_clm]
  · have h2u := le_bStar_mul hb2_fin (g := fun u => ‖iteratedFDeriv ℝ 2 (Z u) ξ‖)
      (by show ‖iteratedFDeriv ℝ 2 (Z τ) ξ‖ ≤ 0; rw [hD2τ, norm_zero]) hu
    have h3u := le_bStar_mul hb3_fin (g := fun u => ‖iteratedFDeriv ℝ 3 (Z u) ξ‖)
      (by show ‖iteratedFDeriv ℝ 3 (Z τ) ξ‖ ≤ 0; rw [hD3τ, norm_zero]) hu
    have hτu : 0 ≤ τ - u := by linarith [hu.2]
    calc ‖iteratedFDeriv ℝ 2 (Z u) ξ‖ + ‖iteratedFDeriv ℝ 3 (Z u) ξ‖
        ≤ bStar τ (fun u => ‖iteratedFDeriv ℝ 2 (Z u) ξ‖) * (τ - u) +
          bStar τ (fun u => ‖iteratedFDeriv ℝ 3 (Z u) ξ‖) * (τ - u) := add_le_add h2u h3u
      _ = (bStar τ (fun u => ‖iteratedFDeriv ℝ 2 (Z u) ξ‖) +
          bStar τ (fun u => ‖iteratedFDeriv ℝ 3 (Z u) ξ‖)) * (τ - u) := by ring
      _ ≤ (288 * (3 * |lam| * M / (s - δ))) * (τ - u) := mul_le_mul_of_nonneg_right hr23 hτu
      _ = 864 * |lam| * M / (s - δ) * (τ - u) := by ring

end KineticRiesz.Impl.LaneY.Packet

end
