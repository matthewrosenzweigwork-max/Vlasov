module

public import KineticRiesz.Impl.LaneN.Packet.ZOverRC2Aux
public import KineticRiesz.Impl.LaneN.Packet.CkBMono
public import KineticRiesz.Impl.LaneY.Packet.BStarAbsorption

/-! # lem:packet S-C4 headline (`z_over_r_C2`, `z_over_r_packet_k`)
Author: Lane N (Haiku 5.5), 2026-12-16. Plan: Workers/N/notes/SC4_PLAN.txt (sha256 e0d5abdc...).
Consumes: S-C3 `KineticRiesz.Impl.LaneY.Packet.b_star_absorption` (Y, queued R373), auxiliaries L1-L4
(`ZOverRC2Aux`), and `CkB_mono` (N, queued R367).
PREMISE `hsmall4 : 12 * |lam| * M / (s - delta) <= 1` is an INTERNAL HELPER PREMISE (coordinator ruling recorded in
STATEMENT_DECISIONS). The consumer takes it inside its existential `lam0`: the lem:packet provider picks M first and
then lam small (P12_P16_SPLIT l.220/257), so no headline hypothesis is added. It is needed for invertibility:
S-C3's own `hsmall` only gives `||R|| <= 1`, and `(id + R)` need not be invertible then.
Output: for `r = tau - u > 0`, the map `xi |-> (tau - u)⁻¹ • D_xi Z_u` is `CkB 2 72`, and pointwise it is a unit whose
`Ring.inverse` has norm at most `72` (single K = 72, Q note N5). `z_over_r_packet_k` gives `CkB k 72` for `k <= 2`
via `CkB_mono`. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneN.Packet

theorem z_over_r_C2 {d : ℕ} {τ s δ lam M : ℝ} (hτ2 : 1 / 2 ≤ τ) (hτ1 : τ < 1) (hδ : δ < s)
    (hsmall4 : 12 * |lam| * M / (s - δ) ≤ 1)
    {y : Pos d} {Z E : ℝ → Pos d → Pos d}
    (hZ : ContDiffOn ℝ 3 (fun p : ℝ × Pos d => Z p.1 p.2) (Set.Icc 0 τ ×ˢ Set.univ))
    (hE : ContDiffOn ℝ 3 (fun p : ℝ × Pos d => E p.1 p.2) (Set.Icc 0 τ ×ˢ Set.univ))
    (hode : ∀ ξ : Pos d, ∀ u ∈ Set.Icc (0 : ℝ) τ,
      derivWithin (derivWithin (fun w => Z w ξ) (Set.Icc 0 τ)) (Set.Icc 0 τ) u =
        (lam * (1 - u) ^ (s - 2)) • E u (Z u ξ))
    (h0 : ∀ ξ : Pos d, Z 0 ξ = ξ) (hτy : ∀ ξ : Pos d, Z τ ξ = y)
    (hEb : ∀ v ∈ Set.Icc (0 : ℝ) τ, ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ x : Pos d,
      ‖iteratedFDeriv ℝ j (E v) x‖ ≤ M * (1 - v) ^ (-δ))
    {u : ℝ} (hu : u ∈ Set.Icc 0 τ) (hu' : u < τ) :
    CkB 2 72 (fun ξ : Pos d => (τ - u)⁻¹ • fderiv ℝ (Z u) ξ) ∧
      ∀ ξ : Pos d, IsUnit ((τ - u)⁻¹ • fderiv ℝ (Z u) ξ) ∧
        ‖Ring.inverse ((τ - u)⁻¹ • fderiv ℝ (Z u) ξ)‖ ≤ 72 := by
  have hτ : 0 < τ := by linarith
  have hτne : τ ≠ 0 := hτ.ne'
  have hτu : 0 < τ - u := sub_pos.mpr hu'
  have hne : τ - u ≠ 0 := hτu.ne'
  have hsmall : 3 * |lam| * M / (s - δ) ≤ 1 / 2 := by
    have e : 3 * |lam| * M / (s - δ) = (12 * |lam| * M / (s - δ)) / 4 := by ring
    rw [e]; linarith
  have hR6 : 6 * |lam| * M / (s - δ) ≤ 1 / 2 := by
    have e : 6 * |lam| * M / (s - δ) = (12 * |lam| * M / (s - δ)) / 2 := by ring
    rw [e]; linarith
  have h864 : 864 * |lam| * M / (s - δ) ≤ 72 := by
    have e : 864 * |lam| * M / (s - δ) = 72 * (12 * |lam| * M / (s - δ)) := by ring
    rw [e]; linarith
  have hbs : ∀ ξ : Pos d,
      (∃ R : Pos d →L[ℝ] Pos d, ‖R‖ ≤ 6 * |lam| * M / (s - δ) ∧
        fderiv ℝ (Z u) ξ = (1 - u / τ) • (ContinuousLinearMap.id ℝ (Pos d) + R)) ∧
      ‖iteratedFDeriv ℝ 2 (Z u) ξ‖ + ‖iteratedFDeriv ℝ 3 (Z u) ξ‖ ≤
        864 * |lam| * M / (s - δ) * (τ - u) :=
    fun ξ => KineticRiesz.Impl.LaneY.Packet.b_star_absorption hτ2 hτ1 hδ hsmall hZ hE hode h0 hτy hEb ξ u hu
  choose R hRn hRfd using fun ξ => (hbs ξ).1
  have hDb : ∀ ξ : Pos d, ‖iteratedFDeriv ℝ 2 (Z u) ξ‖ + ‖iteratedFDeriv ℝ 3 (Z u) ξ‖ ≤
      864 * |lam| * M / (s - δ) * (τ - u) := fun ξ => (hbs ξ).2
  have hk : (τ - u)⁻¹ * (1 - u / τ) = τ⁻¹ := by
    field_simp <;> ring
  have hQeq : ∀ ξ : Pos d, (τ - u)⁻¹ • fderiv ℝ (Z u) ξ = τ⁻¹ • (1 + R ξ) := by
    intro ξ
    rw [hRfd ξ, smul_smul, hk]
    rfl
  have hZu : ContDiff ℝ 3 (Z u) := contDiff_slice hZ hu
  have hnorm1 : ∀ ξ : Pos d, ‖(1 : Pos d →L[ℝ] Pos d) + R ξ‖ ≤ 3 / 2 := by
    intro ξ
    have h1 : ‖(1 : Pos d →L[ℝ] Pos d)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hRξ : ‖R ξ‖ ≤ 1 / 2 := le_trans (hRn ξ) hR6
    linarith [norm_add_le (1 : Pos d →L[ℝ] Pos d) (R ξ)]
  have hinvτ : τ⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hτ]; linarith
  have hCkB : CkB 2 72 (fun ξ : Pos d => (τ - u)⁻¹ • fderiv ℝ (Z u) ξ) := by
    refine ckB2_smul_fderiv hZu (τ - u)⁻¹ 72 ?_ ?_ ?_
    · intro ξ
      rw [hQeq ξ, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ)]
      nlinarith [mul_le_mul hinvτ (hnorm1 ξ) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
    · intro ξ
      have hc0 : 0 < (τ - u)⁻¹ := inv_pos.mpr hτu
      rw [abs_of_pos hc0]
      have hD2 : ‖iteratedFDeriv ℝ 2 (Z u) ξ‖ ≤ 864 * |lam| * M / (s - δ) * (τ - u) := by
        linarith [hDb ξ, norm_nonneg (iteratedFDeriv ℝ 3 (Z u) ξ)]
      have key : (τ - u)⁻¹ * (864 * |lam| * M / (s - δ) * (τ - u)) = 864 * |lam| * M / (s - δ) := by
        field_simp <;> ring
      calc (τ - u)⁻¹ * ‖iteratedFDeriv ℝ 2 (Z u) ξ‖
          ≤ (τ - u)⁻¹ * (864 * |lam| * M / (s - δ) * (τ - u)) :=
            mul_le_mul_of_nonneg_left hD2 hc0.le
        _ = 864 * |lam| * M / (s - δ) := key
        _ ≤ 72 := h864
    · intro ξ
      have hc0 : 0 < (τ - u)⁻¹ := inv_pos.mpr hτu
      rw [abs_of_pos hc0]
      have hD3 : ‖iteratedFDeriv ℝ 3 (Z u) ξ‖ ≤ 864 * |lam| * M / (s - δ) * (τ - u) := by
        linarith [hDb ξ, norm_nonneg (iteratedFDeriv ℝ 2 (Z u) ξ)]
      have key : (τ - u)⁻¹ * (864 * |lam| * M / (s - δ) * (τ - u)) = 864 * |lam| * M / (s - δ) := by
        field_simp <;> ring
      calc (τ - u)⁻¹ * ‖iteratedFDeriv ℝ 3 (Z u) ξ‖
          ≤ (τ - u)⁻¹ * (864 * |lam| * M / (s - δ) * (τ - u)) :=
            mul_le_mul_of_nonneg_left hD3 hc0.le
        _ = 864 * |lam| * M / (s - δ) := key
        _ ≤ 72 := h864
  have hunit : ∀ ξ : Pos d, IsUnit ((τ - u)⁻¹ • fderiv ℝ (Z u) ξ) ∧
      ‖Ring.inverse ((τ - u)⁻¹ • fderiv ℝ (Z u) ξ)‖ ≤ 72 := by
    intro ξ
    rw [hQeq ξ]
    have hT : ‖R ξ‖ ≤ 1 / 2 := le_trans (hRn ξ) hR6
    obtain ⟨hU, hW⟩ := inv_one_add_bound (R ξ) hT
    set w := Ring.inverse (1 + R ξ) with hw
    have hwL : w * (1 + R ξ) = 1 := Ring.inverse_mul_cancel _ hU
    have hwR : (1 + R ξ) * w = 1 := Ring.mul_inverse_cancel _ hU
    have hwRv : ∀ v : Pos d, (1 + R ξ) (w v) = v := fun v => by
      have h := congrArg (fun F : Pos d →L[ℝ] Pos d => F v) hwR
      simpa using h
    have hwLv : ∀ v : Pos d, w ((1 + R ξ) v) = v := fun v => by
      have h := congrArg (fun F : Pos d →L[ℝ] Pos d => F v) hwL
      simpa using h
    have hQv : (τ⁻¹ • (1 + R ξ)) * (τ • w) = 1 := by
      refine ContinuousLinearMap.ext fun v => ?_
      simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
        map_smul, ContinuousLinearMap.one_apply]
      rw [hwRv v, smul_smul, mul_inv_cancel₀ hτne, one_smul]
    have hvQ : (τ • w) * (τ⁻¹ • (1 + R ξ)) = 1 := by
      refine ContinuousLinearMap.ext fun v => ?_
      simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
        map_smul, ContinuousLinearMap.one_apply]
      rw [hwLv v, smul_smul, inv_mul_cancel₀ hτne, one_smul]
    have hUQ : IsUnit (τ⁻¹ • (1 + R ξ)) := ⟨⟨_, _, hQv, hvQ⟩, rfl⟩
    refine ⟨hUQ, ?_⟩
    have hinv : Ring.inverse (τ⁻¹ • (1 + R ξ)) = τ • w := by
      calc Ring.inverse (τ⁻¹ • (1 + R ξ))
          = Ring.inverse (τ⁻¹ • (1 + R ξ)) * ((τ⁻¹ • (1 + R ξ)) * (τ • w)) := by rw [hQv, mul_one]
        _ = (Ring.inverse (τ⁻¹ • (1 + R ξ)) * (τ⁻¹ • (1 + R ξ))) * (τ • w) := (mul_assoc _ _ _).symm
        _ = τ • w := by rw [Ring.inverse_mul_cancel _ hUQ, one_mul]
    rw [hinv, norm_smul, Real.norm_eq_abs, abs_of_pos hτ]
    have hw2 : ‖w‖ ≤ 2 := hW
    nlinarith [mul_nonneg (sub_nonneg.mpr hτ1.le) (norm_nonneg w), norm_nonneg w]
  exact ⟨hCkB, hunit⟩

/-- S-C4 corollary: `CkB k 72` for every `k <= 2` (Q note N5: the single K 72 for both the entries of `r B`
and the data; `CkB_mono` from Amendment 8 Q6(b)). -/
theorem z_over_r_packet_k {d : ℕ} {τ s δ lam M : ℝ} (hτ2 : 1 / 2 ≤ τ) (hτ1 : τ < 1) (hδ : δ < s)
    (hsmall4 : 12 * |lam| * M / (s - δ) ≤ 1)
    {y : Pos d} {Z E : ℝ → Pos d → Pos d}
    (hZ : ContDiffOn ℝ 3 (fun p : ℝ × Pos d => Z p.1 p.2) (Set.Icc 0 τ ×ˢ Set.univ))
    (hE : ContDiffOn ℝ 3 (fun p : ℝ × Pos d => E p.1 p.2) (Set.Icc 0 τ ×ˢ Set.univ))
    (hode : ∀ ξ : Pos d, ∀ u ∈ Set.Icc (0 : ℝ) τ,
      derivWithin (derivWithin (fun w => Z w ξ) (Set.Icc 0 τ)) (Set.Icc 0 τ) u =
        (lam * (1 - u) ^ (s - 2)) • E u (Z u ξ))
    (h0 : ∀ ξ : Pos d, Z 0 ξ = ξ) (hτy : ∀ ξ : Pos d, Z τ ξ = y)
    (hEb : ∀ v ∈ Set.Icc (0 : ℝ) τ, ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ x : Pos d,
      ‖iteratedFDeriv ℝ j (E v) x‖ ≤ M * (1 - v) ^ (-δ))
    {u : ℝ} (hu : u ∈ Set.Icc 0 τ) (hu' : u < τ) {k : ℕ} (hk : k ≤ 2) :
    CkB k 72 (fun ξ : Pos d => (τ - u)⁻¹ • fderiv ℝ (Z u) ξ) :=
  CkB_mono hk (z_over_r_C2 hτ2 hτ1 hδ hsmall4 hZ hE hode h0 hτy hEb hu hu').1

end KineticRiesz.Impl.LaneN.Packet

end
