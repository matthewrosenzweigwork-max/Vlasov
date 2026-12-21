module

public import KineticRiesz.Impl.LaneG.FailFiv5VarSmooth
public import KineticRiesz.Impl.LaneD.PairUnique

/-!
# [FLOW-CD] V5b helper: the chart parameter stays in the pair-parameter domain near a chart point (lane VA)

The chart parameter is `chartK σ e b u₀ c w = (‖w‖, b, A, B, u₀)` with `A = σ (cos θ n - sin θ ω)`,
`B = sin θ n + cos θ ω`, `n = w/‖w‖`, `ω = hhFrame e n c`, `θ = pairTheta 0 b ∈ (0, π/2)`.
If it lies in the domain `IsPairParamDomain 0` at one chart point `w₀` (so `A, B` orthonormal), then `ω₀` is a unit vector
orthogonal to `n₀`, hence `c` is a unit vector orthogonal to `e` (the Householder reflection `hhFrame e n` is an isometry
sending `n` to `-e`), `σ² = 1` and `2 ≤ d`; consequently the chart parameter lies in the domain at EVERY `w ≠ 0` with
`n + e ≠ 0`. This is what `V5b` needs on the enlarged set `fiv5SE`, which (unlike `fiv5SIn`) carries no unit/orthogonality
conditions on `c`. Reuse (provenance): staged `hhFrame`, `chartK`, `capRef`, `PairUnique.pairTheta_mem`. UNCONDITIONAL.
Author VA (Sonnet 5.5); reviewer R.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneVA

open Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.FailEnt
open scoped RealInnerProductSpace

variable {d : ℕ}

theorem norm_capRef (hd : 2 ≤ d) (σ : ℝ) : ‖capRef d σ‖ = 1 := by
  unfold capRef
  simp only [hd, ↓reduceDIte]
  split_ifs <;> simp

theorem norm_hhFrame {e n : Pos d} (hv : n + e ≠ 0) (c : Pos d) : ‖hhFrame e n c‖ = ‖c‖ := by
  unfold hhFrame
  set v := n + e with hvdef
  have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  have h : ‖c - ((2 * ⟪v, c⟫) / ‖v‖ ^ 2) • v‖ ^ 2 = ‖c‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_comm c v]
    field_simp
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem inner_hhFrame_self {e n : Pos d} (hn : ‖n‖ = 1) (he : ‖e‖ = 1) (hv : n + e ≠ 0) (c : Pos d) :
    ⟪hhFrame e n c, n⟫ = -⟪c, e⟫ := by
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hvv : ‖n + e‖ ^ 2 = 2 + 2 * ⟪n, e⟫ := by rw [norm_add_sq_real, hn, he]; ring
  have hv2 : 2 + 2 * ⟪n, e⟫ ≠ 0 := by
    rw [← hvv]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  have hvn : ⟪n + e, n⟫ = 1 + ⟪n, e⟫ := by rw [inner_add_left, hnn, real_inner_comm n e]
  have hvc : ⟪n + e, c⟫ = ⟪c, n⟫ + ⟪c, e⟫ := by
    rw [inner_add_left, real_inner_comm c n, real_inner_comm c e]
  unfold hhFrame
  rw [inner_sub_left, real_inner_smul_left, hvn, hvv, hvc]
  have h1 : (1 + ⟪n, e⟫) ≠ 0 := by intro h; apply hv2; linarith
  field_simp
  ring

theorem inner_comb (a b a' b' : ℝ) (n ω : Pos d) :
    ⟪a • n + b • ω, a' • n + b' • ω⟫ = a * a' * ⟪n, n⟫ + (a * b' + b * a') * ⟪n, ω⟫ + b * b' * ⟪ω, ω⟫ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm n ω]
  ring

theorem chartK_A (σ θ : ℝ) (n ω : Pos d) :
    σ • (Real.cos θ • n - Real.sin θ • ω) = (σ * Real.cos θ) • n + (-(σ * Real.sin θ)) • ω := by
  module

/-- Forward frame lemma: orthonormality of `A, B` forces `ω` to be a unit vector orthogonal to `n` and `σ² = 1`. -/
theorem frame_of_domain {σ c0 s0 : ℝ} (hcs : c0 ^ 2 + s0 ^ 2 = 1) (hc0 : 0 < c0) {n ω : Pos d}
    (hn : ‖n‖ = 1) (hA : ‖(σ * c0) • n + (-(σ * s0)) • ω‖ = 1) (hB : ‖s0 • n + c0 • ω‖ = 1)
    (hAB : ⟪(σ * c0) • n + (-(σ * s0)) • ω, s0 • n + c0 • ω⟫ = 0) :
    ‖ω‖ = 1 ∧ ⟪n, ω⟫ = 0 ∧ σ ^ 2 = 1 := by
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  set m := ⟪n, ω⟫ with hm
  set r2 := ⟪ω, ω⟫ with hr2
  have hB2 : ⟪s0 • n + c0 • ω, s0 • n + c0 • ω⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hB]; norm_num
  have hA2 : ⟪(σ * c0) • n + (-(σ * s0)) • ω, (σ * c0) • n + (-(σ * s0)) • ω⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hA]; norm_num
  rw [inner_comb, hnn, ← hm, ← hr2] at hB2 hA2 hAB
  have hσ : σ ≠ 0 := by
    rintro rfl
    simp at hA2
  have E1 : c0 * s0 + (c0 ^ 2 - s0 ^ 2) * m - s0 * c0 * r2 = 0 := by
    have h : σ * (c0 * s0 + (c0 ^ 2 - s0 ^ 2) * m - s0 * c0 * r2) = 0 := by linear_combination hAB
    exact (mul_eq_zero.1 h).resolve_left hσ
  have E2 : c0 * (c0 * (r2 - 1) + 2 * s0 * m) = 0 := by linear_combination hB2 - hcs
  have E2' : c0 * (r2 - 1) + 2 * s0 * m = 0 := (mul_eq_zero.1 E2).resolve_left hc0.ne'
  have hm0 : m = 0 := by linear_combination E1 + s0 * E2' - m * hcs
  have hr1 : c0 * (r2 - 1) = 0 := by linear_combination E2' - 2 * s0 * hm0
  have hr2' : r2 = 1 := sub_eq_zero.1 ((mul_eq_zero.1 hr1).resolve_left hc0.ne')
  refine ⟨?_, hm0, ?_⟩
  · have h : ‖ω‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; exact hr2'
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  · linear_combination hA2 - σ ^ 2 * s0 ^ 2 * hr2' - σ ^ 2 * hcs + 2 * σ ^ 2 * c0 * s0 * hm0

theorem norm_inv_smul_self {w : Pos d} (hw : w ≠ 0) : ‖‖w‖⁻¹ • w‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)

theorem norm_eq_one_of_inner_self_eq_one {x : Pos d} (h : ⟪x, x⟫ = 1) : ‖x‖ = 1 := by
  have h2 : ‖x‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; exact h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

/-- Two orthonormal vectors force `2 ≤ d`. -/
theorem exists_two_le {A B : Pos d} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hAB : ⟪A, B⟫ = 0) : 2 ≤ d := by
  by_contra hlt
  have hAA : ⟪A, A⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hA]; norm_num
  have hBB : ⟪B, B⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hB]; norm_num
  have hBA : ⟪B, A⟫ = 0 := by rw [real_inner_comm]; exact hAB
  have hort : Orthonormal ℝ ![A, B] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hA, hB, hAB, hBA]
  have h := hort.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at h
  omega

/-- At a chart point where the chart parameter lies in the domain: `2 ≤ d`, `c` is a unit vector orthogonal to `e`,
and `σ² = 1`. -/
theorem chartK_frame_of_domain {σ b u₀ : ℝ} {c w₀ : Pos d} (hb : 0 < b) (hw₀ : w₀ ≠ 0)
    (hne₀ : ‖w₀‖⁻¹ • w₀ + capRef d σ ≠ 0)
    (hdom : IsPairParamDomain 0 (chartK σ (capRef d σ) b u₀ c w₀)) :
    2 ≤ d ∧ ‖c‖ = 1 ∧ ⟪c, capRef d σ⟫ = 0 ∧ σ ^ 2 = 1 := by
  obtain ⟨-, -, -, hA, hB, hAB⟩ := hdom
  have hθ : pairTheta 0 b ∈ Ioo 0 (Real.pi / 2) :=
    KineticRiesz.Impl.LaneD.PairUnique.pairTheta_mem le_rfl (fun h => absurd h (lt_irrefl _)) (fun _ => hb)
  have hc0 : 0 < Real.cos (pairTheta 0 b) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hcs := Real.cos_sq_add_sin_sq (pairTheta 0 b)
  have hd : 2 ≤ d := exists_two_le hA hB hAB
  have he := norm_capRef hd σ
  have hn1 : ‖‖w₀‖⁻¹ • w₀‖ = 1 := norm_inv_smul_self hw₀
  have hA' : ‖(σ * Real.cos (pairTheta 0 b)) • (‖w₀‖⁻¹ • w₀) +
      (-(σ * Real.sin (pairTheta 0 b))) • hhFrame (capRef d σ) (‖w₀‖⁻¹ • w₀) c‖ = 1 := by
    rw [← chartK_A]; exact hA
  have hB' : ‖Real.sin (pairTheta 0 b) • (‖w₀‖⁻¹ • w₀) +
      Real.cos (pairTheta 0 b) • hhFrame (capRef d σ) (‖w₀‖⁻¹ • w₀) c‖ = 1 := hB
  have hAB' : ⟪(σ * Real.cos (pairTheta 0 b)) • (‖w₀‖⁻¹ • w₀) +
        (-(σ * Real.sin (pairTheta 0 b))) • hhFrame (capRef d σ) (‖w₀‖⁻¹ • w₀) c,
      Real.sin (pairTheta 0 b) • (‖w₀‖⁻¹ • w₀) +
        Real.cos (pairTheta 0 b) • hhFrame (capRef d σ) (‖w₀‖⁻¹ • w₀) c⟫ = 0 := by
    rw [← chartK_A]; exact hAB
  obtain ⟨hω1, hnω, hσ2⟩ := frame_of_domain hcs hc0 hn1 hA' hB' hAB'
  refine ⟨hd, ?_, ?_, hσ2⟩
  · rw [← norm_hhFrame hne₀ c]; exact hω1
  · have h := inner_hhFrame_self hn1 he hne₀ c
    have hωn : ⟪hhFrame (capRef d σ) (‖w₀‖⁻¹ • w₀) c, ‖w₀‖⁻¹ • w₀⟫ = 0 := by
      rw [real_inner_comm]; exact hnω
    linarith

/-- Conversely, with `2 ≤ d`, `c` a unit vector orthogonal to `e` and `σ² = 1`, the chart parameter lies in the domain
at every `w ≠ 0` with `n + e ≠ 0`. -/
theorem chartK_domain_of_frame {σ b u₀ : ℝ} {c w : Pos d} (hb : 0 < b) (hw : w ≠ 0)
    (hne : ‖w‖⁻¹ • w + capRef d σ ≠ 0) (hd : 2 ≤ d) (hc : ‖c‖ = 1) (hce : ⟪c, capRef d σ⟫ = 0)
    (hσ : σ ^ 2 = 1) : IsPairParamDomain 0 (chartK σ (capRef d σ) b u₀ c w) := by
  have hcs := Real.cos_sq_add_sin_sq (pairTheta 0 b)
  have he := norm_capRef hd σ
  have hn1 : ‖‖w‖⁻¹ • w‖ = 1 := norm_inv_smul_self hw
  have hnn : ⟪‖w‖⁻¹ • w, ‖w‖⁻¹ • w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn1]; norm_num
  have hω1 : ‖hhFrame (capRef d σ) (‖w‖⁻¹ • w) c‖ = 1 := by rw [norm_hhFrame hne, hc]
  have hωω : ⟪hhFrame (capRef d σ) (‖w‖⁻¹ • w) c, hhFrame (capRef d σ) (‖w‖⁻¹ • w) c⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hω1]; norm_num
  have hωn : ⟪‖w‖⁻¹ • w, hhFrame (capRef d σ) (‖w‖⁻¹ • w) c⟫ = 0 := by
    rw [real_inner_comm, inner_hhFrame_self hn1 he hne, hce]; simp
  refine ⟨norm_pos_iff.2 hw, fun h => absurd h (lt_irrefl _), fun _ => hb, ?_, ?_, ?_⟩
  · show ‖σ • (Real.cos (pairTheta 0 b) • (‖w‖⁻¹ • w) -
      Real.sin (pairTheta 0 b) • hhFrame (capRef d σ) (‖w‖⁻¹ • w) c)‖ = 1
    rw [chartK_A]
    apply norm_eq_one_of_inner_self_eq_one
    rw [inner_comb, hnn, hωω, hωn]
    linear_combination σ ^ 2 * hcs + hσ
  · show ‖Real.sin (pairTheta 0 b) • (‖w‖⁻¹ • w) +
      Real.cos (pairTheta 0 b) • hhFrame (capRef d σ) (‖w‖⁻¹ • w) c‖ = 1
    apply norm_eq_one_of_inner_self_eq_one
    rw [inner_comb, hnn, hωω, hωn]
    linear_combination hcs
  · show ⟪σ • (Real.cos (pairTheta 0 b) • (‖w‖⁻¹ • w) -
      Real.sin (pairTheta 0 b) • hhFrame (capRef d σ) (‖w‖⁻¹ • w) c),
      Real.sin (pairTheta 0 b) • (‖w‖⁻¹ • w) +
      Real.cos (pairTheta 0 b) • hhFrame (capRef d σ) (‖w‖⁻¹ • w) c⟫ = 0
    rw [chartK_A, inner_comb, hnn, hωω, hωn]
    ring

/-- **Domain lemma.** If the chart parameter is in the domain at one chart point, it is in the domain at every chart point
(`w ≠ 0`, `n + e ≠ 0`) with the same `σ, b, u₀, c`. -/
theorem chartK_domain_near {σ b u₀ : ℝ} {c w₀ w : Pos d} (hb : 0 < b) (hw₀ : w₀ ≠ 0)
    (hne₀ : ‖w₀‖⁻¹ • w₀ + capRef d σ ≠ 0)
    (hdom : IsPairParamDomain 0 (chartK σ (capRef d σ) b u₀ c w₀)) (hw : w ≠ 0)
    (hne : ‖w‖⁻¹ • w + capRef d σ ≠ 0) :
    IsPairParamDomain 0 (chartK σ (capRef d σ) b u₀ c w) := by
  obtain ⟨hd, hc, hce, hσ⟩ := chartK_frame_of_domain hb hw₀ hne₀ hdom
  exact chartK_domain_of_frame hb hw hne hd hc hce hσ

end KineticRiesz.Impl.LaneVA
