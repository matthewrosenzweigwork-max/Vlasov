module

public import KineticRiesz.Impl.LaneE.C4C1Dens
public import KineticRiesz.Impl.LaneE.C4TCut

/-!
# th:main approximation chain, C4.2 node H2.c1dens (assembly): the omitted transverse part (source l.5364-5370)

`(1 - B_t) U_t = (1 - B ∘ Zi)(F₀ ∘ Zi)` with `Zi` the inverse cut flow at time `t`. "By comparison with this subspace the
support of `(1 - B_t)U` lies in the union of `|(x^{(k)}, v^{(k)})| ≤ C_T δ`. Its phase gradient is `O_T(1/δ)`. ... so its
spatial density has `C¹` norm `O_T(δ)`." Here the plane comparison is the hypothesis shape of `C4PlaneDist.flow_plane_dist`
(forward flow `Φ`, `Φ ∘ Zi = id`), and `B` is any `C¹` cutoff in `[0,1]` whose omitted region is `ε`-thin in some plane
(`C4TCut.exists_plane_small` with `ε = 2δ`, `‖DB‖ ≤ K/δ` by `exists_norm_fderiv_transCut_le`).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open MeasureTheory Set Metric
open KineticRiesz.Impl.LaneA.LemEst

variable {d q : ℕ}

/-- Product/chain rule bound for `(1 - B ∘ Z)(F ∘ Z)`. -/
theorem omit_fderiv {B F : Phase d → ℝ} {Z : Phase d → Phase d} (hB : ContDiff ℝ 1 B) (hF : ContDiff ℝ 1 F)
    (hZ : ContDiff ℝ 1 Z) {b0 b1 f0 f1 L : ℝ} (hb0 : ∀ z, |1 - B z| ≤ b0) (hb1 : ∀ z, ‖fderiv ℝ B z‖ ≤ b1)
    (hf0 : ∀ z, |F z| ≤ f0) (hf1 : ∀ z, ‖fderiv ℝ F z‖ ≤ f1) (hL : ∀ z, ‖fderiv ℝ Z z‖ ≤ L) :
    ContDiff ℝ 1 (fun z => (1 - B (Z z)) * F (Z z)) ∧
      ∀ z, ‖fderiv ℝ (fun z => (1 - B (Z z)) * F (Z z)) z‖ ≤ b0 * (f1 * L) + f0 * (b1 * L) := by
  refine ⟨(contDiff_const.sub (hB.comp hZ)).mul (hF.comp hZ), fun z => ?_⟩
  have hZd := (hZ.differentiable one_ne_zero z).hasFDerivAt
  have hYd : HasFDerivAt (fun z => 1 - B (Z z)) (-((fderiv ℝ B (Z z)).comp (fderiv ℝ Z z))) z :=
    (((hB.differentiable one_ne_zero (Z z)).hasFDerivAt.comp z hZd).const_sub 1)
  have hFd : HasFDerivAt (fun z => F (Z z)) ((fderiv ℝ F (Z z)).comp (fderiv ℝ Z z)) z :=
    (hF.differentiable one_ne_zero (Z z)).hasFDerivAt.comp z hZd
  have hP : HasFDerivAt (fun z => (1 - B (Z z)) * F (Z z)) _ z := hYd.mul hFd
  rw [hP.fderiv]
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL z)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hb0 _) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hf1 _) (hL z) (norm_nonneg _) ((norm_nonneg _).trans (hf1 0))))
      (norm_nonneg _) ((abs_nonneg _).trans (hb0 0))
  · rw [norm_smul, Real.norm_eq_abs, norm_neg]
    exact mul_le_mul (hf0 _) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hb1 _) (hL z) (norm_nonneg _) ((norm_nonneg _).trans (hb1 0))))
      (norm_nonneg _) ((abs_nonneg _).trans (hf0 0))

/-- H2.c1dens for the omitted part of a cut: the spatial density of `(1 - B ∘ Zi)(F₀ ∘ Zi)` is `C¹` with
`|ρ| ≤ M₀ V`, `‖Dρ‖ ≤ (M₁ L + M₀ b₁ L) V`, `V = q (2 · 2εC)² (2R)^{d-2}`. -/
theorem omit_dens_c1 (hq : 2 * q ≤ d) {B F₀ : Phase d → ℝ} {Zi Φ : Phase d → Phase d} (hB : ContDiff ℝ 1 B)
    (hF : ContDiff ℝ 1 F₀) (hZ : ContDiff ℝ 1 Zi) (hΦZ : ∀ w, Φ (Zi w) = w) {b1 ε C R M₀ M₁ L : ℝ}
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hB01 : ∀ z, 0 ≤ B z ∧ B z ≤ 1) (hb1 : ∀ z, ‖fderiv ℝ B z‖ ≤ b1)
    (hBsupp : ∀ w, 1 - B w ≠ 0 → ∃ k : Fin q, ‖pvec hq k w.1‖ ≤ ε ∧ ‖pvec hq k w.2‖ ≤ ε)
    (hf0 : ∀ z, |F₀ z| ≤ M₀) (hf1 : ∀ z, ‖fderiv ℝ F₀ z‖ ≤ M₁) (hL : ∀ z, ‖fderiv ℝ Zi z‖ ≤ L)
    (hsupp : ∀ z, F₀ (Zi z) ≠ 0 → ‖z‖ ≤ R)
    (hplane : ∀ (k : Fin q) (z : Phase d),
      ‖pvec hq k (Φ z).2‖ ≤ 2 * (‖((pvec hq k z.1, pvec hq k z.2) : Phase d)‖ * C)) :
    ContDiff ℝ 1 (spatialDensity fun z => (1 - B (Zi z)) * F₀ (Zi z)) ∧
      (∀ x, |spatialDensity (fun z => (1 - B (Zi z)) * F₀ (Zi z)) x| ≤
        M₀ * (q * ((2 * (2 * (ε * C))) ^ 2 * (2 * R) ^ (d - 2)))) ∧
      ∀ x, ‖fderiv ℝ (spatialDensity fun z => (1 - B (Zi z)) * F₀ (Zi z)) x‖ ≤
        (1 * (M₁ * L) + M₀ * (b1 * L)) * (q * ((2 * (2 * (ε * C))) ^ 2 * (2 * R) ^ (d - 2))) := by
  have hb0 : ∀ z, |1 - B z| ≤ 1 := fun z => by
    rw [abs_le]; constructor <;> linarith [(hB01 z).1, (hB01 z).2]
  obtain ⟨hcd, hder⟩ := omit_fderiv hB hF hZ hb0 hb1 hf0 hf1 hL
  have hsupp' : ∀ z, (1 - B (Zi z)) * F₀ (Zi z) ≠ 0 →
      ‖z‖ ≤ R ∧ ∃ k : Fin q, ‖pvec hq k z.2‖ ≤ 2 * (ε * C) := by
    intro z hz
    have h1 : 1 - B (Zi z) ≠ 0 := left_ne_zero_of_mul hz
    have h2 : F₀ (Zi z) ≠ 0 := right_ne_zero_of_mul hz
    obtain ⟨k, hk1, hk2⟩ := hBsupp (Zi z) h1
    refine ⟨hsupp z h2, k, ?_⟩
    have hp := hplane k (Zi z)
    rw [hΦZ] at hp
    refine hp.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hC) zero_le_two)
    exact norm_prod_le_iff.2 ⟨hk1, hk2⟩
  have hM0 : ∀ z, |(1 - B (Zi z)) * F₀ (Zi z)| ≤ M₀ := fun z => by
    rw [abs_mul]
    calc |1 - B (Zi z)| * |F₀ (Zi z)| ≤ 1 * M₀ :=
          mul_le_mul (hb0 _) (hf0 _) (abs_nonneg _) zero_le_one
      _ = M₀ := one_mul _
  exact spatialDensity_c1_slab hq hcd hR (by positivity) hsupp' hder hM0

end KineticRiesz.Impl.LaneE.C4
