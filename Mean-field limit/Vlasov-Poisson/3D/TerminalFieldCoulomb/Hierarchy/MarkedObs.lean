import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarkedMarginal

/-!
# Bounded-observable marginals (`hier_smooth_regularity`; fluxes of `eq:markedeq`)

Source (the corresponding source passage, the corresponding source passage). The fluxes `J_i`, `S₁`, `S₂`, `S₃` of `eq:markedeq` are, after
unsymmetrising the omitted labels, integrals over the omitted labels `Z'` of `G_N(Z_k, Z')` against
a *bounded measurable* factor `u(Z_k, Z')` (the bounded force `K_L` or `K_ζ − K_a` at fixed
`ζ, a`, the bounded clip term, `∇_u w`, `w`, and products of these).  This file proves, for any
such `u` and any measurable `G` integrable against every polynomial weight (e.g. `G_N(t)` by
`zetaAux_density_integrable_polyWeight`):

* `integrable_polyWeight_obsMarginal`: `Z_k ↦ (1+‖Z_k‖)^p ∫ G(Z_k,Z') u(Z_k,Z') dZ'` is integrable
  for every `p` ("Fubini therefore gives integrability of the densities, fluxes … against every
  polynomial weight, also after integrating out bounded marks", the corresponding source passage);
* `integral_mul_obsMarginal`: the weak-marginal identity
  `∫ φ · obsMarginal = ∫ G · (φ ∘ ret · u ∘ split)`;
* `markedMarginal_eq_obsMarginal`: `H_k` is the case `u = ∏ w`.

No sign condition on `G` is used.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open TerminalFieldCoulomb.Existence

/-- The marginal over the last `m` labels of `G` against a factor `u(Z_k, Z')`. -/
noncomputable def obsMarginal (k m : ℕ) (G : PS (k + m) → ℝ)
    (u : (Fin k → Phase1) × (Fin m → Phase1) → ℝ) (Zk : Fin k → Phase1) : ℝ :=
  ∫ Z', G ((markSplit k m).symm (Zk, Z')) * u (Zk, Z')

/-- `H_k` is the observable marginal against the mark product. -/
theorem markedMarginal_eq_obsMarginal (k m : ℕ) (G : PS (k + m) → ℝ) (w : Phase1 → ℝ) :
    markedMarginal k m G w = obsMarginal k m G (fun q => ∏ j, w (q.2 j)) := rfl

/-- **Polynomial-weight integrability of observable marginals** (fluxes of `eq:markedeq`, the corresponding source passage). -/
theorem integrable_polyWeight_obsMarginal (k m : ℕ) {G : PS (k + m) → ℝ} (hGm : Measurable G)
    {u : (Fin k → Phase1) × (Fin m → Phase1) → ℝ} (hu : Measurable u) {c : ℝ}
    (huc : ∀ q, |u q| ≤ c) (p : ℕ) (hGp : Integrable fun z => (1 + ‖z‖) ^ p * G z) :
    Integrable fun Zk => (1 + ‖Zk‖) ^ p * obsMarginal k m G u Zk := by
  have := sigmaFinite_volume_pi k
  have := sigmaFinite_volume_pi m
  set e := markSplit k m
  have he := measurePreserving_markSplit k m
  set F : (Fin k → Phase1) × (Fin m → Phase1) → ℝ := fun q =>
    (1 + ‖q.1‖) ^ p * (G (e.symm q) * u q) with hF
  have hFm : Measurable F :=
    ((measurable_const.add measurable_fst.norm).pow_const p).mul
      ((hGm.comp e.symm.measurable).mul hu)
  have hFi : Integrable F ((volume : Measure (Fin k → Phase1)).prod volume) := by
    have hB : Integrable (fun z => c * ‖(1 + ‖z‖) ^ p * G z‖) := hGp.norm.const_mul _
    have hB' : Integrable (fun q => c * ‖(1 + ‖e.symm q‖) ^ p * G (e.symm q)‖)
        ((volume : Measure (Fin k → Phase1)).prod volume) :=
      (he.symm _).integrable_comp_emb e.symm.measurableEmbedding |>.2 hB
    refine hB'.mono' hFm.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    have h1 : ‖q.1‖ ≤ ‖e.symm q‖ := by
      have := norm_markSplit_fst_le k m (e.symm q)
      rwa [show markSplit k m (e.symm q) = q from e.apply_symm_apply q] at this
    have hpow : (1 + ‖q.1‖) ^ p ≤ (1 + ‖e.symm q‖) ^ p :=
      pow_le_pow_left₀ (by positivity) (by linarith) p
    have hc0 : 0 ≤ c := (abs_nonneg _).trans (huc q)
    rw [hF, Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (1 + ‖q.1‖) ^ p),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (1 + ‖e.symm q‖) ^ p)]
    have hG := abs_nonneg (G (e.symm q))
    calc (1 + ‖q.1‖) ^ p * (|G (e.symm q)| * |u q|)
        ≤ (1 + ‖e.symm q‖) ^ p * (|G (e.symm q)| * c) := by
          gcongr
          exact huc q
      _ = c * ((1 + ‖e.symm q‖) ^ p * |G (e.symm q)|) := by ring
  refine hFi.integral_prod_left.congr (Eventually.of_forall fun Zk => ?_)
  simp only [hF, obsMarginal]
  rw [integral_const_mul]

/-- **Weak-marginal identity for observable marginals**: for bounded measurable `φ`,
`∫ φ(Z_k) obsMarginal(Z_k) dZ_k = ∫ G(z) φ(z_{≤k}) u(split z) dz`. -/
theorem integral_mul_obsMarginal (k m : ℕ) {G : PS (k + m) → ℝ} (hGm : Measurable G)
    (hGi : Integrable G) {u : (Fin k → Phase1) × (Fin m → Phase1) → ℝ} (hu : Measurable u)
    {cu : ℝ} (hucu : ∀ q, |u q| ≤ cu) {φ : (Fin k → Phase1) → ℝ} (hφ : Measurable φ) {c : ℝ}
    (hφc : ∀ Z, |φ Z| ≤ c) :
    ∫ Zk, φ Zk * obsMarginal k m G u Zk =
      ∫ z, G z * (φ (markSplit k m z).1 * u (markSplit k m z)) := by
  have := sigmaFinite_volume_pi k
  have := sigmaFinite_volume_pi m
  set e := markSplit k m
  have he := measurePreserving_markSplit k m
  set F : (Fin k → Phase1) × (Fin m → Phase1) → ℝ := fun q =>
    φ q.1 * (G (e.symm q) * u q) with hF
  have hFm : Measurable F :=
    (hφ.comp measurable_fst).mul ((hGm.comp e.symm.measurable).mul hu)
  have hFi : Integrable F ((volume : Measure (Fin k → Phase1)).prod volume) := by
    have hB' : Integrable (fun q => c * cu * ‖G (e.symm q)‖)
        ((volume : Measure (Fin k → Phase1)).prod volume) :=
      ((he.symm _).integrable_comp_emb e.symm.measurableEmbedding |>.2 hGi.norm).const_mul _
    refine hB'.mono' hFm.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    rw [hF, Real.norm_eq_abs, abs_mul, abs_mul]
    have hc0 : 0 ≤ c := (abs_nonneg _).trans (hφc q.1)
    have hG := (abs_nonneg (G (e.symm q)))
    calc |φ q.1| * (|G (e.symm q)| * |u q|) ≤ c * (|G (e.symm q)| * cu) := by
          gcongr
          · exact hφc _
          · exact hucu _
      _ = c * cu * ‖G (e.symm q)‖ := by rw [Real.norm_eq_abs]; ring
  have h1 : ∫ Zk, φ Zk * obsMarginal k m G u Zk =
      ∫ q, F q ∂((volume : Measure (Fin k → Phase1)).prod volume) := by
    rw [integral_prod F hFi]
    refine integral_congr_ae (Eventually.of_forall fun Zk => ?_)
    simp only [hF, obsMarginal]
    rw [integral_const_mul]
  rw [h1, ← (he.symm _).integral_comp e.symm.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [hF, e, MeasurableEquiv.apply_symm_apply]
  ring

end TerminalFieldCoulomb.Hierarchy



