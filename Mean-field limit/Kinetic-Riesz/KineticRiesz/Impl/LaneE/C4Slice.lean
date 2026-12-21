module

public import KineticRiesz.Impl.LaneE.C4Lin
public import KineticRiesz.Impl.LaneE.C4Dens

/-!
# th:main approximation chain, C4.1 node H1.d.3: one time slice of eq:unif (source l.5327-5333)

`‖E^B_t - E_t‖ ≤ ‖E[F^B_t] - E[U_t]‖ + ‖E[U_t] - E[F_t]‖`: the omitted force (density `(1 - B_t) U_t`, small in L¹ by
C4Cut.cut_transport) through X5d.norm_rieszField_sub_le_mass, and the transported difference through the linear bound
C4Lin.norm_rieszField_sub_le_dom with dominator `S·1_{B_R}` (C4Dens for its spatial density), `S ≥ ‖U_t - F_t‖_∞` (eq:cutU).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open MeasureTheory Set Metric
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Constant of the linear part of the field-gap bound on the phase ball of radius `R`. -/
noncomputable def sliceConst (d : ℕ) (s R : ℝ) : ℝ :=
  ((volume (closedBall (0 : Pos d) R)).toNNReal : ℝ) *
      (LaneA.ballConst d * ((3 : ℝ) ^ ((d : ℝ) - (s + 1)) / ((d : ℝ) - (s + 1)))) +
    volume.real (closedBall (0 : Phase d) R)

/-- One time slice of eq:unif: with `g = F^B_t`, `U = U_t`, `f = F_t` (spatial densities `≤ R₁`), the field gap splits into
the omitted part (X5d mass lemma, `∫|g - U| ≤ η`) and the linear part (C4Lin with `b = S·1_{B_R}`, `|U - f| ≤ S`, both
supported in the phase ball of radius `R`). -/
theorem field_gap_le (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d)
    {g U f : Phase d → ℝ} (hg0 : ∀ z, 0 ≤ g z) (hU0 : ∀ z, 0 ≤ U z) (hf0 : ∀ z, 0 ≤ f z)
    (hgi : Integrable g) (hUi : Integrable U) (hfi : Integrable f) {R₁ : ℝ≥0}
    (hρg : (volume.withDensity fun z => ENNReal.ofReal (g z)).map Prod.fst ≤ (R₁ : ℝ≥0∞) • volume)
    (hρU : (volume.withDensity fun z => ENNReal.ofReal (U z)).map Prod.fst ≤ (R₁ : ℝ≥0∞) • volume)
    (hρf : (volume.withDensity fun z => ENNReal.ofReal (f z)).map Prod.fst ≤ (R₁ : ℝ≥0∞) • volume)
    {η : ℝ} (hη : 0 < η) (hgU : ∫ z, |g z - U z| ≤ η) {S R : ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ z, |U z - f z| ≤ S) (hsupp : ∀ z, (U z ≠ 0 ∨ f z ≠ 0) → ‖z‖ ≤ R) (x : Pos d) :
    ‖rieszField s ((volume.withDensity fun z => ENNReal.ofReal (g z)).map Prod.fst) x -
        rieszField s ((volume.withDensity fun z => ENNReal.ofReal (f z)).map Prod.fst) x‖ ≤
      X5d.massConst d s R₁ * η ^ (1 - (s + 1) / d) + S * sliceConst d s R := by
  set b : Phase d → ℝ := (closedBall (0 : Phase d) R).indicator (fun _ => S) with hbdef
  have hb : ∀ z, |U z - f z| ≤ b z := fun z => by
    by_cases hz : z ∈ closedBall (0 : Phase d) R
    · rw [hbdef, indicator_of_mem hz]; exact hS z
    · have hz' : ¬ ‖z‖ ≤ R := by rwa [mem_closedBall, dist_zero_right] at hz
      have hU : U z = 0 := by by_contra h; exact hz' (hsupp z (Or.inl h))
      have hf : f z = 0 := by by_contra h; exact hz' (hsupp z (Or.inr h))
      rw [hbdef, indicator_of_notMem hz, hU, hf]; simp
  have hbi : Integrable b :=
    (integrableOn_const (measure_closedBall_lt_top).ne).integrable_indicator measurableSet_closedBall
  have hρb := map_fst_le_of_bdd (h := b) (M := S.toNNReal) (R := R)
    (fun z => by
      by_cases hz : z ∈ closedBall (0 : Phase d) R
      · rw [hbdef, indicator_of_mem hz, Real.coe_toNNReal _ hS0]
      · rw [hbdef, indicator_of_notMem hz, Real.coe_toNNReal _ hS0]; exact hS0)
    (fun z hz => by
      by_contra hn
      have hz' : z ∉ closedBall (0 : Phase d) R := by rw [mem_closedBall, dist_zero_right]; exact hn
      exact hz (by rw [hbdef, indicator_of_notMem hz']))
  have hlin := norm_rieszField_sub_le_dom hd hs hsd hU0 hf0 hUi hfi measurable_fst hρU hρf hb hbi
    hρb x
  have hmass := X5d.norm_rieszField_sub_le_mass hd hs hsd hg0 hU0 hgi hUi measurable_fst hρg hρU hη
    hgU x
  have hbint : ∫ z, b z = volume.real (closedBall (0 : Phase d) R) * S := by
    rw [hbdef, integral_indicator_const S measurableSet_closedBall, smul_eq_mul]
  have hRb : (((S.toNNReal * (volume (closedBall (0 : Pos d) R)).toNNReal : ℝ≥0)) : ℝ) =
      S * ((volume (closedBall (0 : Pos d) R)).toNNReal : ℝ) := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hS0]
  rw [hbint, hRb] at hlin
  calc _ = ‖(rieszField s ((volume.withDensity fun z => ENNReal.ofReal (g z)).map Prod.fst) x -
          rieszField s ((volume.withDensity fun z => ENNReal.ofReal (U z)).map Prod.fst) x) +
        (rieszField s ((volume.withDensity fun z => ENNReal.ofReal (U z)).map Prod.fst) x -
          rieszField s ((volume.withDensity fun z => ENNReal.ofReal (f z)).map Prod.fst) x)‖ := by
        congr 1; abel
    _ ≤ _ := norm_add_le _ _
    _ ≤ X5d.massConst d s R₁ * η ^ (1 - (s + 1) / d) + S * sliceConst d s R := by
        refine add_le_add hmass (hlin.trans (le_of_eq ?_))
        simp only [sliceConst]; ring

end KineticRiesz.Impl.LaneE.C4
