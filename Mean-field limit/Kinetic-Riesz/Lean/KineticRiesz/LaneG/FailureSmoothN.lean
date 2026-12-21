module

public import KineticRiesz.LaneG.FailureAssemblyLaw

/-!
# th:failure, F20-main (c): smoothing for one `N` with error `δ`

Source l.6792-6800 (smoothing). Applies G's staged F16d package `exists_smoothed_law` to a restored
law `R = f^{⊗N}.withDensity g` (bounded, symmetric, one-marginals `f`) with the two test functions of
th:failure: the energy error `|H_N - E|` and the measurable C9 test `c9Test`. Output: a `C_c^∞`
symmetric density `q` with one-marginals `f`, energy and C9 expectations within `δ` (upper bounds),
and marginal / full KL within `δ` (both directions, as in F16d).

Proof-internal helper; unconditional (the integrability of the energy error under `f^{⊗N}` is a
hypothesis here; F20 discharges it for large `N` from F18b).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneF
open scoped ENNReal

variable {d : ℕ}

theorem measurable_particleEnergy (s : ℝ) {N : ℕ} :
    Measurable (fun Z : Config d N => particleEnergy s Z) := by
  have hR := restore_measurable_rieszPotential (d := d) s
  unfold particleEnergy
  refine (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).snd.norm.pow_const 2))).add
    (measurable_const.mul (Finset.measurable_sum _ fun p _ =>
      hR.comp (((measurable_pi_apply p.1).fst).sub ((measurable_pi_apply p.2).fst))))

/-- `∫⁻ φ d(ν.withDensity h) = ∫ h φ dν` for bounded `h ≥ 0` and integrable `φ ≥ 0`. -/
theorem lintegral_withDensity_ofReal_eq {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {h φ : α → ℝ} (hhm : Measurable h) {C : ℝ} (hh : ∀ x, h x ∈ Icc 0 C) (hφm : Measurable φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφi : Integrable φ ν) :
    ∫⁻ x, ENNReal.ofReal (φ x) ∂(ν.withDensity fun x => ENNReal.ofReal (h x)) =
      ENNReal.ofReal (∫ x, h x * φ x ∂ν) := by
  rw [lintegral_withDensity_eq_lintegral_mul _ hhm.ennreal_ofReal hφm.ennreal_ofReal]
  have hi : Integrable (fun x => h x * φ x) ν :=
    hφi.bdd_mul hhm.aestronglyMeasurable (c := C) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hh x).1]; exact (hh x).2)
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x => mul_nonneg (hh x).1 (hφ0 x))]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (hh x).1]

/-- F20-main (c): smoothing for one `N`. -/
theorem smooth_for_N {s : ℝ} (hs0 : 0 ≤ s) {f : Phase d → ℝ} (hf : IsCcProbDensity f) {N : ℕ}
    (h1 : 1 ≤ N) {g : Config d N → ℝ} (hgm : Measurable g) {C : ℝ} (hb : ∀ Z, g Z ∈ Icc 0 C)
    (hμ : IsProbabilityMeasure ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)))
    (hsym : IsSymmetric ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)))
    (hmarg : ∀ i, ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)).map (fun Z => Z i) =
      densMeas f)
    (E : ℝ) (hEi : Integrable (fun Z : Config d N => |particleEnergy s Z - E|) (prodLaw f N))
    {φ : Pos d → ℝ} (hφc : Continuous φ) (hφb : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Config d N → ℝ,
      IsCcProbDensity q ∧ IsSymmetric (densLaw q) ∧
      (∀ i, (densLaw q).map (fun Z => Z i) = densMeas f) ∧
      ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - E| ∂(densLaw q) ≤
        ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - E|
          ∂((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)) + ENNReal.ofReal δ ∧
      ∫⁻ Z, ENNReal.ofReal (c9Test s φ ⟨0, h1⟩ Z) ∂(densLaw q) ≤
        ∫⁻ Z, ENNReal.ofReal (c9Test s φ ⟨0, h1⟩ Z)
          ∂((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)) + ENNReal.ofReal δ ∧
      (∀ k n (e : k + n = N),
        InformationTheory.klDiv (marg k n (e ▸ densLaw q)) (prodLaw f k) ≤
          InformationTheory.klDiv
            (marg k n (e ▸ ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z))))
            (prodLaw f k) + ENNReal.ofReal δ ∧
        InformationTheory.klDiv
            (marg k n (e ▸ ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z))))
            (prodLaw f k) ≤
          InformationTheory.klDiv (marg k n (e ▸ densLaw q)) (prodLaw f k) + ENNReal.ofReal δ) ∧
      InformationTheory.klDiv (densLaw q) (prodLaw f N) ≤
        InformationTheory.klDiv ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z))
          (prodLaw f N) + ENNReal.ofReal δ ∧
      InformationTheory.klDiv ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z))
          (prodLaw f N) ≤ InformationTheory.klDiv (densLaw q) (prodLaw f N) + ENNReal.ofReal δ := by
  have hP := isProbDensity_of_isCcProbDensity hf
  have := LaneE.prodLaw_isProbabilityMeasure hP N
  let φs : Fin 2 → Config d N → ℝ := ![fun Z => |particleEnergy s Z - E|, c9Test s φ ⟨0, h1⟩]
  have hφ0 : ∀ l Z, 0 ≤ φs l Z := by
    intro l Z; fin_cases l
    · exact abs_nonneg _
    · exact (c9Test_mem hφb _ Z).1
  have hφm : ∀ l, Measurable (φs l) := by
    intro l; fin_cases l
    · exact continuous_abs.measurable.comp ((measurable_particleEnergy s).sub_const E)
    · exact measurable_c9Test hs0 hφc _
  have hφi : ∀ l, Integrable (φs l) (prodLaw f N) := by
    intro l; fin_cases l
    · exact hEi
    · exact Integrable.of_bound (hφm 1).aestronglyMeasurable 1 (Eventually.of_forall fun Z => by
        have := c9Test_mem hφb (s := s) ⟨0, h1⟩ Z
        show |c9Test s φ ⟨0, h1⟩ Z| ≤ 1
        rw [abs_of_nonneg this.1]; exact this.2)
  obtain ⟨q, h, hq, hqs, hqm, hqh, hhm, hhb, -, htest, hklm, hkl1, hkl2⟩ :=
    exists_smoothed_law hf hgm hb hμ hsym hmarg φs hφ0 hφm hφi hδ
  refine ⟨q, hq, hqs, hqm, ?_, ?_, hklm, hkl1, hkl2⟩
  · have ht : ∫ Z, h Z * |particleEnergy s Z - E| ∂(prodLaw f N) ≤
        ∫ Z, g Z * |particleEnergy s Z - E| ∂(prodLaw f N) + δ := (htest 0).1
    have e1 : ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - E|
        ∂((prodLaw f N).withDensity fun Z => ENNReal.ofReal (h Z)) =
        ENNReal.ofReal (∫ Z, h Z * |particleEnergy s Z - E| ∂(prodLaw f N)) :=
      lintegral_withDensity_ofReal_eq (prodLaw f N) hhm hhb (hφm 0) (hφ0 0) (hφi 0)
    have e2 : ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - E|
        ∂((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)) =
        ENNReal.ofReal (∫ Z, g Z * |particleEnergy s Z - E| ∂(prodLaw f N)) :=
      lintegral_withDensity_ofReal_eq (prodLaw f N) hgm hb (hφm 0) (hφ0 0) (hφi 0)
    rw [hqh, e1, e2, ← ENNReal.ofReal_add (integral_nonneg fun Z => mul_nonneg (hb Z).1
      (abs_nonneg _)) hδ.le]
    exact ENNReal.ofReal_le_ofReal ht
  · have ht : ∫ Z, h Z * c9Test s φ ⟨0, h1⟩ Z ∂(prodLaw f N) ≤
        ∫ Z, g Z * c9Test s φ ⟨0, h1⟩ Z ∂(prodLaw f N) + δ := (htest 1).1
    have e1 : ∫⁻ Z, ENNReal.ofReal (c9Test s φ ⟨0, h1⟩ Z)
        ∂((prodLaw f N).withDensity fun Z => ENNReal.ofReal (h Z)) =
        ENNReal.ofReal (∫ Z, h Z * c9Test s φ ⟨0, h1⟩ Z ∂(prodLaw f N)) :=
      lintegral_withDensity_ofReal_eq (prodLaw f N) hhm hhb (hφm 1) (hφ0 1) (hφi 1)
    have e2 : ∫⁻ Z, ENNReal.ofReal (c9Test s φ ⟨0, h1⟩ Z)
        ∂((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)) =
        ENNReal.ofReal (∫ Z, g Z * c9Test s φ ⟨0, h1⟩ Z ∂(prodLaw f N)) :=
      lintegral_withDensity_ofReal_eq (prodLaw f N) hgm hb (hφm 1) (hφ0 1) (hφi 1)
    rw [hqh, e1, e2, ← ENNReal.ofReal_add (integral_nonneg fun Z => mul_nonneg (hb Z).1
      (c9Test_mem hφb _ Z).1) hδ.le]
    exact ENNReal.ofReal_le_ofReal ht

end KineticRiesz.Impl.LaneG.Failure
