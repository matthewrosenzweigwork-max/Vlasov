module

public import KineticRiesz.LaneG.FailureAssemblyEnergy
public import KineticRiesz.LaneG.FailureContScale
public import KineticRiesz.LaneG.FailureFlow
public import KineticRiesz.LaneE.ProdLaw

/-!
# th:failure, F20-main (d), (e), (g), (h): law-level facts under the rescaling `D`

(d) `N ∉ mℕ`: the product density `f₀^{⊗N}` (C_c^∞, symmetric, marginals, vanishing marginal KL).
(e) Collision null set, a.e. survival and measurability of the time-one map for every law with a
density (F1-F4 of FailureFlow), read off for the final laws.
(g) C10 for `f₀ = D♯ fc`: rotations fixing `e_d` commute with `D = phaseScale a a`.
(h) KL of marginals and of the full law is invariant under `D` (with `D♯ fc^{⊗k} = f₀^{⊗k}`), the
domination `(1-γ) P₁ ≤ fc` and the bounded-density shape of I3-S transfer to `D♯P` and `f₀`.
C9 test (f): a measurable version of `Z ↦ φ(x₁(1))`, equal to it off the collision set.

Proof-internal helpers; unconditional. Reuse: staged F17a (`marg_map_scaleMap`,
`prodLaw_map_scaleMap`), `klDiv_map_scaleMap` (Scaling), `densMeas_pushDens` (F17b), F18a, F1-F4,
LaneE `marg_prodLaw` / `prodLaw_isSymmetric`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.LaneG.Scaling
open scoped ENNReal

variable {d : ℕ}

theorem one_le_d_of_hs {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) : 1 ≤ d := by
  rcases hs with ⟨h0, h1⟩ | ⟨-, h2⟩
  · have : (0 : ℝ) < d := h0.trans h1
    exact_mod_cast this
  · omega

/-! ### (g) C10 under `D` -/

theorem pushDens_phaseScale_rot {a : ℝ} (ha : 0 < a) {fc : Phase d → ℝ}
    (A : Pos d ≃ₗᵢ[ℝ] Pos d) (hfc : ∀ x v, fc (A x, A v) = fc (x, v)) (x v : Pos d) :
    pushDens (phaseScale d ha.ne' ha.ne') fc (A x, A v) =
      pushDens (phaseScale d ha.ne' ha.ne') fc (x, v) := by
  rw [pushDens_phaseScale_apply ha, pushDens_phaseScale_apply ha, Prod.smul_mk, Prod.smul_mk,
    ← A.map_smul, ← A.map_smul, hfc]

/-! ### (h) KL and shapes under `D` -/

theorem klDiv_marg_map_scale {a : ℝ} (ha : 0 < a) {fc : Phase d → ℝ} (hf : IsProbDensity fc)
    (hfm : Measurable fc) {k n : ℕ} (P : Measure (Config d (k + n))) [IsFiniteMeasure P] :
    InformationTheory.klDiv (marg k n (P.map (scaleMap a a)))
        (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) k) =
      InformationTheory.klDiv (marg k n P) (prodLaw fc k) := by
  have := LaneE.prodLaw_isProbabilityMeasure hf k
  have : IsFiniteMeasure (marg k n P) := by unfold marg; infer_instance
  rw [marg_map_scaleMap, ← prodLaw_map_scaleMap hfm k ha.ne' ha.ne']
  exact klDiv_map_scaleMap ha.ne' ha.ne' _ _

theorem klDiv_map_scale {a : ℝ} (ha : 0 < a) {fc : Phase d → ℝ} (hf : IsProbDensity fc)
    (hfm : Measurable fc) {N : ℕ} (P : Measure (Config d N)) [IsFiniteMeasure P] :
    InformationTheory.klDiv (P.map (scaleMap a a))
        (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) =
      InformationTheory.klDiv P (prodLaw fc N) := by
  have := LaneE.prodLaw_isProbabilityMeasure hf N
  rw [← prodLaw_map_scaleMap hfm N ha.ne' ha.ne']
  exact klDiv_map_scaleMap ha.ne' ha.ne' _ _

/-- Domination of the first marginal transfers to `D♯P` and `f₀ = D♯ fc`. -/
theorem hdom_map_scale {a : ℝ} (ha : 0 < a) {fc : Phase d → ℝ} (hfm : Measurable fc) {N : ℕ}
    (h1 : 1 ≤ N) (P : Measure (Config d N)) (c : ℝ≥0∞)
    (hdom : (c • P).map (fun Z => Z ⟨0, h1⟩) ≤ densMeas fc) :
    (c • P.map (scaleMap a a)).map (fun Z => Z ⟨0, h1⟩) ≤
      densMeas (pushDens (phaseScale d ha.ne' ha.ne') fc) := by
  rw [← Measure.map_smul, map_eval_scaleMap h1 ha.ne', densMeas_pushDens hfm ha.ne' ha.ne']
  swap
  · exact (measurable_scaleMap a a).aemeasurable
  exact Measure.map_mono hdom (phaseScale d ha.ne' ha.ne').continuous.measurable

theorem map_scaleMap_withDensity {a : ℝ} (ha : a ≠ 0) {N : ℕ} (μ : Measure (Config d N))
    {g : Config d N → ℝ} (hg : Measurable g) :
    (μ.withDensity fun Z => ENNReal.ofReal (g Z)).map (scaleMap a a) =
      (μ.map (scaleMap a a)).withDensity fun Z => ENNReal.ofReal (g (scaleMap a⁻¹ a⁻¹ Z)) := by
  ext S hS
  have hm := measurable_scaleMap (d := d) (N := N) a a
  have hm' := measurable_scaleMap (d := d) (N := N) a⁻¹ a⁻¹
  rw [Measure.map_apply hm hS, withDensity_apply _ (hm hS), withDensity_apply _ hS,
    setLIntegral_map (f := fun Z => ENNReal.ofReal (g (scaleMap a⁻¹ a⁻¹ Z))) hS
      (ENNReal.measurable_ofReal.comp (hg.comp hm')) hm]
  refine setLIntegral_congr_fun (hm hS) (fun Z _ => ?_)
  simp only [scaleMap_scaleMap_inv ha ha]

/-- The bounded-density shape (I3-S) transfers to `D♯P` over `f₀^{⊗N}`. -/
theorem shape_map_scale {a : ℝ} (ha : 0 < a) {fc : Phase d → ℝ} (hfm : Measurable fc) {N : ℕ}
    {g : Config d N → ℝ} (hgm : Measurable g) {C : ℝ} (hgC : ∀ Z, g Z ∈ Icc 0 C) :
    ((prodLaw fc N).withDensity fun Z => ENNReal.ofReal (g Z)).map (scaleMap a a) =
      (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N).withDensity
        (fun Z => ENNReal.ofReal (g (scaleMap a⁻¹ a⁻¹ Z))) ∧
    Measurable (fun Z => g (scaleMap a⁻¹ a⁻¹ Z)) ∧ ∀ Z, g (scaleMap a⁻¹ a⁻¹ Z) ∈ Icc 0 C := by
  refine ⟨?_, hgm.comp (measurable_scaleMap _ _), fun Z => hgC _⟩
  rw [map_scaleMap_withDensity ha.ne' _ hgm, prodLaw_map_scaleMap hfm N ha.ne' ha.ne']

/-! ### (d) product law off `mℕ` -/

theorem prodDens_facts {f : Phase d → ℝ} (hf : IsCcProbDensity f) (N : ℕ) :
    IsCcProbDensity (prodDens f N) ∧ IsSymmetric (densLaw (prodDens f N)) ∧
      densLaw (prodDens f N) = prodLaw f N := by
  have hP := isProbDensity_of_isCcProbDensity hf
  have he := densLaw_prodDens hf.2.2.1 hf.1.continuous.measurable N
  exact ⟨isCcProbDensity_prodDens hP hf.1 hf.2.1 N, he ▸ LaneE.prodLaw_isSymmetric hP N, he⟩

theorem klDiv_marg_prodLaw {f : Phase d → ℝ} (hf : IsProbDensity f) (k n : ℕ) :
    InformationTheory.klDiv (marg k n (prodLaw f (k + n))) (prodLaw f k) = 0 := by
  have := LaneE.prodLaw_isProbabilityMeasure hf k
  rw [LaneE.marg_prodLaw hf]
  exact InformationTheory.klDiv_self _

/-! ### (e) final laws: collision null, survival, measurability -/

theorem densLaw_dyn_facts {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {N : ℕ}
    (q : Config d N → ℝ) :
    densLaw q {Z | ¬ NoCollision Z} = 0 ∧
      (∀ᵐ Z ∂(densLaw q), SurvivesUniquelyOn (odeField s 1) 1 Z) ∧
      AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw q) := by
  have hd := one_le_d_of_hs hs
  have hs0 : 0 ≤ s := by rcases hs with ⟨h, -⟩ | ⟨h, -⟩ <;> [exact h.le; exact h.ge]
  exact ⟨densLaw_collision hd q, ae_survives hs0 hd q, aemeasurable_particlePath hs0 hd q⟩

/-! ### (f) measurable C9 test -/

/-- `φ(x_{i}(1))` on the collision-free set, `0` elsewhere. -/
@[expose] def c9Test (s : ℝ) (φ : Pos d → ℝ) {N : ℕ} (i : Fin N) (Z : Config d N) : ℝ :=
  open Classical in
  {Z : Config d N | NoCollision Z}.piecewise
    (fun Z => φ ((particlePath (odeField s 1) 1 Z timeOne) i).1) 0 Z

theorem measurable_c9Test {s : ℝ} (hs0 : 0 ≤ s) {φ : Pos d → ℝ} (hφ : Continuous φ) {N : ℕ}
    (i : Fin N) : Measurable (c9Test s φ i) := by
  classical
  unfold c9Test
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const
    (isOpen_noCollision d N).measurableSet
  exact hφ.comp_continuousOn (continuous_fst.comp_continuousOn
    ((continuous_apply i).comp_continuousOn (continuousOn_particlePath hs0)))

theorem c9Test_eq {s : ℝ} (φ : Pos d → ℝ) {N : ℕ} (i : Fin N) {Z : Config d N}
    (hZ : NoCollision Z) :
    c9Test s φ i Z = φ ((particlePath (odeField s 1) 1 Z timeOne) i).1 := by
  classical
  unfold c9Test
  exact Set.piecewise_eq_of_mem _ _ _ hZ

theorem c9Test_mem {s : ℝ} {φ : Pos d → ℝ} (hφb : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) {N : ℕ} (i : Fin N)
    (Z : Config d N) : 0 ≤ c9Test s φ i Z ∧ c9Test s φ i Z ≤ 1 := by
  classical
  unfold c9Test
  by_cases hZ : NoCollision Z
  · rw [Set.piecewise_eq_of_mem _ _ _ hZ]; exact hφb _
  · rw [Set.piecewise_eq_of_notMem _ _ _ hZ]; simp

/-- Under a law not charging collisions, the test integral equals that of `c9Test`. -/
theorem integral_c9Test {s : ℝ} (φ : Pos d → ℝ) {N : ℕ} (i : Fin N) {μ : Measure (Config d N)}
    (hμ : μ {Z | ¬ NoCollision Z} = 0) :
    ∫ Z, φ ((particlePath (odeField s 1) 1 Z timeOne) i).1 ∂μ = ∫ Z, c9Test s φ i Z ∂μ := by
  refine integral_congr_ae ?_
  have : ∀ᵐ Z ∂μ, NoCollision Z := by
    rw [ae_iff]; simpa using hμ
  filter_upwards [this] with Z hZ
  exact (c9Test_eq φ i hZ).symm

end KineticRiesz.Impl.LaneG.Failure
