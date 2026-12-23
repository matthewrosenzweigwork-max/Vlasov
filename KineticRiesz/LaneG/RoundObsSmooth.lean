module

public import KineticRiesz.LaneG.FailureSmoothKL
public import KineticRiesz.Frozen.LaneH.ObservedEntropy
public import KineticRiesz.Impl.LaneF.RestoreEntropy

/-!
# th:round, node TR3: observed entropy is stable under the smoothing of sec:smoothing (l.7274-7276)

"At fixed `N` the observed ratios after smoothing are conditional expectations of the full ratios,
hence bounded and converging in `L¹`, which gives entropy convergence." For densities `h, g ∈ [0, C]`
with respect to `f^{⊗N}` and a measurable observation `D`, the observed laws have densities
(conditional expectations) in `[0, max C 1]` with respect to `(D_# f)^{⊗N}` whose `L¹` distance is at
most `∫ |h - g| d f^{⊗N}`; the staged `exists_kl_close` (F16d) then transfers the entropy.
`θ` depends only on `C` and `δ`. Consumer: TR4a.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Round

open MeasureTheory Set KineticRiesz KineticRiesz.LaneG KineticRiesz.LaneH
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneF
open scoped ENNReal

section Generic

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The observed density of `P.withDensity h` under `T`, truncated at `C`. -/
@[expose] def obsDens (P : Measure α) (T : α → β) (h : α → ℝ) (C : ℝ) (y : β) : ℝ :=
  min ((((P.withDensity fun x => ENNReal.ofReal (h x)).map T).rnDeriv (P.map T) y).toReal) C

theorem measurable_obsDens (P : Measure α) (T : α → β) (h : α → ℝ) (C : ℝ) :
    Measurable (obsDens P T h C) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal.min measurable_const

theorem obsDens_mem_Icc (P : Measure α) (T : α → β) (h : α → ℝ) {C : ℝ} (hC : 0 ≤ C) (y : β) :
    obsDens P T h C y ∈ Icc 0 C :=
  ⟨le_min ENNReal.toReal_nonneg hC, min_le_right _ _⟩

theorem withDensity_le_smul (P : Measure α) {h : α → ℝ} {C : ℝ} (hb : ∀ x, h x ≤ C) :
    (P.withDensity fun x => ENNReal.ofReal (h x)) ≤ ENNReal.ofReal C • P := by
  intro A
  rw [Measure.smul_apply, smul_eq_mul]
  calc (P.withDensity fun x => ENNReal.ofReal (h x)) A
      ≤ (P.withDensity fun _ => ENNReal.ofReal C) A :=
        withDensity_mono (Filter.Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal (hb x)) A
    _ = ENNReal.ofReal C * P A := by rw [withDensity_const, Measure.smul_apply, smul_eq_mul]

/-- The observed law is `ν.withDensity (obsDens …)`, `ν = P.map T`. -/
theorem map_withDensity_eq_obsDens (P : Measure α) [IsProbabilityMeasure P] {T : α → β}
    (hT : Measurable T) {h : α → ℝ} {C : ℝ} (hC : 1 ≤ C) (hb : ∀ x, h x ≤ C) :
    (P.withDensity fun x => ENNReal.ofReal (h x)).map T =
      (P.map T).withDensity fun y => ENNReal.ofReal (obsDens P T h C y) := by
  set μ := (P.withDensity fun x => ENNReal.ofReal (h x)).map T
  have hle : μ ≤ ENNReal.ofReal C • P.map T := by
    have h1 := Measure.map_mono (withDensity_le_smul P hb) hT
    rw [Measure.map_smul] at h1
    exacts [h1, hT.aemeasurable]
  have hfin : IsFiniteMeasure (ENNReal.ofReal C • P.map T) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hμfin : IsFiniteMeasure μ := isFiniteMeasure_of_le _ hle
  have hC0 : ENNReal.ofReal C ≠ 0 := by simp; linarith
  have hac : μ ≪ P.map T := restore_ac_of_le_smul hle
  have hrn := restore_rnDeriv_le_of_le_smul μ (P.map T) hC0 ENNReal.ofReal_ne_top hle
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ (P.map T) hac]
  refine withDensity_congr_ae ?_
  filter_upwards [hrn] with y hy
  have hne : μ.rnDeriv (P.map T) y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy
  have hle' : (μ.rnDeriv (P.map T) y).toReal ≤ C :=
    ENNReal.toReal_le_of_le_ofReal (by linarith) hy
  show μ.rnDeriv (P.map T) y = ENNReal.ofReal (min (μ.rnDeriv (P.map T) y).toReal C)
  rw [min_eq_left hle', ENNReal.ofReal_toReal hne]

/-- Set integrals of the observed density are set integrals of the full density. -/
theorem setIntegral_obsDens (P : Measure α) [IsProbabilityMeasure P] {T : α → β}
    (hT : Measurable T) {h : α → ℝ} (hm : Measurable h) {C : ℝ} (hC : 1 ≤ C)
    (hb : ∀ x, h x ∈ Icc 0 C) {A : Set β} (hA : MeasurableSet A) :
    ∫ y in A, obsDens P T h C y ∂(P.map T) = ∫ x in T ⁻¹' A, h x ∂P := by
  have hρ0 : ∀ y, 0 ≤ obsDens P T h C y := fun y => (obsDens_mem_Icc P T h (by linarith) y).1
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hρ0)
      (measurable_obsDens P T h C).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => (hb x).1)
      hm.aestronglyMeasurable,
    ← withDensity_apply _ hA, ← map_withDensity_eq_obsDens P hT hC fun x => (hb x).2,
    Measure.map_apply hT hA, withDensity_apply _ (hA.preimage hT)]

/-- `L¹` contraction of the observed densities. -/
theorem integral_abs_obsDens_sub_le (P : Measure α) [IsProbabilityMeasure P] {T : α → β}
    (hT : Measurable T) {h g : α → ℝ} (hmh : Measurable h) (hmg : Measurable g) {C : ℝ}
    (hC : 1 ≤ C) (hbh : ∀ x, h x ∈ Icc 0 C) (hbg : ∀ x, g x ∈ Icc 0 C) :
    ∫ y, |obsDens P T h C y - obsDens P T g C y| ∂(P.map T) ≤ ∫ x, |h x - g x| ∂P := by
  set ρh := obsDens P T h C
  set ρg := obsDens P T g C
  have hρhm := measurable_obsDens P T h C
  have hρgm := measurable_obsDens P T g C
  have hbnd : ∀ {u : β → ℝ}, Measurable u → (∀ y, u y ∈ Icc 0 C) → Integrable u (P.map T) :=
    fun {u} hu hub => Integrable.of_bound (C := C) hu.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hub y).1]; exact (hub y).2)
  have hIh := hbnd hρhm (obsDens_mem_Icc P T h (by linarith))
  have hIg := hbnd hρgm (obsDens_mem_Icc P T g (by linarith))
  have hbndα : ∀ {u : α → ℝ}, Measurable u → (∀ x, u x ∈ Icc 0 C) → Integrable u P :=
    fun {u} hu hub => Integrable.of_bound (C := C) hu.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hub x).1]; exact (hub x).2)
  have hJh := hbndα hmh hbh
  have hJg := hbndα hmg hbg
  set A : Set β := {y | ρg y ≤ ρh y}
  have hA : MeasurableSet A := measurableSet_le hρgm hρhm
  have hTA : MeasurableSet (T ⁻¹' A) := hA.preimage hT
  have hdiff : Integrable (fun y => |ρh y - ρg y|) (P.map T) := (hIh.sub hIg).abs
  rw [← integral_add_compl hA hdiff]
  have e1 : ∫ y in A, |ρh y - ρg y| ∂(P.map T) = ∫ y in A, (ρh y - ρg y) ∂(P.map T) :=
    setIntegral_congr_fun hA fun y hy => abs_of_nonneg (sub_nonneg.2 hy)
  have e2 : ∫ y in Aᶜ, |ρh y - ρg y| ∂(P.map T) = ∫ y in Aᶜ, (ρg y - ρh y) ∂(P.map T) :=
    setIntegral_congr_fun hA.compl fun y hy => by
      rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.2 (le_of_lt (not_le.1 hy)))
  rw [e1, e2, integral_sub hIh.integrableOn hIg.integrableOn,
    integral_sub hIg.integrableOn hIh.integrableOn,
    setIntegral_obsDens P hT hmh hC hbh hA, setIntegral_obsDens P hT hmg hC hbg hA,
    setIntegral_obsDens P hT hmg hC hbg hA.compl, setIntegral_obsDens P hT hmh hC hbh hA.compl,
    Set.preimage_compl]
  have hint : Integrable (fun x => |h x - g x|) P := (hJh.sub hJg).abs
  rw [← integral_add_compl hTA hint, ← integral_sub hJh.integrableOn hJg.integrableOn,
    ← integral_sub hJg.integrableOn hJh.integrableOn]
  refine add_le_add (integral_mono ?_ ?_ fun x => le_abs_self _)
    (integral_mono ?_ ?_ fun x => ?_)
  · exact (hJh.sub hJg).integrableOn
  · exact hint.integrableOn
  · exact (hJg.sub hJh).integrableOn
  · exact hint.integrableOn
  · rw [abs_sub_comm]; exact le_abs_self _

end Generic

variable {d : ℕ}

/-- TR3: observed-entropy transfer between `[0, C]`-valued densities w.r.t. `f^{⊗N}`; `θ` depends
only on `C` and `δ`. -/
theorem exists_obs_close (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ > 0, ∀ {N : ℕ} (f : Phase d → ℝ) [IsProbabilityMeasure (densMeas f)]
      {D : Phase d → Phase d}, Measurable D → ∀ (h g : Config d N → ℝ), Measurable h →
      Measurable g → (∀ Z, h Z ∈ Icc 0 C) → (∀ Z, g Z ∈ Icc 0 C) →
      ∫ Z, |h Z - g Z| ∂(prodLaw f N) ≤ θ →
        observedEntropy D ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (h Z)) f ≤
          observedEntropy D ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)) f +
            ENNReal.ofReal δ := by
  obtain ⟨θ, hθ, hkl⟩ := exists_kl_close (max C 1) hδ
  refine ⟨θ, hθ, fun {N} f _ {D} hD h g hmh hmg hbh hbg hhg => ?_⟩
  set C' := max C 1
  have hC' : 1 ≤ C' := le_max_right _ _
  have hbh' : ∀ Z, h Z ∈ Icc 0 C' := fun Z => ⟨(hbh Z).1, (hbh Z).2.trans (le_max_left _ _)⟩
  have hbg' : ∀ Z, g Z ∈ Icc 0 C' := fun Z => ⟨(hbg Z).1, (hbg Z).2.trans (le_max_left _ _)⟩
  set P := prodLaw f N
  have hP : IsProbabilityMeasure P := by unfold P prodLaw; infer_instance
  set T : Config d N → Config d N := fun Z i => D (Z i)
  have hT : Measurable T := measurable_pi_iff.2 fun i => hD.comp (measurable_pi_apply i)
  have hν : P.map T = Measure.pi fun _ : Fin N => (densMeas f).map D :=
    Measure.pi_map_pi fun _ => hD.aemeasurable
  have hνp : IsProbabilityMeasure (P.map T) := inferInstance
  unfold observedEntropy
  rw [← hν, map_withDensity_eq_obsDens P hT hC' fun Z => (hbh' Z).2,
    map_withDensity_eq_obsDens P hT hC' fun Z => (hbg' Z).2]
  exact hkl (P.map T) _ _ (measurable_obsDens P T h C') (measurable_obsDens P T g C')
    (obsDens_mem_Icc P T h (by linarith)) (obsDens_mem_Icc P T g (by linarith))
    ((integral_abs_obsDens_sub_le P hT hmh hmg hC' hbh' hbg').trans hhg)

end KineticRiesz.Impl.LaneG.Round
