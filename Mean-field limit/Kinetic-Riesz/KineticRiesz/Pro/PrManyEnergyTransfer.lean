module
public import KineticRiesz.Pro.PrManyAdmissible
public import KineticRiesz.Pro.PrManyEnergyVariance
public import KineticRiesz.Pro.ThMainEnergy
public import KineticRiesz.LaneG.GroupOrbit

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open KineticRiesz.LaneF KineticRiesz.Pro.Class KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneA.ThClass
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

/-- Weighted baseline estimates on the actual center/noise event transfer even
when the representative law is correlated. The good-likelihood sublaw is taken
only on the representatives, then paired with the same auxiliary law. -/
theorem likelihood_with_noise {α β : ℕ → Type*} [∀ j, MeasurableSpace (α j)]
    [∀ j, MeasurableSpace (β j)] (P Q A : (j : ℕ) → Measure (α j))
    (ν : (j : ℕ) → Measure (β j))
    [∀ j, IsProbabilityMeasure (P j)] [∀ j, IsProbabilityMeasure (Q j)]
    [∀ j, IsProbabilityMeasure (ν j)] (w : ℕ → ℝ≥0∞)
    (hP : ∀ j, A j ≤ P j) (hQ : ∀ j, A j ≤ w j • Q j)
    (hA : Tendsto (fun j => A j univ) atTop (𝓝 1))
    (E : (j : ℕ) → Set (α j × β j)) (hE : ∀ j, MeasurableSet (E j))
    (hsmall : Tendsto (fun j => w j * ((Q j).prod (ν j)) (E j)) atTop (𝓝 0)) :
    Tendsto (fun j => ((P j).prod (ν j)) (E j)) atTop (𝓝 0) := by
  have hmass (j : ℕ) : ((A j).prod (ν j)) univ = A j univ := by
    rw [← univ_prod_univ, Measure.prod_prod, (measure_univ : (ν j) univ = 1), mul_one]
  refine tendsto_measure_of_sublaw (fun j => (P j).prod (ν j))
    (fun j => (A j).prod (ν j)) (fun j => (Q j).prod (ν j)) w
    (fun j => Measure.prod_mono (hP j) le_rfl) (fun j => ?_)
    (by simpa only [hmass] using hA) E hE hsmall
  rw [← Measure.prod_smul_left]
  exact Measure.prod_mono (hQ j) le_rfl

variable {d q n N : ℕ} {hq : 2*q ≤ d} {μ : Phase d → ℝ}
variable {s r E L : ℝ} {side : Fin n → Fin q → ℕ}

/-- The smooth cutoff gives an exact retained-law bound on full unregularized energy.
One uses the cutoff only in the construction of the probability law. -/
theorem energy_retained_push (e : Fin N ≃ Vertex side)
    (P : Measure (DataSp d q n side)) (hr : 0 < r) (hL : 0 < L) :
    ∀ᵐ Z ∂(P.withDensity (fun ξ => ENNReal.ofReal (energyWeight s r E L (labelled hq e ξ)))).map
      (labelled hq e), NoCollision Z ∧ |particleEnergy s Z-E| < 2/L := by
  have hw : Measurable (fun ξ : DataSp d q n side =>
      ENNReal.ofReal (energyWeight s r E L (labelled hq e ξ))) :=
    ((energyWeight_smooth (d := d) (N := N) s E L hr).continuous.measurable.comp
      (labelled_measurable hq e)).ennreal_ofReal
  have hm : MeasurableSet {Z : Config d N | NoCollision Z ∧ |particleEnergy s Z-E| < 2/L} :=
    (KineticRiesz.LaneG.isOpen_noCollision d N).measurableSet.inter (measurableSet_lt
      ((KineticRiesz.Impl.LaneG.Failure.measurable_particleEnergy s).sub measurable_const).abs measurable_const)
  apply (ae_map_iff (labelled_measurable hq e).aemeasurable hm).2
  refine (ae_withDensity_iff hw).2 ?_
  exact ae_of_all _ fun ξ hξ => energyWeight_physical hr hL (labelled hq e ξ)
    (fun hz => hξ ((congrArg ENNReal.ofReal hz).trans ENNReal.ofReal_zero))

theorem cutoff_energy_error {P : Measure (Config d N)} (hP : P univ ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hp : ∀ᵐ Z ∂P, |particleEnergy s Z-E| ≤ ε) :
    KineticRiesz.Pro.ThMain.error s E P ≤ ENNReal.ofReal ε := by
  calc
    _ ≤ ∫⁻ _z, ENNReal.ofReal ε ∂P :=
      lintegral_mono_ae (hp.mono fun z hz => ENNReal.ofReal_le_ofReal hz)
    _ = ENNReal.ofReal ε * P univ := lintegral_const _
    _ ≤ _ := mul_le_of_le_one_right zero_le hP

/-- A normalized, integrable retained energy error is not required. Its integral
on the actual sublaw suffices; the restored iid remainder is controlled by the
checked residual-energy theorem. -/
theorem energy_of_retained_family (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hsd : s < (d:ℝ)-1)
    (hf : IsRotationAdmissible s q hq μ) (he : VlasovEnergyFinite s μ)
    {Q : (N : ℕ) → Config d N → ℝ} {U : (N : ℕ) → Measure (Config d N)}
    (w : ℕ → Measure (Phase d)) [∀ n, IsProbabilityMeasure (w n)]
    {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) (ht : Tendsto b atTop (𝓝 0))
    (hw : ∀ n, ENNReal.ofReal (b n) • w n ≤ densMeas μ)
    (hQ : ∀ᶠ n in atTop, configMeas (Q n) = U n + ENNReal.ofReal (b n) •
      Measure.pi (fun _ : Fin n => w n))
    (hU : Tendsto (fun n => KineticRiesz.Pro.ThMain.error s (vlasovEnergy s μ) (U n)) atTop (𝓝 0)) :
    EnergyCond s μ (fun n => configMeas (Q n)) := by
  have hw0 := KineticRiesz.Pro.ThMain.small_error hd hs0 hsd hf he hb ht w hw
  refine ⟨he,fun n => KineticRiesz.Impl.LaneG.Failure.densLaw_collision (by omega : 1 ≤ d) (Q n),?_⟩
  have h := hU.add hw0
  simp only [zero_add] at h
  refine h.congr' ?_
  filter_upwards [hQ] with n hqn
  simp only [KineticRiesz.Pro.ThMain.error,hqn,lintegral_add_measure,lintegral_smul_measure,smul_eq_mul]

end KineticRiesz.Pro.PrMany
