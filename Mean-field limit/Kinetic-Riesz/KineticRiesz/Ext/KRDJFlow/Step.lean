module
public import KineticRiesz.Ext.KRDJFlow.Trace
public import KineticRiesz.Ext.KRDJFlow.Survival
public import KineticRiesz.Impl.LaneE.CriterionChain
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Pull the tested identities back to the initial configurations. The
fundamental lemma on each open set gives equality of the complex traces.
The union over integer truncations still discards only one null set. -/
set_option autoImplicit false
@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
open scoped NNReal
namespace KineticRiesz.Pro.DJ
open KineticRiesz.Impl.LaneE.Criterion
variable {d N : ℕ}

open scoped ENNReal
attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos
  isAddHaarMeasure_volume_phase isAddHaarMeasure_volume_rconfig isAddHaarMeasure_volume_config

variable {K : Pos d → Pos d} {T R : ℝ}

theorem GlobalFlow.embedding {V : (Config d N) → (Config d N)} (X : GlobalFlow V) (t : ℝ) :
    MeasurableEmbedding (X.X t) := by
  let e : (Config d N) ≃ᵐ (Config d N) :=
    { toFun := X.X t
      invFun := X.X (-t)
      left_inv := X.inverse t
      right_inv := X.inverse' t
      measurable_toFun := (X.cont t).measurable
      measurable_invFun := (X.cont (-t)).measurable }
  exact e.measurableEmbedding

theorem GlobalFlow.test_pull {V : (Config d N) → (Config d N)} (X : GlobalFlow V) (t : ℝ) (ψ : (Config d N) → ℝ) (f : (Config d N) → ℂ) :
    (∫ z, (X.test ψ (t,z) : ℂ) * f z) = ∫ z, ψ z • f (X.X t z) := by
  rw [← (X.mp t).integral_comp (X.embedding t)]
  simp only [X.test_const, Complex.real_smul]

variable {r t : ℝ} {uT : Config d N → ℂ} {u : ℝ → Config d N → ℂ}

theorem safe_step (hweak : WeakTrace (N := N) K T) (hR : 1 ≤ R)
    (X : GlobalFlow (newtonField (N := N) (truncK R K)))
    (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ T) (hu : IsBackwardWeakSol K t uT u) :
    ∀ᵐ z ∂(volume : Measure (Config d N)), z ∈ X.safe R T → u r (X.X r z) = uT (X.X t z) := by
  have hur : MemLp (u r) ∞ volume := (hu.2.2.2.1 r hrt).2
  have hut : MemLp uT ∞ volume := hu.1.2
  have hfr := (hur.comp_measurePreserving (X.mp r)).locallyIntegrable (by simp)
  have hft := (hut.comp_measurePreserving (X.mp t)).locallyIntegrable (by simp)
  suffices h : ∀ᵐ z ∂(volume : Measure (Config d N)), z ∈ X.safe R T →
      ((u r ∘ X.X r) - (uT ∘ X.X t)) z = 0 from by
    filter_upwards [h] with z hz hzs
    exact sub_eq_zero.mp (hz hzs)
  refine (X.isOpen_safe R T).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hfr.sub hft).locallyIntegrableOn _) ?_
  intro ψ hψ hc hs
  have hp := hweak hR X hr hrt ht hu ψ hψ hc hs
  rw [X.test_pull, X.test_pull] at hp
  simp only [Pi.sub_apply, smul_sub]
  rw [integral_sub (hfr.integrable_smul_left_of_hasCompactSupport hψ.continuous hc)
    (hft.integrable_smul_left_of_hasCompactSupport hψ.continuous hc)]
  exact sub_eq_zero.mpr hp

theorem survivor_step (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hKb : KernelBounds s CK K) (hs : 0 ≤ s)
    (hweak : WeakTrace (N := N) K T)
    (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ T) (hu : IsBackwardWeakSol K t uT u) :
    ∀ᵐ z ∂(volume : Measure (Config d N)), SurvivesOn (newtonField K) T z →
      u r (particlePath (newtonField K) T z ⟨r,hr,hrt.trans ht⟩) =
        uT (particlePath (newtonField K) T z ⟨t,hr.trans hrt,ht⟩) := by
  let c := ((N:ℝ) - 1)⁻¹
  have hpos (n : ℕ) : 1 ≤ (n:ℝ)+1 := by simp
  let X := fun n => Classical.choice (exists_trunc_flow N c (hpos n) hK2 hKb hs)
  have hall := ae_all_iff.mpr (fun n : ℕ => safe_step hweak (hpos n) (X n) hr hrt ht hu)
  filter_upwards [hall] with z hz hZ
  have hmem : z ∈ {z | SurvivesOn (pairField c K) T z} := hZ
  rw [survival_eq_iUnion c hK2 hKb hs X T] at hmem
  obtain ⟨n,hn⟩ := mem_iUnion.mp hmem
  have hpath : ∀ τ : Icc (0:ℝ) T, particlePath (newtonField K) T z τ = (X n).X τ z :=
    particlePath_eq_safe c (zero_lt_one.trans_le (hpos n)) hK2 hKb hs (X n) hn
  rw [hpath,hpath]
  exact hz n hn

#print axioms safe_step
#print axioms survivor_step
end KineticRiesz.Pro.DJ
