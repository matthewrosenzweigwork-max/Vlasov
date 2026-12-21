module
public import KineticRiesz.Pro.ClassLabels
public import KineticRiesz.Pro.ClassSmooth

/-! Smooth compactly supported densities for the labelled and averaged samples. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneG.Failure
open KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Impl.LaneA.LemEst
attribute [local instance] phaseHaar configHaar
variable {d q n N k m : ℕ} {hq : 2*q ≤ d} {μ h : Phase d → ℝ} {u c t : ℝ}
variable {side : Fin n → Fin q → ℕ} (e : Fin N ≃ Vertex side)
variable {f : Config d N → ℝ}

theorem symmetric_volume : IsSymmetric (volume : Measure (Config d N)) := by
  let : SigmaFinite (volume : Measure (Phase d)) := Measure.prod.instSigmaFinite
  intro σ
  rw [volume_pi]
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hm : Measurable fun Z : Config d N => Z ∘ σ := by fun_prop
  have hpre : (fun Z : Config d N => Z ∘ σ) ⁻¹' univ.pi s = univ.pi fun j => s (σ.symm j) := by
    ext Z
    simp only [mem_preimage, mem_univ_pi, Function.comp_apply]
    constructor
    · intro h j; simpa using h (σ.symm j)
    · intro h i; simpa using h (σ i)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  exact Equiv.prod_comp σ.symm (fun i => volume (s i))

theorem smooth_relabel {A : Config d N → ℝ}
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A) (hc : HasCompactSupport A) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (symmDens A) ∧ HasCompactSupport (symmDens A) := by
  constructor
  · apply ContDiff.mul contDiff_const
    exact ContDiff.sum fun σ _ => hs.comp (contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ : Fin N => Phase d) (σ.symm i))
  · obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall 0
    refine HasCompactSupport.intro (K := closedBall 0 R) (isCompact_closedBall _ _) fun z hz => ?_
    unfold symmDens
    suffices h : ∀ σ : Equiv.Perm (Fin N), A (z ∘ σ.symm) = 0 by simp [h]
    intro σ
    refine image_eq_zero_of_notMem_tsupport fun h => hz ?_
    have hh := hR h
    rw [mem_closedBall,dist_zero_right] at hh ⊢
    have h0 := (norm_nonneg _).trans hh
    refine (pi_norm_le_iff_of_nonneg h0).mpr fun i => ?_
    simpa using (norm_le_pi_norm (z ∘ σ.symm) (σ i)).trans hh

def contract (hq : 2*q ≤ d) (α : Fin N → Fin q → ℝ) (Z : Config d N) :=
  fun i => (phRot q hq (α i)).symm (Z i)

lemma contract_norm (hq : 2*q ≤ d) (α : Fin N → Fin q → ℝ) (Z : Config d N) :
    ‖contract hq α Z‖ = ‖Z‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg Z)).mpr fun i => ?_
    rw [contract, LinearIsometryEquiv.norm_map]
    exact norm_le_pi_norm _ _
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    simpa [contract] using norm_le_pi_norm (contract hq α Z) i

theorem smooth_display (hb : BumpWith q hq c h μ) (hu : 0 < u) (hM : 0 < massKept μ u)
    (hf : GoodNoise e t f) :
    ∃ A : Config d N → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A ∧ HasCompactSupport A ∧
      (∀ Z,0 ≤ A Z) ∧ (experiment e μ u f).map (labelled hq e) = configMeas A := by
  let U : Config d n → Config d N := fun z i => z (e i).1
  have hU : Measurable U := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have htrim := trimmed_spec hb hu hM
  have := restore_densMeas_isProb htrim.1
  have : IsProbabilityMeasure (prodLaw (trimmed μ u) n) := by unfold prodLaw; infer_instance
  obtain ⟨R,hR⟩ := bump_exists_radius hb
  have hu' : ∀ᵐ z ∂prodLaw (trimmed μ u) n, ‖U z‖ ≤ |R| := by
    filter_upwards [rep_supported htrim.2.1.continuous.measurable htrim.1 n] with z hz
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => ?_
    have h := htrim.2.2.2.1 _ (hz (e i).1)
    exact le_trans (le_of_not_gt fun hr => (hu.trans h).ne' (hR _ hr)) (le_abs_self R)
  let α := fun i => gridAngle (e i).2
  let Φ := fun Z : Config d N => fun i => phRot q hq (α i) (Z i)
  have hΦ : MeasurePreserving Φ volume volume := by
    have ht := twist_preserving hq α (0 : Config d N)
    rw [show Φ = twist hq α 0 from by funext Z i; simp [Φ,phRot_apply,twist]]
    exact ht
  have hΨ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (contract hq α) :=
    contDiff_pi.mpr fun i => (phRot q hq (α i)).symm.contDiff.comp (contDiff_apply ℝ (fun _ : Fin N => Phase d) i)
  have hleft : Function.LeftInverse (contract hq α) Φ := fun x => funext fun i =>
    (phRot q hq (α i)).symm_apply_apply _
  have hs := smooth_translate hU hu' hf.1 hf.2.1 hf.2.2.1 hΦ hΨ hleft (contract_norm _ _)
  rw [show (experiment e μ u f).map (labelled hq e) =
        ((prodLaw (trimmed μ u) n).prod (configMeas f)).map (display hq e (Function.Embedding.refl _))
        from display_law e hq (Function.Embedding.refl _)]
  exact hs

end KineticRiesz.Pro.Class
