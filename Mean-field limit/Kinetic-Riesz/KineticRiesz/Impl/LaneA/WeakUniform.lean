module
public import KineticRiesz.Impl.LaneA.WeakSpeed
public import KineticRiesz.Impl.LaneA.CharFlow
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import KineticRiesz.Impl.LaneA.KernelGradBound
public import KineticRiesz.Impl.LaneA.WeightedConsequencesTypes
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ENNReal ContDiff
namespace KineticRiesz.Impl.LaneA.WeakEnvelope
open KineticRiesz.Impl.LaneA.Attractive
variable {d : ℕ} {T : ℝ}

variable {μ ν : ℝ → ProbabilityMeasure (Z d)} {G F : ℝ → E d → E d}
variable {t L : ℝ}

open KineticRiesz.LaneA
open scoped NNReal

variable {s CK : ℝ} {K : E d → E d} {w f₀ : Z d → ℝ}
variable {f : ℝ → Z d → ℝ} {Φ : ℝ → Z d → Z d}

variable {R : ℝ} {e : Z d → Z d}

variable {S : ℝ} {b a₁ : ℝ → ℝ}

theorem cap_bound (_hS : 0 ≤ S) (hb : IntegrableOn b (Ioo 0 S)) (hp : ∀ t,0 ≤ b t)
    (h : ∀ t ∈ Icc 0 S, ∀ z, ‖(Φ t z).2-z.2‖ ≤ ∫ u in (0:ℝ)..t,b u) :
    ∀ t ∈ Icc 0 S, speedCap Φ S t ≤ 1 + ∫ u in (0:ℝ)..t,b u := by
  intro t ht
  have hne : (budgetSet Φ S t).Nonempty := ⟨1,Or.inl rfl⟩
  apply csSup_le hne
  intro r hr
  rcases hr with rfl|⟨u,hu,hut,z,rfl⟩
  · exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht.1 (fun u _ => hp u))
  · have hi : IntervalIntegrable b volume 0 t := int_oo ht.1
      (hb.mono_set (Ioo_subset_Ioo le_rfl ht.2))
    exact add_le_add_right ((h u hu z).trans (intervalIntegral.integral_mono_interval
      le_rfl hu.1 hut (ae_of_all _ fun v => hp v) hi)) _

theorem uniform_cap (hS : 0 ≤ S) (ha : IntegrableOn a₁ (Ioo 0 S)) (hp : ∀ t,0 ≤ a₁ t)
    {B : ℝ≥0} (hB : ∀ t ∈ Icc (0 : ℝ) S, ∀ x, ‖F t x‖ ≤ B)
    (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) S,
      HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, F t (Φ t z).1) (Icc 0 S) t)
    (hamp : ∀ᵐ t ∂volume.restrict (Ioo 0 S), ∀ R : ℝ, 1 ≤ R →
      (∀ z, ‖(Φ t z).2-z.2‖ ≤ R-1) → ∀ x, ‖F t x‖ ≤ a₁ t * R) :
    ∀ t ∈ Icc 0 S, ∀ z, 1 + ‖(Φ t z).2-z.2‖ ≤ Real.exp (∫ t in (0:ℝ)..S,a₁ t) := by
  have h₀ (t) (ht : t ∈ Icc (0:ℝ) S) (z) : 1 + ‖(Φ t z).2-z.2‖ ≤ 1 + B*S := by
    have h := charFlow_vel_sub hB hΦ z le_rfl ht.1 ht.2
    rw [hΦ0,sub_zero] at h
    exact add_le_add_right (h.trans (mul_le_mul_of_nonneg_left ht.2 B.2)) _
  obtain ⟨hm,h1,h2,h3⟩ := running_cap (le_add_of_nonneg_right (by positivity)) h₀
  let b := fun t => a₁ t * speedCap Φ S t
  have hb : IntegrableOn b (Ioo 0 S) := ha.mul_bdd hm.measurable.aestronglyMeasurable
    (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (zero_le_one.trans (h1 t))]; exact h2 t)
  have hpos (t) : 0 ≤ b t := mul_nonneg (hp t) (zero_le_one.trans (h1 t))
  have hstep (t) (ht : t ∈ Icc 0 S) (z) : ‖(Φ t z).2-z.2‖ ≤ ∫ u in (0:ℝ)..t,b u := by
    have hder {u : ℝ} (hu : u ∈ Icc 0 S) := charFlow_hasDeriv_snd hΦ z hu
    have hi : ∀ᵐ u ∂volume.restrict (Ioo 0 S), ‖deriv (fun t => (Φ t z).2) u‖ ≤ b u := by
      filter_upwards [hamp,ae_restrict_mem measurableSet_Ioo] with u hu ht'
      have hu' := mem_Icc_of_Ioo ht'
      rw [((hder hu').hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)).deriv]
      exact hu _ (h1 u) (h3 u hu') _
    have h := speed_trajectory (v := fun t => (Φ t z).2) (fun _ hu => (hder hu).differentiableWithinAt)
      hb hi ht
    rw [hΦ0] at h
    exact h
  have hx := cap_bound hS hb hpos hstep
  have hh := primitive_bound hS (int_oo hS ha) (int_oo hS hb) (fun t _ => hpos t)
    (fun t ht => mul_le_mul_of_nonneg_left (hx t ht) (hp t))
  intro t ht z
  have hw : 1 + ‖(Φ t z).2-z.2‖ ≤ speedCap Φ S t := by linarith [h3 t ht z]
  exact (hw.trans (hm ht.2)).trans ((hx S (right_mem_Icc.mpr hS)).trans hh)

def VelocityIncrement (T : ℝ) (K : E d → E d) (w f₀ : Z d → ℝ) :=
  ∃ R : ℝ, 1 ≤ R ∧ ∀ S ≤ T, ∀ (f : ℝ → Z d → ℝ) (Φ : ℝ → Z d → Z d),
    IsWeightedCharSol K w f₀ S f Φ →
    ∀ t ∈ Icc 0 S, ∀ z, ‖(Φ t z).2-z.2‖ ≤ R-1

theorem velocity_increment (hd : 2 ≤ d) (hs : EqRange d s)
    (hr : ContDiffOn ℝ 2 K {0}ᶜ) (hk : KernelBounds s CK K) (hw : IsAdmissibleWeight w)
    (hT : 0 ≤ T) (ha : IntegrableOn a₁ (Ioo 0 T)) (hp : ∀ u,0 ≤ a₁ u)
    (hamp : Amplitude a₁ T K w f₀) : VelocityIncrement T K w f₀ := by
  refine ⟨Real.exp (∫ t in (0:ℝ)..T, a₁ t),Real.one_le_exp_iff.mpr
    (intervalIntegral.integral_nonneg hT fun u _ => hp u),?_⟩
  intro S hst f Φ h t ht z
  obtain ⟨L,B,_,hb⟩ := weightedCharSol_force_lip_bdd hd hr hk
    (by linarith [one_add_lt_of_eqRange hs]) hw h
  have hs' : 0 ≤ S := ht.1.trans ht.2
  have hi := ha.mono_set (Ioo_subset_Ioo (le_refl 0) hst)
  have hstep := uniform_cap hs' hi hp hb h.flow_zero h.flow_ode (hamp S hst f Φ h) t ht z
  rw [le_sub_iff_add_le']
  exact hstep.trans (Real.exp_le_exp.mpr (intervalIntegral.integral_mono_interval
    le_rfl hs' hst (ae_of_all _ fun u => hp u) (int_oo hT ha)))

end KineticRiesz.Impl.LaneA.WeakEnvelope
