module
public import KineticRiesz.Impl.LaneA.WeakBorelField
public import KineticRiesz.Impl.LaneA.WeakTV
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Order.ProjIcc
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ENNReal ContDiff
namespace KineticRiesz.Impl.LaneA.WeakEnvelope
open KineticRiesz.Impl.LaneA.Attractive
variable {d : ℕ} {T : ℝ}

def shear (t : ℝ) : Z d ≃ₜ Z d where
  toFun z := (z.1 - t • z.2,z.2)
  invFun z := (z.1 + t • z.2,z.2)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def relative : (ℝ × Z d) ≃ₜ (ℝ × Z d) where
  toFun z := (z.1,shear z.1 z.2)
  invFun z := (z.1,(shear z.1).symm z.2)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by
    change Continuous (fun z : ℝ × Z d => (z.1,z.2.1-z.1 • z.2.2,z.2.2))
    fun_prop
  continuous_invFun := by
    change Continuous (fun z : ℝ × Z d => (z.1,z.2.1+z.1 • z.2.2,z.2.2))
    fun_prop

def relativeLaw (μ : ℝ → ProbabilityMeasure (Z d)) (t : ℝ) :=
  (μ t).map (shear t)

def kinetic (G : ℝ → E d → E d) (t : ℝ) (z : Z d) : Z d := (z.2,G t z.1)

def relvel (G : ℝ → E d → E d) (t : ℝ) (z : Z d) : Z d :=
  let F := G t (z.1+t • z.2)
  (-(t • F),F)

variable {μ ν : ℝ → ProbabilityMeasure (Z d)} {G : ℝ → E d → E d}

theorem relativeLaw_continuous (hμ : ContinuousOn μ (Icc 0 T)) :
    ContinuousOn (relativeLaw μ) (Icc 0 T) := by
  have hc : Continuous (fun z : ℝ × Z d => shear z.1 z.2) :=
    continuous_snd.comp relative.continuous
  have h := (ProbabilityMeasure.continuous_map hc).comp_continuousOn
    (ProbabilityMeasure.continuous_prod.comp_continuousOn
      (continuous_diracProba.continuousOn.prodMk hμ))
  apply h.congr
  intro t _
  apply Subtype.ext
  change (μ t : Measure (Z d)).map (shear t) =
    ((Measure.dirac t).prod (μ t : Measure (Z d))).map (fun z => shear z.1 z.2)
  rw [Measure.dirac_prod,Measure.map_map hc.measurable measurable_prodMk_left]
  rfl

theorem relative_smooth : ContDiff ℝ ∞ (relative : ℝ × Z d → ℝ × Z d) := by
  change ContDiff ℝ ∞ (fun z : ℝ × Z d => (z.1,z.2.1-z.1 • z.2.2,z.2.2))
  fun_prop

theorem relative_adv (t : ℝ) (z : Z d) :
    fderiv ℝ (relative : ℝ × Z d → ℝ × Z d) (t,z) (1, kinetic G t z) =
    (1,relvel G t (shear t z)) := by
  have ht := hasFDerivAt_fst (𝕜 := ℝ) (p := (t,z))
  have hz := hasFDerivAt_snd (𝕜 := ℝ) (p := (t,z))
  have hh := ht.prodMk ((hz.fst.sub (ht.smul hz.snd)).prodMk hz.snd)
  change fderiv ℝ (fun u : ℝ × Z d => (u.1,u.2.1-u.1 • u.2.2,u.2.2)) (t,z) _ = _
  refine (congrArg (fun L : (ℝ × Z d) →L[ℝ] (ℝ × Z d) => L (1,kinetic G t z)) hh.fderiv).trans ?_
  simp [kinetic,relvel,shear,add_comm]

theorem relative_test {φ : ℝ × Z d → ℝ} (hφ : ContDiff ℝ ∞ φ) (t : ℝ) (z : Z d) :
    adv (kinetic G) (φ ∘ relative) t z = adv (relvel G) φ t (shear t z) := by
  unfold adv
  rw [fderiv_comp _ (hφ.differentiable (by simp) _) (relative_smooth.differentiable (by simp) _),
    ContinuousLinearMap.comp_apply,relative_adv]
  rfl

theorem shear_embed (t : ℝ) : MeasurableEmbedding (shear t : Z d → Z d) :=
  (shear t).toMeasurableEquiv.measurableEmbedding

theorem Distrib.relativeLaw (hg : Distrib μ (kinetic G) T) :
    Distrib (WeakEnvelope.relativeLaw μ) (relvel G) T := by
  refine ⟨relativeLaw_continuous hg.1,?_⟩
  intro φ hφ hcomp hsup
  have hsub : tsupport (φ ∘ relative) ⊆ relative ⁻¹' (tsupport φ) := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage relative.continuous)
    exact fun _ hx => subset_closure (show _ ∈ Function.support φ from hx)
  have hs : tsupport (φ ∘ relative) ⊆ Ioo 0 T ×ˢ univ := fun z hz =>
    ⟨(hsup (hsub hz)).1,mem_univ _⟩
  obtain ⟨hi,hz,h0⟩ := hg.2 _ (hφ.comp relative_smooth) (hcomp.comp_homeomorph relative) hs
  have he : rate (WeakEnvelope.relativeLaw μ) (relvel G) φ =
      rate μ (kinetic G) (φ ∘ relative) := by
    funext t
    unfold rate WeakEnvelope.relativeLaw
    rw [ProbabilityMeasure.toMeasure_map,(shear_embed t).integral_map]
    exact integral_congr_ae (ae_of_all _ fun z => (relative_test hφ t z).symm)
  rw [he]
  refine ⟨hi,?_,h0⟩
  filter_upwards [hz] with t ht
  unfold WeakEnvelope.relativeLaw
  rw [ProbabilityMeasure.toMeasure_map,(shear_embed t).integrable_map_iff]
  exact ht.congr (ae_of_all _ fun z => relative_test hφ t z)

theorem relative_inj (t : ℝ) (he : ms (relativeLaw μ) t = ms (relativeLaw ν) t) :
    ms μ t = ms ν t := by
  have h := congrArg (Measure.map (shear t : Z d ≃ₜ Z d).symm) he
  unfold ms relativeLaw at h
  simp only [ProbabilityMeasure.toMeasure_map,Measure.map_map (shear t).symm.continuous.measurable
    (shear t).continuous.measurable,Homeomorph.symm_comp_self,Measure.map_id] at h
  exact h

end KineticRiesz.Impl.LaneA.WeakEnvelope
