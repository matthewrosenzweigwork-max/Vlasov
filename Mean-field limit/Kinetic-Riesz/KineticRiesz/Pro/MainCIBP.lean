module
public import KineticRiesz.Pro.MainCEndpoint
public import KineticRiesz.Impl.LaneA.ForceC1

set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}


open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneB.LemStats

open KineticRiesz.Impl.LaneA.ForceC1
attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos isAddHaarMeasure_volume_phase

/-- A locally Lipschitz version of the smooth conditional IBP.
Integrate over the segments first, then average over all base points.
Translation invariance cancels the two endpoints. -/
theorem velocity_fiber_zero {g : Phase d → ℝ} (hg : LocallyLipschitz g) (x c : Pos d)
    (h1 : Integrable (fun v => g (x,v)))
    (h2 : Integrable (fun v => fderiv ℝ g (x,v) (0,c)))
    (hd : ∀ᵐ v, DifferentiableAt ℝ g (x,v)) :
    ∫ v, fderiv ℝ g (x,v) (0,c) = 0 := by
  let ν := volume.restrict (Ioc (0:ℝ) 1)
  let D := fun v => fderiv ℝ g (x,v) (0,c)
  have hν : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  let S := fun p : ℝ × Pos d => (p.1,p.2+p.1 • c)
  have hmp : MeasurePreserving S (ν.prod volume) (ν.prod volume) :=
    (MeasurePreserving.id ν).skew_product
      (g := fun t v => v + t • c) (measurable_snd.add (measurable_fst.smul_const c))
      (Eventually.of_forall fun t => (measurePreserving_add_right volume (t • c)).map_eq)
  let F := fun p : ℝ × Pos d => D (p.2 + p.1 • c)
  have hi : Integrable F (ν.prod volume) :=
    hmp.integrable_comp_of_integrable (measurePreserving_snd.integrable_comp_of_integrable h2)
  have he : ∀ᵐ v, ∫ t, F (t,v) ∂ν = g (x,v+c) - g (x,v) := by
    filter_upwards [ae_ae_line volume (ae_iff.1 hd) c] with v hv
    let L := fun t : ℝ => ((x,v):Phase d) + t • ((0,c) : Phase d)
    have hs : IsCompact (L '' Icc 0 1) := isCompact_Icc.image (by unfold L; fun_prop)
    obtain ⟨A,hA⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs hg.locallyLipschitzOn
    have hL : LipschitzWith ‖((0,c) : Phase d)‖₊ L :=
      LipschitzWith.of_dist_le_mul fun t t' => by
        unfold L
        rw [dist_eq_norm,dist_eq_norm,add_sub_add_left_eq_sub,←sub_smul,norm_smul,
          Real.norm_eq_abs,coe_nnnorm,mul_comm]
    have hlip : LipschitzOnWith (A * ‖((0,c):Phase d)‖₊) (g ∘ L) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact hA.comp hL.lipschitzOnWith (fun t ht => mem_image_of_mem _ ht)
    have hftc := hlip.absolutelyContinuousOnInterval.integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le zero_le_one] at hftc
    have hder : ∀ᵐ t ∂ν, F (t,v) = deriv (g ∘ L) t := by
      filter_upwards [ae_restrict_of_ae hv] with t ht
      have hdiff : DifferentiableAt ℝ g (x,v+t • c) := by by_contra he; exact ht he
      have hLe : L t = (x,v+t • c) := by simp [L,Prod.mk_add_mk]
      have hL' : HasDerivAt L ((0,c):Phase d) t := by
        simpa [L] using ((hasDerivAt_id t).smul_const ((0,c):Phase d)).const_add ((x,v):Phase d)
      rw [← hLe] at hdiff
      rw [(hdiff.hasFDerivAt.comp_hasDerivAt t hL').deriv,hLe]
    rw [integral_congr_ae hder]
    simpa [ν,L,Prod.mk_add_mk] using hftc
  have hzero : ∫ p, F p ∂ν.prod volume = 0 := by
    rw [integral_prod_symm F hi,integral_congr_ae he]
    have hi' : Integrable (fun v => g (x,v+c)) := (measurePreserving_add_right volume c).integrable_comp_of_integrable h1
    rw [integral_sub hi' h1,integral_add_right_eq_self (fun v => g (x,v)) c,sub_self]
  rw [integral_prod F hi] at hzero
  have htr (t : ℝ) : ∫ v, F (t,v) = ∫ v, D v := integral_add_right_eq_self D (t • c)
  simp_rw [htr] at hzero
  rw [integral_const,probReal_univ,one_smul] at hzero
  exact hzero

theorem velocity_zero {g : Phase d → ℝ} (hg : LocallyLipschitz g) (c : Pos d → Pos d)
    (h1 : Integrable g) (h2 : Integrable (fun z => fderiv ℝ g z (0,c z.1))) :
    ∫ z, fderiv ℝ g z (0,c z.1) = 0 := by
  have hd := ae_differentiableAt_of_locallyLipschitz volume hg
  rw [Measure.volume_eq_prod] at hd h1 h2 ⊢
  rw [integral_prod _ h2]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h1.prod_right_ae,h2.prod_right_ae,Measure.ae_ae_of_ae_prod hd] with x hx hx' hd'
  exact velocity_fiber_zero hg x (c x) hx hx' hd'

#print axioms velocity_zero
end KineticRiesz.Pro.MainC
