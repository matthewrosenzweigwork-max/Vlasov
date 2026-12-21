module
public import KineticRiesz.Pro.MainCFlux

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

variable {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

noncomputable def symPair (U : ℝ × Phase d × Phase d → ℝ) (t : ℝ) (x y : Phase d) : ℝ :=
  U (t,x,y) + U (t,y,x)

noncomputable def weakJ (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ)
    (U : ℝ × Phase d × Phase d → ℝ) (t : ℝ) (y z : Phase d) : ℝ :=
  -(∫ x, fluct K (f t) x z * symPair U t x y ∂densMeas (f t))

theorem symPair_lip (hU : LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) U)
    (ht : t ∈ Icc (0:ℝ) T) (y : Phase d) :
    LocallyLipschitz fun x => symPair U t x y := by
  let S := Icc (0:ℝ) T ×ˢ (univ : Set (Phase d × Phase d))
  let J := fun x : Phase d => (⟨(t,x,y),ht,mem_univ _⟩:S)
  let J' := fun x : Phase d => (⟨(t,y,x),ht,mem_univ _⟩:S)
  have hJ : LipschitzWith 1 J := LipschitzWith.of_dist_le_mul fun x z => by
    change dist (t,x,y) (t,z,y) ≤ _
    simp [Prod.dist_eq]
  have hJ' : LipschitzWith 1 J' := LipschitzWith.of_dist_le_mul fun x z => by
    change dist (t,y,x) (t,y,z) ≤ _
    simp [Prod.dist_eq]
  have hA : ContDiff ℝ 1 (fun q : ℝ × ℝ => q.1 + q.2) := by fun_prop
  exact hA.locallyLipschitz.comp
    ((hU.restrict.comp hJ.locallyLipschitz).prodMk (hU.restrict.comp hJ'.locallyLipschitz))

theorem symPair_fderiv {x y : Phase d} (hU : DifferentiableAt ℝ U (t,x,y))
    (hV : DifferentiableAt ℝ U (t,y,x)) (v : Phase d) :
    fderiv ℝ (fun w => symPair U t w y) x v =
      spatial U t (x,y) (v,0) + spatial U t (y,x) (0,v) := by
  have h1 := hU.hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_prodMk_left x y))
  have h2 := hV.hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_prodMk_right y x))
  exact congrArg (fun A : Phase d →L[ℝ] ℝ => A v) (h1.add h2).fderiv

theorem contract_eq_weakJ [IsProbabilityMeasure (densMeas (f t))]
    (hg : ContDiff ℝ 1 (f t)) (hgp : IsProbDensity (f t))
    (hU : LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) U)
    (ht : t ∈ Icc (0:ℝ) T) (hB : ∀ p, |U (t,p)| ≤ C)
    (hd : ∀ᵐ p ∂(densMeas (f t)).prod (densMeas (f t)), DifferentiableAt ℝ U (t,p))
    (hF : IsCentered (densMeas (f t)) (densMeas (f t)) (fluct K (f t)))
    (hH : Integrable (fun p : Phase d × Phase d × Phase d => H K f U t p.1 p.2.1 p.2.2)
      ((densMeas (f t)).prod ((densMeas (f t)).prod (densMeas (f t))))) :
    Function.uncurry (contract (densMeas (f t)) (H K f U t)) =ᵐ[(densMeas (f t)).prod (densMeas (f t))]
      Function.uncurry (weakJ K f U t) := by
  let μ := densMeas (f t)
  have hs : ∀ᵐ y ∂μ, ∀ᵐ x ∂μ, DifferentiableAt ℝ U (t,x,y) ∧ DifferentiableAt ℝ U (t,y,x) :=
    Measure.ae_ae_of_ae_prod ((ae_swap_of_ae hd).and hd)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,
    Measure.quasiMeasurePreserving_snd.ae hF.1.prod_left_ae,hH.prod_left_ae] with p hp hf hi
  let V := fun x => symPair U t x p.1
  let c := fun x => K (x-p.2.1) - vlasovForce K (f t) x
  have hV : LocallyLipschitz V := symPair_lip hU ht _
  have hvm := hV.continuous.aestronglyMeasurable (μ := μ)
  have hv : ∀ᵐ x ∂μ, ‖V x‖ ≤ C+C := ae_of_all _ fun x =>
    (Real.norm_eq_abs _).trans_le ((abs_add_le _ _).trans (add_le_add (hB _) (hB _)))
  have he : (fun x => fderiv ℝ V x (0,c x.1)) =ᵐ[μ] fun x => H K f U t x p.1 p.2 := by
    filter_upwards [hp] with x hx
    exact symPair_fderiv hx.1 hx.2 _
  have hf' : Integrable (fun x => fluct K (f t) x p.2 * V x) μ := hf.mul_bdd hvm hv
  exact (integral_congr_ae he.symm).trans (velocity_ibp hg hgp hV
    (Integrable.of_bound hvm _ hv) c (hi.congr he.symm) hf')

#print axioms contract_eq_weakJ
end KineticRiesz.Pro.MainC
