module
public import KineticRiesz.Pro.MainPSpatial
public import KineticRiesz.Pro.MainPPull
public import KineticRiesz.Impl.LaneC.LemFieldderVelJacU

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Exponents
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ α r b h t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

namespace Fine

def scaled (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ α h : ℝ)
    (f : ℝ → Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (i j : Fin N) (t u : ℝ) (z : Config d N) : Pos d :=
  (t-u)⁻¹ • Eshift K χ r₀ M δ h α f Zf Finset.univ z i j t u

def forceDir (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ α h : ℝ)
    (f : ℝ → Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (i j : Fin N) (t u : ℝ) (z : Config d N)
    (v : Fin N → Pos d) : Pos d :=
  velJacAt Zf u t (z i) (v i) + (t-u) •
    ∑ k, vDeriv (scaled K χ r₀ M δ α h f Zf i j t u) z k (v k)

theorem same_shift (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) (hf₀ : IsLengthAdmissible w f₀)
    (χ : Pos d → ℝ) (r₀ M δ α h : ℝ) (ht : t ∈ Icc (0:ℝ) T)
    (hu : u ∈ Icc (0:ℝ) T) (i j : Fin N) (z : Config d N) :
    shifted K χ r₀ M δ α h f Zf t i j u (t,z) =
      Xhat K χ r₀ M δ h α f Zf Finset.univ z i j t u := by
  simpa only [flowAt_self hZ] using
    (shifted_eq hd hK2 hs hKb hr hw hsol hZ hf₀ χ r₀ M δ α h ht ht hu i j z).symm

theorem direction {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : X → Y} {x : X}
    (hg : DifferentiableAt ℝ g x) (v : X) :
    HasDerivAt (fun r : ℝ => g (x+(r-1) • v)) (fderiv ℝ g x v) 1 := by
  have h := (((hasDerivAt_id' (1:ℝ)).sub_const 1).smul_const v).const_add x
  have he : (fun u : ℝ => x+(u-1) • v) 1 = x := by simp
  have hd := hg.hasFDerivAt
  rw [← he] at hd
  simpa only [he,Function.comp_def,one_smul] using hd.comp_hasDerivAt (1:ℝ) h

theorem shift_direction (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) (hf₀ : IsLengthAdmissible w f₀)
    (χ : Pos d → ℝ) (r₀ M δ α h : ℝ) (ht : t ∈ Icc (0:ℝ) T)
    (hu : u ∈ Icc (0:ℝ) T) (hut : u < t) (i j : Fin N) {z : Config d N}
    (hdif : DifferentiableAt ℝ (scaled K χ r₀ M δ α h f Zf i j t u) z) (v : Fin N → Pos d) :
    HasDerivAt (fun r : ℝ => shifted K χ r₀ M δ α h f Zf t i j u (t,z+(r-1) • stepV v))
      (forceDir K χ r₀ M δ α h f Zf i j t u z v) 1 := by
  let P := scaled K χ r₀ M δ α h f Zf i j t u
  have hD := direction hdif (stepV v)
  rw [sum_update hdif v] at hD
  have hX : HasDerivAt (fun r : ℝ => (flowAt Zf u t (z i + (r-1) • ((0:Pos d),v i))).1)
      (velJacAt Zf u t (z i) (v i)) 1 :=
    (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt _ (direction
      ((flowAt_regular hd hK2 hs hKb hr hw hsol hZ).1 u t (z i)).differentiableAt ((0:Pos d),v i))
  refine (hX.add (hD.const_smul (t-u))).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  dsimp only [Pi.add_apply, Pi.smul_apply]
  rw [same_shift hd hK2 hs hKb hr hw hsol hZ hf₀ _ _ _ _ _ _ ht hu]
  unfold scaled
  rw [smul_inv_smul₀ (sub_pos.mpr hut).ne']
  rfl

theorem scaled_ae (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ) (hr₀ : 0 < r₀) (hM : 0 < M) (δ α h : ℝ) (ht : t ∈ Icc (0:ℝ) T)
    (hh : 0 < h) (i j : Fin N) :
    ∀ᵐ z, ∀ᵐ u ∂volume.restrict (Ioc (max (t-h) 0) t),
      DifferentiableAt ℝ (scaled K χ r₀ M δ α h f Zf i j t u) z := by
  have hp : Family (fun u => fun z : Config d N =>
      shifted K χ r₀ M δ α h f Zf t i j u (t,z)) :=
    (shifted_fam hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ α h t i j).comp
      (Family.ofLocal (show ContDiff ℝ 1 (fun z : Config d N => (t,z)) by fun_prop).locallyLipschitz)
  filter_upwards [state_ae hp (max (t-h) 0) t] with z hz
  filter_upwards [hz,ae_restrict_mem measurableSet_Ioc] with u hu hu'
  have huT : u ∈ Icc (0:ℝ) T := ⟨(le_max_right _ _).trans hu'.1.le,hu'.2.trans ht.2⟩
  have hF : DifferentiableAt ℝ (fun y : Config d N => (flowAt Zf u t (y i)).1) z :=
    (((flowAt_regular hd hK2 hs hKb hr hw hsol hZ).1 u t (z i)).differentiableAt.comp z
      (differentiableAt_apply i z)).fst
  have he : scaled K χ r₀ M δ α h f Zf i j t u =
      fun y => (t-u)⁻¹ • (shifted K χ r₀ M δ α h f Zf t i j u (t,y) - (flowAt Zf u t (y i)).1) := by
    funext y
    rw [same_shift hd hK2 hs hKb hr hw hsol hZ hf₀ _ _ _ _ _ _ ht huT]
    simp only [scaled,Xhat,add_sub_cancel_left]
  rw [he]
  exact (hu.sub hF).const_smul ((t-u)⁻¹)

#print axioms shift_direction
#print axioms scaled_ae
end Fine
end KineticRiesz.Pro.MainC
