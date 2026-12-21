module
public import KineticRiesz.Pro.MainCMidSource
public import KineticRiesz.Pro.MainCMidVel

/-! Terms of the exact derivative of the difference of force windows. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneC.LemPairAux Fine
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneE.Criterion
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {r₀ M δ H α t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

variable {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ} {r b h : ℝ}
namespace Mid

def flowDir (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ)
    (f : ℝ → Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ}
    (i j : Fin N) (t : ℝ) (z : Config d N) (u : ℝ) : Pos d :=
  let U := Ushift K χ r₀ M δ H α f Zf Finset.univ z i j t
  let V := Vshift K χ r₀ M δ H α f Zf Finset.univ z i j t
  let B := Bfield K χ r₀ M δ H α f Zf Finset.univ z i j t t
  (fderiv ℝ (flowAt Zf u t) ((z i).1, (z i).2-U) (U,V-B)).1

def stateDir (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ)
    (f : ℝ → Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ}
    (i j : Fin N) (t : ℝ) (z : Config d N) (u : ℝ) : Pos d :=
  let U := fun y => Ushift K χ r₀ M δ H α f Zf Finset.univ y i j t
  let v := DeltaK K (f t) z
  velJacAt Zf u t ((z i).1,(z i).2-U z) (v i - ∑ k, vDeriv U z k (v k))

def deltaX (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ)
    (f : ℝ → Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ}
    (i j : Fin N) (t : ℝ) (z : Config d N) (u : ℝ) : Pos d :=
  X K χ r₀ M δ H α f Zf t i j u (t,z) - X K χ r₀ M δ H α f Zf t j i u (t,z)

def dFlow (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H α r b : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ)
    {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (i j : Fin N) (t : ℝ) (z : Config d N) (u : ℝ) : ℝ :=
  let D := fun i j => flowDir K χ r₀ M δ H α f Zf i j t z u
  inner ℝ (st ψ b a₀ f Zf i t u z)
    (fderiv ℝ (Kr K χ r) (deltaX K χ r₀ M δ H α f Zf i j t z u) (D i j - D j i))

def dState (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H α r b : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ)
    {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (i j : Fin N) (t : ℝ) (z : Config d N) (u : ℝ) : ℝ :=
  let D := fun i j => stateDir K χ r₀ M δ H α f Zf i j t z u
  let v := DeltaK K (f t) z
  let D₀ := fun i => velJacAt Zf u t (z i) (v i)
  let Y := deltaX K χ r₀ M δ H α f Zf i j t z u
  let Y₀ := (flowAt Zf u t (z i)).1 - (flowAt Zf u t (z j)).1
  inner ℝ (st ψ b a₀ f Zf i t u z)
    (fderiv ℝ (Kr K χ r) Y (D i j - D j i) - fderiv ℝ (Kr K χ r) Y₀ (D₀ i - D₀ j)) +
    inner ℝ (fderiv ℝ (st ψ b a₀ f Zf i t u) z (stepV v)) (Kr K χ r Y - Kr K χ r Y₀)

theorem dFlow_spec (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) (hH : 0 < H) (α : ℝ)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (i j : Fin N) (ht : t ∈ Ioo (0:ℝ) T)
    (htH : t ≠ H) (z : Config d N) :
    Continuous (dFlow K χ ψ r₀ M δ H α r b f a₀ Zf i j t z) ∧
    ∀ u ∈ Icc (0:ℝ) T,
      HasDerivAt (fun x => integrand K χ ψ r₀ M δ H α r b f a₀ Zf t i j u (x,z))
        (dFlow K χ ψ r₀ M δ H α r b f a₀ Zf i j t z u) t := by
  have hK := Kr_contDiff hχ hK2 hrpos
  constructor
  · have hX (k l : Fin N) := (X_fam hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α t k l).left_cont (t,z)
    have hS := (st_fam hd hK2 hs hKb hr hw hsol hZ hf₀ ha₀ hT hψ hb i t).left_cont z
    have hD (k l : Fin N) : Continuous (flowDir K χ r₀ M δ H α f Zf k l t z) := by
      have hJ := (flowAt_regular hd hK2 hs hKb hr hw hsol hZ).2.2.1
      let U := Ushift K χ r₀ M δ H α f Zf Finset.univ z k l t
      let p : Phase d := ((z k).1,(z k).2-U)
      have hj := hJ.comp (continuous_id.prodMk (continuous_const (y := (t,p))))
      exact (hj.clm_apply continuous_const).fst
    exact hS.inner (𝕜:=ℝ) (((hK.continuous_fderiv (by norm_num)).comp
      ((hX i j).sub (hX j i))).clm_apply ((hD i j).sub (hD j i)))
  · intro u hu
    have hX (k l : Fin N) :
        HasDerivAt (fun x => X K χ r₀ M δ H α f Zf t k l u (x,z))
          (flowDir K χ r₀ M δ H α f Zf k l t z u) t := by
      refine (Xtilde_flow_deriv hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α Finset.univ z k l ht htH hu).congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with v hv
      exact X_eq hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α t k l u hv z
    have hy := ((hK.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t
      ((hX i j).sub (hX j i))
    have hy' := hy.sub_const (Kr K χ r ((flowAt Zf u t (z i)).1 - (flowAt Zf u t (z j)).1))
    simpa only [inner_zero_left,add_zero,Function.comp_def] using!
      (hasDerivAt_const t (st ψ b a₀ f Zf i t u z)).inner ℝ hy'


theorem dState_spec (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) (hH : 0 < H) (α : ℝ)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (i j : Fin N) (ht : t ∈ Icc (0:ℝ) T) (h : ℝ) :
    ∀ᵐ z, ∀ᵐ u ∂volume.restrict (Ioc (max (t-h) 0) t),
      HasDerivAt (fun x : ℝ => integrand K χ ψ r₀ M δ H α r b f a₀ Zf t i j u
        (t,z+(x-1) • stepV (DeltaK K (f t) z)))
        (dState K χ ψ r₀ M δ H α r b f a₀ Zf i j t z u) 1 := by
  have hσ := state_ae (st_fam hd hK2 hs hKb hr hw hsol hZ hf₀ ha₀ hT hψ hb i t) (max (t-h) 0) t
  filter_upwards [hσ] with z hs'
  filter_upwards [hs'] with u hst
  let v := DeltaK K (f t) z
  have hX (k l : Fin N) :
      HasDerivAt (fun x : ℝ => X K χ r₀ M δ H α f Zf t k l u (t,z+(x-1) • stepV v))
        (stateDir K χ r₀ M δ H α f Zf k l t z u) 1 := by
    refine (Xtilde_state_deriv hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α Finset.univ z k l ht u v).congr_of_eventuallyEq ?_
    refine Eventually.of_forall fun x => ?_
    simpa only [flowAt_self hZ] using X_eq hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α t k l u ht (z+(x-1) • stepV v)
  have hX₀ (k : Fin N) :
      HasDerivAt (fun x : ℝ => (flowAt Zf u t ((z+(x-1) • stepV v) k)).1)
        (velJacAt Zf u t (z k) (v k)) 1 :=
    (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt _ (direction
      ((flowAt_regular hd hK2 hs hKb hr hw hsol hZ).1 u t (z k)).differentiableAt ((0:Pos d),v k))
  have hK := (Kr_contDiff hχ hK2 hrpos).differentiable (by norm_num)
  have hy := (hK _).hasFDerivAt.comp_hasDerivAt (1:ℝ) ((hX i j).sub (hX j i))
  have hy' := (hK _).hasFDerivAt.comp_hasDerivAt (1:ℝ) ((hX₀ i).sub (hX₀ j))
  simpa only [Function.comp_def,Pi.sub_apply,sub_self,zero_smul,add_zero] using!
    (direction hst (stepV v)).inner ℝ (hy.sub hy')

#print axioms dFlow_spec
#print axioms dState_spec
end Mid
end KineticRiesz.Pro.MainC
