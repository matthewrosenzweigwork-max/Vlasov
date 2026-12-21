module
public import KineticRiesz.Pro.MainCMidResidual
public import KineticRiesz.Pro.MainCMidInterpolation
public import KineticRiesz.Pro.MainPErrMeas

/-! Measurability of the actual pair errors in configuration, lag,
and interpolation parameter. -/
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

open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Exponents

variable {Ω : Type*} [MeasurableSpace Ω] {U ζ : Ω → ℝ} {Z : Ω → Config d N}

theorem interp_meas (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) (hH : 0 < H) (α : ℝ)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) T)
    {ξ : ℝ → ℝ} (hξ : Measurable ξ) (hu : Measurable U) (hz : Measurable Z)
    (hU : ∀ x, U x ∈ Icc (0:ℝ) T) (hζ : Measurable ζ) (I : Finset (Fin N)) (i j : Fin N) :
    (Measurable fun x => interpError K χ ψ r₀ M δ H α r b f a₀ Zf I ξ t (ζ x) (Z x) i j (U x)) ∧
    ∀ A B : Bool, Measurable fun x =>
      let D := fun (i j : Fin N) (u : ℝ) => block Zf B u t (Z x i)
        (Afield K χ r₀ M δ H α f Zf I (Z x) i j t A)
      joint K χ ψ r₀ M δ H α r b f a₀ Zf I ξ (Z x) t (ζ x) D i j (U x) := by
  have HZ := hu.prodMk hz
  have hc : Measurable (fun _ : Ω => t) := measurable_const
  have h₀ : Measurable (fun _ : Ω => (0:Pos d)) := measurable_const
  have hS := (st_fam hd hK2 hs hKb hr hw hsol hZ hf₀ ha₀ hT hψ hb i t).cont
  have hσ : Measurable fun x => midScore ψ b t f a₀ Zf (Z x i) (U x) := by
    have he (x : Ω) : midScore ψ b t f a₀ Zf (Z x i) (U x) = st ψ b a₀ f Zf i t (U x) (Z x) := by
      have hcl : (projIcc 0 (T:ℝ) T.2 (U x) : ℝ) = U x := congrArg Subtype.val (projIcc_of_mem T.2 (hU x))
      simp only [midScore,st,score,hcl]
    rw [funext he]
    exact hS.measurable.comp HZ
  have hL := (show Continuous fun p : Pos d × Pos d => inner ℝ p.1 p.2 from
    continuous_fst.inner continuous_snd).measurable
  have hk := Kr_contDiff hχ hK2 hrpos
  have hdk := (hk.continuous_fderiv (by norm_num)).measurable
  obtain ⟨_,hF,hJ,_⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hp (i : Fin N) : Measurable fun x => Z x i := (measurable_pi_apply i).comp hz
  have hW (i j : Fin N) :=
    Ushift_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH α I i j ht
  have hV (i j : Fin N) :=
    Vshift_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH α I i j ht
  have hsh (i j : Fin N) {a : Ω → ℝ} (ha : Measurable a) : Measurable fun x =>
      ((Z x i).1, (Z x i).2 - a x • Ushift K χ r₀ M δ H α f Zf I (Z x) i j t) :=
    (hp i).fst.prodMk ((hp i).snd.sub (ha.smul ((hW i j).measurable.comp hz)))
  have hX (i j : Fin N) {a : Ω → ℝ} (ha : Measurable a) : Measurable fun x =>
      Xtilde K χ r₀ M δ H α f Zf I (Z x) i j (a x) t (U x) :=
    (hF.measurable.comp (hu.prodMk (hc.prodMk (hsh i j ha)))).fst
  have hvel {Y : Ω → Phase d} {v : Ω → Pos d} (hy : Measurable Y) (hv : Measurable v) :
      Measurable fun x => velJacAt Zf (U x) t (Y x) (v x) :=
    (measurable_clm_eval (hJ.measurable.comp (hu.prodMk (hc.prodMk hy))) (h₀.prodMk hv)).fst
  have hD := hdk.comp ((hX i j hζ).sub (hX j i hζ))
  constructor
  · simp_rw [interpError_eval hH]
    have hR (i j : Fin N) := (hvel (hsh i j hζ) ((hW i j).measurable.comp hz)).sub
      (hvel (hp i) ((hW i j).measurable.comp hz))
    exact (hξ.comp hu).mul (hL.comp (hσ.prodMk (measurable_clm_apply hD ((hR j i).sub (hR i j)))))
  · intro A B
    have hA (i j : Fin N) := (Afield_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ
      hr₀ hM δ hH α I i j ht A).measurable.comp hz
    have hM (i j : Fin N) : Measurable fun x => block Zf B (U x) t (Z x i)
        (Afield K χ r₀ M δ H α f Zf I (Z x) i j t A) := by
      cases B
      · exact (measurable_clm_eval (hJ.measurable.comp (hu.prodMk (hc.prodMk (hp i))))
          ((hA i j).prodMk h₀)).fst
      · exact hvel (hp i) (hA i j)
    exact (hξ.comp hu).mul (hL.comp (hσ.prodMk (measurable_clm_apply hD ((hM i j).sub (hM j i)))))

private theorem U_der_meas {U : Config d N → Pos d} (hU : Continuous U) (k : Fin N) :
    Measurable fun z => vDeriv U z k := by
  let g (z : Config d N) (v : Pos d) := U (Function.update z k ((z k).1,v))
  have hg : Continuous (Function.uncurry g) := by
    unfold Function.uncurry g
    refine hU.comp (continuous_pi fun l => ?_)
    by_cases h : l = k
    · subst l; simp only [Function.update_self]; fun_prop
    · simp only [Function.update_of_ne h]; fun_prop
  exact (measurable_fderiv_with_param ℝ (f:=g) hg).comp
    (measurable_id.prodMk (measurable_pi_apply k).snd)

theorem rem_meas (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) (hH : 0 < H) (α : ℝ)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) T)
    {ξ : ℝ → ℝ} (hξ : Measurable ξ) (hu : Measurable U) (hz : Measurable Z)
    (hU : ∀ x, U x ∈ Icc (0:ℝ) T) (i j : Fin N) :
    Measurable fun x => remPair K χ ψ r₀ M δ H α r b f a₀ Zf ξ t (Z x) i j (U x) := by
  let I := (Finset.univ : Finset (Fin N))
  have HZ := hu.prodMk hz
  have hc : Measurable (fun _ : Ω => t) := measurable_const
  have h₀ : Measurable (fun _ : Ω => (0:Pos d)) := measurable_const
  have hS := (st_fam hd hK2 hs hKb hr hw hsol hZ hf₀ ha₀ hT hψ hb i t).cont
  have hσ := hS.measurable.comp HZ
  have hL := (show Continuous fun p : Pos d × Pos d => inner ℝ p.1 p.2 from
    continuous_fst.inner continuous_snd).measurable
  have hk := Kr_contDiff hχ hK2 hrpos
  have hdk := (hk.continuous_fderiv (by norm_num)).measurable
  obtain ⟨_,hF,hJ,_⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hp (i : Fin N) : Measurable fun x => Z x i := (measurable_pi_apply i).comp hz
  have hW (i j : Fin N) :=
    Ushift_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH α I i j ht
  have hV (i j : Fin N) :=
    Vshift_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH α I i j ht
  have hsh (i j : Fin N) {a : Ω → ℝ} (ha : Measurable a) : Measurable fun x =>
      ((Z x i).1, (Z x i).2 - a x • Ushift K χ r₀ M δ H α f Zf I (Z x) i j t) :=
    (hp i).fst.prodMk ((hp i).snd.sub (ha.smul ((hW i j).measurable.comp hz)))
  have hX (i j : Fin N) {a : Ω → ℝ} (ha : Measurable a) : Measurable fun x =>
      Xtilde K χ r₀ M δ H α f Zf I (Z x) i j (a x) t (U x) :=
    (hF.measurable.comp (hu.prodMk (hc.prodMk (hsh i j ha)))).fst
  have hvel {Y : Ω → Phase d} {v : Ω → Pos d} (hy : Measurable Y) (hv : Measurable v) :
      Measurable fun x => velJacAt Zf (U x) t (Y x) (v x) :=
    (measurable_clm_eval (hJ.measurable.comp (hu.prodMk (hc.prodMk hy))) (h₀.prodMk hv)).fst
  have hΔ (i : Fin N) := (delta_meas hd hK2 hs hKb hr hw hsol ht i).comp hz
  let W (i j : Fin N) := fun z => Ushift K χ r₀ M δ H α f Zf I z i j t
  let V (i j : Fin N) := fun z => Vshift K χ r₀ M δ H α f Zf I z i j t
  let R := fun (i j : Fin N) x =>
    flowDir K χ r₀ M δ H α f Zf i j t (Z x) (U x) + stateDir K χ r₀ M δ H α f Zf i j t (Z x) (U x) -
      (posJac Zf (U x) t (Z x i) (W i j (Z x)) + velJacAt Zf (U x) t (Z x i) (V i j (Z x)))
  have hR (i j : Fin N) : Measurable (R i j) := by
    have hw' := (hW i j).measurable.comp hz
    have hv' := (hV i j).measurable.comp hz
    have hb' := Bfield_param_gen hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α I
      (fun (_ : ℝ) (z : Config d N) => z)
      (fun k => IsParamC1On.of_contDiff (by fun_prop)) i j t
    have hfield : Continuous fun z => Bfield K χ r₀ M δ H α f Zf I z i j t t :=
      (show Differentiable ℝ _ from hb'.2.1 t ht).continuous
    have hY := (hp i).fst.prodMk ((hp i).snd.sub hw')
    have hD := Finset.measurable_sum Finset.univ fun k => fun _ =>
      measurable_clm_apply ((U_der_meas (hW i j) k).comp hz) (hΔ k)
    have h₁ := (measurable_clm_eval (hJ.measurable.comp (hu.prodMk (hc.prodMk hY)))
      (hw'.prodMk (hv'.sub (hfield.measurable.comp hz)))).fst
    have h₂ := hvel hY ((hΔ i).sub hD)
    have h₃ := (measurable_clm_eval (hJ.measurable.comp (hu.prodMk (hc.prodMk (hp i))))
      (hw'.prodMk h₀)).fst
    exact (h₁.add h₂).sub (h₃.add (hvel (hp i) hv'))
  have hσ' := (measurable_fderiv_with_param ℝ (f:=st ψ b a₀ f Zf i t) hS).comp HZ
  have hΔ' : Measurable fun x => stepV (DeltaK K (f t) (Z x)) :=
    Measurable.of_eval fun k => h₀.prodMk (hΔ k)
  have hdσ := measurable_clm_eval hσ' hΔ'
  have hX₀ (i : Fin N) := (hF.measurable.comp (hu.prodMk (hc.prodMk (hp i)))).fst
  have hY₁ := (hX i j (measurable_const (a:=(1:ℝ)))).sub (hX j i (measurable_const (a:=(1:ℝ))))
  have hY₀ := (hX₀ i).sub (hX₀ j)
  have hA := hL.comp (hσ.prodMk (measurable_clm_apply (hdk.comp hY₁) ((hR i j).sub (hR j i))))
  have hB := hL.comp (hdσ.prodMk ((hk.continuous.measurable.comp hY₁).sub
    (hk.continuous.measurable.comp hY₀)))
  have he (x : Ω) := remPair_eq (r:=r) (ψ:=ψ) (a₀:=a₀) (b:=b) hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ξ ht (hU x) (Z x) i j
  rw [funext he]
  exact (hξ.comp hu).mul (hA.add hB)

#print axioms interp_meas
#print axioms rem_meas
end Mid
end KineticRiesz.Pro.MainC
