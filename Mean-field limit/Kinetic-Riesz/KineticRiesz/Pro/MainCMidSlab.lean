module
public import KineticRiesz.Pro.MainCMidFubini
public import KineticRiesz.Pro.MainCFineSum
public import KineticRiesz.Pro.MainCClipParams
public import KineticRiesz.Pro.MainCJointStat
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


/-- Joint measurability with the variable interval used in the velocity window. -/
theorem moving_meas {X : Type*} [MeasurableSpace X] {τ : X → ℝ} (hτ : Measurable τ)
    (hτ' : ∀ x, τ x ∈ Icc (0:ℝ) T) (hh : 0 < h)
    {g : X → ℝ → ℝ} (hg : Measurable fun p : X × ℝ =>
      (1 - (τ p.1 - (projIcc 0 (T:ℝ) T.2 p.2 : ℝ))/h) *
        g p.1 (projIcc 0 (T:ℝ) T.2 p.2)) :
    Measurable fun x => window (g x) h (τ x) := by
  let A : Set (X × ℝ) := {p | max (τ p.1-h) 0 < p.2 ∧ p.2 ≤ τ p.1}
  have hm : MeasurableSet A := (measurableSet_lt
    (((hτ.comp measurable_fst).sub measurable_const).max measurable_const)
    measurable_snd).inter (measurableSet_le measurable_snd (hτ.comp measurable_fst))
  let G : X × ℝ → ℝ := fun p =>
    (1 - (τ p.1 - (projIcc 0 (T:ℝ) T.2 p.2 : ℝ))/h) *
      g p.1 (projIcc 0 (T:ℝ) T.2 p.2)
  have e : (fun x => window (g x) h (τ x)) = fun x => ∫ u, A.indicator G (x,u) := by
    funext x
    have ee : (fun u => A.indicator G (x,u)) =
        (Ioc (max (τ x-h) 0) (τ x)).indicator (fun u => G (x,u)) := by
      funext u
      simp only [Set.indicator, A, mem_setOf_eq, mem_Ioc]
    rw [ee, integral_indicator measurableSet_Ioc, window, intervalIntegral.integral_of_le
      (max_le (sub_le_self _ hh.le) (hτ' x).1)]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have he : (projIcc 0 (T:ℝ) T.2 u : ℝ) = u := congrArg Subtype.val
      (projIcc_of_mem T.2 ⟨(le_max_right _ _).trans hu.1.le,hu.2.trans (hτ' x).2⟩)
    dsimp only [G]
    rw [he]
  rw [e]
  exact (hg.indicator hm).stronglyMeasurable.integral_prod_right'.measurable

theorem midR_slab (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (hψ : IsScoreCutoff ψ)
    (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (hh : 0 < h)
    (N : ℕ) :
    Measurable fun p : ℝ × Config d N => midR K χ ψ r b h f a₀ Zf (projIcc 0 (T:ℝ) T.2 p.1) p.2 := by
  let τ := fun p : ℝ × Config d N => (projIcc 0 (T:ℝ) T.2 p.1 : ℝ)
  have hτ : Measurable τ := (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).measurable
  have ht (p) : τ p ∈ Icc (0:ℝ) T := (projIcc 0 (T:ℝ) T.2 p.1).2
  have he : (fun p : ℝ × Config d N => midR K χ ψ r b h f a₀ Zf (τ p) p.2) =
      fun p => pairAggr Finset.univ (fun i j => window
        (rawTerm K χ ψ r b f a₀ Zf i j (τ p) p.2) h (τ p)) :=
    funext fun p => raw_eq (ht p) hh p.2
  change Measurable (fun p : ℝ × Config d N => midR K χ ψ r b h f a₀ Zf (τ p) p.2)
  rw [he]
  refine measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
    Finset.measurable_fun_sum _ fun j _ =>
      moving_meas hτ ht hh (g := fun p => rawTerm K χ ψ r b f a₀ Zf i j (τ p) p.2) ?_)
  let U := fun p : (ℝ × Config d N) × ℝ => (projIcc 0 (T:ℝ) T.2 p.2 : ℝ)
  have hU : Measurable U := (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)).measurable
  have ht' := hτ.comp (show Measurable (fun p : (ℝ × Config d N) × ℝ => p.1) from measurable_fst)
  have hP (i : Fin N) := (measurable_pi_apply i).comp
    (show Measurable (fun p : (ℝ × Config d N) × ℝ => p.1.2) from measurable_fst.snd)
  have hΔ (i : Fin N) : Measurable fun p : (ℝ × Config d N) × ℝ => DeltaK K (f (τ p.1)) p.1.2 i :=
    (show Measurable (fun _ : (ℝ × Config d N) × ℝ => ((N:ℝ)-1)⁻¹) from measurable_const).smul (Finset.measurable_fun_sum (Finset.univ.filter (fun k => k ≠ i)) fun k _ =>
      ((kick_slab hd hK2 hs hKb hr hw hf₀ hsol hZ).comp
        (measurable_fst.fst.prodMk ((hP i).prodMk (hP k)))).snd)
  have hflow := (flowAt_regular hd hK2 hs hKb hr hw hsol hZ).2.1.measurable
  have hsc := (score_family hd hK2 hs hKb hr hw hsol hZ hf₀ ha₀ hT hψ hb).cont.measurable.comp
    (hU.prodMk (hflow.comp (hU.prodMk (ht'.prodMk (hP i)))))
  have hJ := (jac_family hd hK2 hs hKb hr hw hsol hZ).cont.measurable
  have hD (i : Fin N) := measurable_clm_apply (hJ.comp ((hU.prodMk ht').prodMk (hP i))) (hΔ i)
  have hX (i : Fin N) := (hflow.comp (hU.prodMk (ht'.prodMk (hP i)))).fst
  have hK := (Kr_contDiff hχ hK2 hrpos).continuous_fderiv (by norm_num)
  have hA := measurable_clm_apply (hK.measurable.comp ((hX i).sub (hX j))) ((hD i).sub (hD j))
  have hL := (show Continuous fun p : Pos d × Pos d => inner ℝ p.1 p.2 from
    continuous_fst.inner continuous_snd).measurable
  have hξ : Measurable fun p : (ℝ × Config d N) × ℝ => 1-(τ p.1-U p)/h :=
    measurable_const.sub ((ht'.sub hU).div measurable_const)
  exact hξ.mul (hL.comp (hsc.prodMk hA))

#print axioms midR_slab
end Mid
end KineticRiesz.Pro.MainC
