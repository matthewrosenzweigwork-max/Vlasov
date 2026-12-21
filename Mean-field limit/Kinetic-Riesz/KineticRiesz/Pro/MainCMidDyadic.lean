module
public import KineticRiesz.Pro.MainCMidFubini
public import KineticRiesz.Pro.MainCFineSum
public import KineticRiesz.Pro.MainCClipParams

/-! Summing the L¹ error for the actual unprojected displacement. -/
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


theorem midR_meas (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (hψ : IsScoreCutoff ψ)
    (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (hh : 0 < h)
    (ht : t ∈ Icc (0:ℝ) T) (N : ℕ) :
    Measurable (midR (N:=N) K χ ψ r b h f a₀ Zf t) := by
  have he : midR (N:=N) K χ ψ r b h f a₀ Zf t = fun z =>
      pairAggr Finset.univ (fun i j => window (rawTerm K χ ψ r b f a₀ Zf i j t z) h t) :=
    funext (raw_eq ht hh)
  rw [he]
  refine measurable_window (E:=fun z i j u => (1-(t-u)/h) *
    rawTerm K χ ψ r b f a₀ Zf i j t z u) hh ht ?_
  intro i j
  let U := fun p : Config d N × ℝ => (projIcc 0 (T:ℝ) T.2 p.2 : ℝ)
  have hU : Measurable U := (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)).measurable
  have ht' : Measurable fun _ : Config d N × ℝ => t := measurable_const
  have hP (i : Fin N) := (measurable_pi_apply i).comp (show Measurable (fun p : Config d N × ℝ => p.1) from measurable_fst)
  have hsc := (st_fam hd hK2 hs hKb hr hw hsol hZ hf₀ ha₀ hT hψ hb i t).cont.measurable.comp (hU.prodMk measurable_fst)
  have hJ := (jac_family hd hK2 hs hKb hr hw hsol hZ).cont.measurable
  have hD (i : Fin N) := measurable_clm_apply (hJ.comp ((hU.prodMk ht').prodMk (hP i)))
    ((delta_meas hd hK2 hs hKb hr hw hsol ht i).comp measurable_fst)
  have hX (i : Fin N) := ((flowAt_regular hd hK2 hs hKb hr hw hsol hZ).2.1.measurable.comp
    (hU.prodMk (ht'.prodMk (hP i)))).fst
  have hK := (Kr_contDiff hχ hK2 hrpos).continuous_fderiv (by norm_num)
  have hA := measurable_clm_apply (hK.measurable.comp ((hX i).sub (hX j))) ((hD i).sub (hD j))
  have hL := (show Continuous fun p : Pos d × Pos d => inner ℝ p.1 p.2 from
    continuous_fst.inner continuous_snd).measurable
  have hξ : Measurable fun p : Config d N × ℝ => 1-(t-U p)/h := by fun_prop
  exact hξ.mul (hL.comp (hsc.prodMk hA))

theorem lag_scale {xs e₂ ε e a c₀ c₁ c₂ : ℝ}
    (hx : 5 ≤ d → 0 < xs ∧ xs < 1/4)
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂)
    {n : ℝ} (hn : 1 < n) (h₁ : n^(-c₁) ≤ r) (h₀ : r < n^(-c₀)) :
    n^(-shiftQ d xs c₀ c₁ (-Real.log r / Real.log n)) ≤ r^a := by
  let c := -Real.log r / Real.log n
  have hc : c ∈ Ioc c₀ c₁ := logdiv_third hn h₁ h₀
  have hr : 0 < r := (Real.rpow_pos_of_pos (by linarith : 0 < n) _).trans_le h₁
  have hscale : n^(-c) = r := rpow_neg_logdiv hn hr
  have hq : c*a ≤ shiftQ d xs c₀ c₁ c := by
    have h0 := hc.1
    have h1 := hc.2
    rcases hrow with ⟨_,_,_,_,h,_⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨_,_,_,_,h,_⟩
    · linarith
    · norm_num [shiftQ,interp]; linarith
    · norm_num [shiftQ,interp]; linarith
    · obtain ⟨hx₀,hx₁⟩ := hx le_rfl
      norm_num [shiftQ,interp]
      nlinarith [mul_nonneg hx₀.le (sub_nonneg.mpr h1),mul_nonneg (sub_nonneg.mpr hx₁.le) (sub_nonneg.mpr h1)]
    · linarith
  calc
    _ ≤ n ^ (-(c*a)) := Real.rpow_le_rpow_of_exponent_le hn.le (neg_le_neg hq)
    _ = r ^ a := by rw [← neg_mul,Real.rpow_mul (by linarith : 0 ≤ n),hscale]

#print axioms midR_meas
#print axioms lag_scale
end Mid
end KineticRiesz.Pro.MainC
