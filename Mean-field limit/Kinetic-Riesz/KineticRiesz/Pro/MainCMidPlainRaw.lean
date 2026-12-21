module
public import KineticRiesz.Pro.MainCMidPlainCost
public import KineticRiesz.Pro.MainCCanonTailRaw

/-! Probability for the centered primitive without the speed cutoff.
The same conclusion holds after deleting any subset of labels. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.ShiftsAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ a₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r R t b h l : ℝ}
    {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    {s xs e a c₀ c₁ c₂ κ p ξ γ : ℝ}

theorem mid_plain_raw (hd3 : 3 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hpow : AllPowers d s xs e a c₀ c₁ c₂ κ p ξ γ) :
    ∃ H₀ > 0, ∀ h₀ ∈ Ioc (0:ℝ) H₀, ∃ C g : ℝ, 0 ≤ C ∧ 0 < g ∧
    ∀ {N : ℕ} {r R D : ℝ} {Cp : ℝ → ℝ}
      {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d},
      2 ≤ N → (N:ℝ)^(-c₁) ≤ r → r < (N:ℝ)^(-c₀) →
      WindowBounds K χ ψ f (aAt a₀ Zf) T N e c₀ r R (bb d e κ N r)
        (lam d e κ N r) (h₀*r^a) D Cp Q →
      ∀ t ∈ Icc (0:ℝ) T, ∀ I : Finset (Fin N),
      let U := B K χ ψ f (aAt a₀ Zf) r (bb d e κ N r) (lam d e κ N r) (h₀*r^a) false Q
      let P := project (fun t => densMeas (f t)) U
      ENNReal.ofReal (Acal d e N r) * prodLaw (f t) N
        {Z | r^ξ/4 < |pairAggr I (fun i k => P (t,Z i,Z k))|} ≤
        ENNReal.ofReal (C*(N:ℝ)^(-g)) := by

  have hd : 2 ≤ d := by omega
  obtain ⟨j,hj,hj₂,hj'⟩ := clip_moment_index (E := 1/c₀) hpow.hξ
  obtain ⟨Hj,hHj,hsp⟩ :=
    speed_allmom hd hd3 hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hpow.toFirstPowers hj hj₂
  obtain ⟨D,hD,H,hH,hraw⟩ := tail_raw_sq hd3 hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hpow.hα
  refine ⟨min Hj H, lt_min hHj hH, ?_⟩
  intro h₀ hh₀
  obtain ⟨C,hC,hsp⟩ := hsp h₀ ⟨hh₀.1,hh₀.2.trans (min_le_left _ _)⟩
  let g := min 1 (c₀*(2*xStar e-κ))
  have hg : 0 < g := lt_min one_pos (mul_pos hpow.hc hpow.hfloor)
  have hc := hpow.hc
  have hc₂ := hc.trans_le (hpow.hc1.trans hpow.hc2)
  have hρ : 0 < rho d e := by
    by_contra! h
    exact (not_le_of_gt hpow.htail) ((mul_nonpos_of_nonneg_of_nonpos hc₂.le h).trans zero_le_one)
  have hgj : g ≤ c₀*(ξ*j)-1 := by
    have hx := mul_le_mul_of_nonneg_left hj' hc.le
    rw [mul_add,mul_left_comm c₀,one_div,mul_inv_cancel₀ hc.ne'] at hx
    linarith [show g ≤ 1 from min_le_left _ _]
  refine ⟨(8*C)^j + 4096*D,g,by positivity,hg,?_⟩
  intro N r R D' Cp Q hN hN1 hN0 hQ t ht I U P
  have hNr : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hr' : r ∈ Ioc (0:ℝ) 1 := ⟨hQ.hr,hQ.hr1.trans (by norm_num)⟩
  have hsmall : h₀*r^a ≤ H :=
    (mul_le_of_le_one_right hh₀.1.le (Real.rpow_le_one hQ.hr.le hr'.2 hpow.ha.le)).trans
      (hh₀.2.trans (min_le_right _ _))
  have hμ : IsProbabilityMeasure (densMeas (f t)) := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  let V := B K χ ψ f (aAt a₀ Zf) r (bb d e κ N r) (lam d e κ N r) (h₀*r^a) true Q
  let P' := project (fun t => densMeas (f t)) V
  let S := fun z : Config d N => pairAggr I (fun i j => P (t,z i,z j))
  let S' := fun z : Config d N => pairAggr I (fun i j => P' (t,z i,z j))
  have h₁ := mid_speed_tail (d:=d) (e:=e) (f:=S') (μ:=prodLaw (f t) N) (j:=j)
    (by omega) hpow.hξ hgj hNr hr' hN0.le hρ hC.le (hsp hN hN1 hQ t ht I)
  obtain ⟨hU,CU,hCU⟩ := mid_B_bounds hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hN hQ ht false
  obtain ⟨hV,CV,hCV⟩ := mid_B_bounds hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hN hQ ht true
  have hdif := mid_deleted_difference hN I (densMeas (f t))
    (fun x y => U (t,x,y)) (fun x y => V (t,x,y)) hU hCU hV hCV
  have hsq := hdif.trans (mul_le_mul_right (hraw hN hQ (le_max_right _ _) hsmall t ht) _)
  have h₂ := mid_diff_tail (d:=d) (e:=e) (h:=h₀*r^a) (F:=fun z => S z-S' z) (μ:=prodLaw (f t) N) (g:=g)
    hNr hr' hN0.le ⟨hQ.hh,hQ.hh1.trans (by norm_num)⟩ hD hpow.hξκ hpow.hfloor
    (min_le_right _ _) hsq
  rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← mul_add]
  refine mul_le_mul_right ((measure_mono ?_).trans (measure_union_le _ _)) _
  intro z hz
  change r^ξ/4 < |S z| at hz
  change r^ξ/8 < |S' z| ∨ r^ξ/8 < |S z - S' z|
  by_contra! hn
  have hsum := abs_add_le (S z-S' z) (S' z)
  rw [sub_add_cancel] at hsum
  linarith [hn.1,hn.2]

#print axioms mid_plain_raw
end KineticRiesz.Pro.MainC
