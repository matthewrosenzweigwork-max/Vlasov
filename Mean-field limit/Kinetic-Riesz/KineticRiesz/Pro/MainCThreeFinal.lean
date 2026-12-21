module
public import KineticRiesz.Pro.MainCThreeH
public import KineticRiesz.Pro.MainCThreeWindow
public import KineticRiesz.Pro.MainCThreePower

/-! The full retained first-range estimate in dimension three. -/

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

theorem mixed_three_sum (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT0 : 0 < (T:ℝ)) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    {e₂ xs ε e a c₀ c₁ c₂ κ p ξ γ h₀ : ℝ}
    (hd3 : d = 3) (htable : IsTableRow d e₂ xs ε e a c₀ c₁ c₂)
    (hpow : FirstPowers d s e a c₀ c₁ c₂ κ p ξ γ) (hh₀ : 0 < h₀) :
    ∃ i₀ : ℕ, ∀ i : ℕ, i₀ ≤ i → ∀ N₀ : ℕ, ∀ (C : ℝ) (Cp : ℝ → ℝ)
      (Q : ℕ → ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d),
    let r := fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ))
    let R := fun n => r n ^ (0.46 : ℝ)
    let b := fun (N : ℕ) n => bb d e κ N (r n)
    let l := fun (N : ℕ) n => lam d e κ N (r n)
    let h := fun n => h₀ * r n ^ a
    let cut := fun N n => inRange1 N c₀ (r n)
    let U := fun N n => B K χ ψ f (aAt a₀ Z) (r n) (b N n) (l N n) (h n) (cut N n) (Q N n)
    let μ := fun t => densMeas (f t)
    let P := fun N n => project μ (U N n)
    let G := fun N n t => remainder (μ t) (H K f (P N n) t)
    (∀ N, ∀ n ∈ kept i N₀ N c₁,
      WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ (r n) (R n) (b N n) (l N n) (h n) C Cp (Q N n)) →
    Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z,
      ∑ n ∈ kept i N₀ N c₀, ‖tripleStatistic (G N n t) z‖ₑ ∂prodLaw (f t) N) atTop (𝓝 0) := by
  have hda : (2:ℝ) < d := by rw [hd3]; norm_num
  have ha1 : a < 1 := by
    rcases htable with ⟨h,-⟩ | ⟨-,-,h,-⟩ | ⟨h,-⟩ | ⟨h,-⟩ | ⟨h,-⟩
    · omega
    · rw [h]; norm_num
    all_goals omega
  obtain ⟨CF,X,Y,hm⟩ := mixed_row hda hd K s hs hK2 CK hKb hr w f₀ hw hf₀ a₀ Ca ha₀
    T hT χ hχ ψ hψ f Φ hsol Z hZ hpow.hp
  obtain ⟨D,_,hM⟩ := centered_kernel_moment hd hK2 hs hKb hr hw hsol hZ hpow.hp.1.le hpow.hpd
  obtain ⟨_,_,hL,_⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (s_lt_of_eqRange hr) hw hsol
  have hKm := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  obtain ⟨rb,hrb,hlt⟩ := exists_lt_h ha1 hh₀
  have hc0 : ContinuousAt (fun r : ℝ => (CF:ℝ) * (h₀ * r ^ a) ^ 2) 0 :=
    continuousAt_const.mul ((continuousAt_const.mul
      (continuousAt_id.rpow_const (Or.inr hpow.ha.le))).pow 2)
  obtain ⟨δ,hδ,hsmall⟩ := Metric.continuousAt_iff.mp hc0 (1/32) (by norm_num)
  obtain ⟨i₀,hi₀⟩ := exists_dyadic_lt (lt_min hrb hδ)
  refine ⟨i₀,fun i hi N₀ C Cp Q => ?_⟩
  intro r R b l h cut U μ P G hQ
  refine dyadic_decay_tendsto (C := mixConst D X Y h₀ p)
    hpow.hc hpow.hγ hpow.hp.1.le hf₀ hsol
    (U := fun N n t => tripleStatistic (N := N) (G N n t)) (Eventually.of_forall fun N n hn => ?_)
  have hNr := (mem_kept.mp hn).2.2.2
  have hN := (mem_kept.mp hn).1
  have hin := (mem_kept.mp hn).2.2.1
  have hw' := hQ N n (kept_mono hpow.hc1 hn)
  have hb := hw'.hl.trans_le hw'.hlb
  have hrn : r n < min rb δ := hi₀ n (hi.trans hin)
  have hrh := hlt (r n) hw'.hr (hrn.le.trans (min_le_left _ _))
  have hCF : (CF:ℝ) * (h n) ^ 2 ≤ 1/32 := by
    have hu := hsmall (x := r n) (by
      rw [Real.dist_eq,sub_zero,abs_of_pos hw'.hr]
      exact hrn.trans_le (min_le_right _ _))
    simp only [Real.dist_eq,Real.zero_rpow hpow.ha.ne',mul_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),
      sub_zero] at hu
    exact (le_abs_self _).trans hu.le
  have hKR : KR K χ (R n) = fun _ => 0 := by
    funext y
    simp [KR,show d ≠ 2 by omega]
  have hLip : LipschitzWith 0 (KR K χ (R n)) := by rw [hKR]; exact LipschitzWith.const _
  have hpro := pairB_spatial_projection hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hw'.hr hb
    hN hw'.hR hw'.hR1 hw'.hh hw'.hh1 hw'.hr1 hw'.hb1 hw'.hl (cut N n) hw'.path
  have hc := H_canonical hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hw'.hr hb
    hN hw'.hR hw'.hR1 hw'.hh hw'.hh1 hw'.hr1 hw'.hb1 hw'.hl (cut N n) hw'.path
  have hi' := H_actual_integrable hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hw'.hr hb
    hN hw'.hR hw'.hR1 hw'.hh hw'.hh1 hw'.hr1 hw'.hb1 hw'.hl (cut N n) hw'.path
  obtain ⟨hU,_,_⟩ := projected_transport hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hw'.hr hb
    hN hw'.hR hw'.hR1 hw'.hh hw'.hh1 hw'.hr1 hw'.hb1 hw'.hl (cut N n) hw'.path
  refine ⟨hNr,?_⟩
  filter_upwards [pair_ae hsol hU,hpro,hc] with t ht hdiff hcanon
  have hts := Ioo_subset_Icc_self ht.1
  have : IsProbabilityMeasure (μ t) := isProbabilityMeasure_densMeas_sol hf₀ hsol hts
  have he := H_remove_middle (ν := μ) (U := U N n) K f hdiff
  obtain ⟨A,B,ha,hb',hcv,hA,hB⟩ := hm (cutoff := cut N n) (e := e) (E := 0)
    (by linarith [hpow.hα]) hN hw'.hr hw'.hr1 hrh hw'.hh (by linarith [hw'.hh1])
    (le_max_right (t - h n) 0) (max_le (by linarith [hw'.hh]) hts.1)
    (by linarith [le_max_left (t - h n) 0]) hts.2 hw'.hl hw'.hlb hw'.hb1 hLip
    (by simpa using hCF) (by simp [hKR]) (by simpa using hw'.hl.le) (hw'.path t hts)
  exact (mixed_H (μ := μ t) N hpow.hp.1.le hpow.hp.2.le hKm (hL t hts).continuous.measurable (hM t hts)
    (hi' t hts) hcanon.2 ht.2 hdiff he ha hb' hcv hA hB).trans
      (mixed_power hN hw'.hr (by linarith [hw'.hr1]) hh₀ hrh hNr hd3 hpow)

#print axioms mixed_three_sum
end KineticRiesz.Pro.MainC
