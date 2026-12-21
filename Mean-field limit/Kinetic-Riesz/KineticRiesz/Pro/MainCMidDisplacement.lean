module
public import KineticRiesz.Pro.MainCMidTail
public import KineticRiesz.Pro.MainCMidTailPower
public import KineticRiesz.Pro.MainCClipMidRegime
public import KineticRiesz.Pro.MainCMidDecay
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

namespace Mid

open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.ShiftsAux
open KineticRiesz.Impl.LaneC.PropGradientAux Fine
variable {s xs e₂ ε e a c₀ c₁ c₂ κ h₀ p ξ γ : ℝ} {n₀ N₀ : ℕ}

theorem displacement_tail
    (hd35 : 3 ≤ d ∧ d ≤ 5)
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hrange : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hx : 5 ≤ d → 0 < xs ∧ xs < 1/4 ∧ s ≤ ((d:ℝ)-1)/2-xs)
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo (0:ℝ) δ₁, ∀ h₀ ∈ Ioc (0:ℝ) 1, ∀ n₀ : ℕ, (2:ℝ)^(-(n₀:ℝ)) ≤ 1/2 →
    ∀ {κ p ξ γ : ℝ}, 0 < κ → AllPowers d s xs e a c₀ c₁ c₂ κ p ξ γ →
    ∀ {N₀ : ℕ}, shiftBounds K χ ψ f a₀ T Zf xs e a c₀ c₁ c₂ κ δ h₀ p n₀ N₀ →
    ∃ C g : ℝ, 0 ≤ C ∧ 0 < g ∧ ∀ᶠ N : ℕ in atTop, 2 ≤ N → ∀ n : ℕ, n₀ ≤ n →
      (N:ℝ)^(-c₁) ≤ (2:ℝ)^(-(n:ℝ)) → (2:ℝ)^(-(n:ℝ)) < (N:ℝ)^(-c₀) →
    ∀ t ∈ Icc (0:ℝ) T,
    let r := (2:ℝ)^(-(n:ℝ))
    let c := -Real.log r / Real.log N
    let r₀ := (2:ℝ)^(-(n₀:ℝ))
    let M := (N:ℝ)^(-shiftM d xs c₀ c₁ c)
    let H := (N:ℝ)^(-shiftQ d xs c₀ c₁ c)
    let h := h₀ * r^a
    let b := bb d e κ N r
    ∀ del : Finset (Fin N), del.card ≤ 2 →
    let I := Finset.univ \ del
    let W := fun ζ => midW K χ ψ r₀ M δ H (alpha d e) r b h (max (t-h) 0) t ζ f a₀ Zf I I (fun u => 1-(t-u)/h)
    ENNReal.ofReal (Acal d e N r) *
      densAtN f t N {z | r^ξ/8 < |W 1 z - W 0 z|} ≤ ENNReal.ofReal (C*(N:ℝ)^(-g)) := by
  obtain ⟨κS,hκS,δ₁,hδ₁,hδ₁1,hreg⟩ := mid_regime hd35 hrange hx hrow
  obtain ⟨_,he,he1,hα1,hαs,hαd,_,_,ha,_,hc₁,hc₂,_⟩ := row_facts hd35 hrange hx hrow
  have he0 : 0 < e := by
    rcases hrow with ⟨hd,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨hd,rfl,_⟩|⟨hd,_⟩
    · omega
    · norm_num
    · norm_num
    · linarith [(hx hd.symm.le).2.1]
    · omega
  have hβ : 0 ≤ beta e := by unfold beta; linarith
  have hc₂0 := hc₁.trans_le hc₂
  refine ⟨δ₁,hδ₁,?_⟩
  intro δ hδ h₀ hh₀ n₀ hn₀ κ p ξ γ hκ hpow N₀ hshift
  have hr₀ : 0 < (2:ℝ)^(-(n₀:ℝ)) := by positivity
  obtain ⟨τ,hτ,A,hA,N₁,hm⟩ := Deleted.afield_hit hd35 K s hs hK2 CK hKb hrange w f₀ hw hf₀ ha₀ T hT f Φ
    hsol Zf hZ χ hχ _ hr₀ hn₀ ⟨n₀,rfl⟩ e κS 1 hκS he1 hα1 hαs hαd δ hδ.1
    (hδ.2.trans_le hδ₁1) c₂ (c₂*beta e) hc₂0.le (by positivity) he0
  obtain ⟨N₂,hreg'⟩ := hreg δ hδ.1 hδ.2 h₀ hh₀.2 _ hr₀ τ hτ
  obtain ⟨_,⟨G,g,hg,hG⟩,_⟩ := hshift hd35
  have hd : 2 ≤ d := by omega
  obtain ⟨C,hj⟩ := jacControl_exists hd hK2 hs hKb hrange hw hsol hZ
  have hC := hj.1
  obtain ⟨L,P,hL,hP,hi⟩ := Deleted.interp_cost hd hK2 hs hKb hrange hw hsol hZ hf₀ hχ ha₀ hT hψ hαs hj
  refine ⟨256*C^2*|G|^2 + 32*L*P*C*A,γ,by positivity,hpow.hγ,?_⟩
  filter_upwards [eventually_ge_atTop N₁,eventually_ge_atTop N₂,eventually_ge_atTop N₀] with N hN₁ hN₂ hN₀
  intro hN n hn h₁ h₀' t ht r c r₀ M H h b del hdel I W
  have hN1 : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN0 : 0 < (N:ℝ) := by linarith
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := ((dyadic_le_iff _ _).mpr hn).trans (hn₀.trans (by norm_num))
  have h₂ := (Real.rpow_le_rpow_of_exponent_le hN1.le (neg_le_neg hpow.hc2)).trans h₁
  have hp := (shift_params_radius hrow hN1 h₂ h₀').2.2
  obtain ⟨hR,_,_,hhτ⟩ := hreg' N hN₂ r h₁ h₀' _ _ hp
  obtain ⟨_,hM,hH,_,hH1,_⟩ := regime_basic hκS hR
  obtain ⟨hb',hb⟩ := bb_bounds hN1.le hr hr1 h₂ hc₂0.le hβ (by linarith [hpow.hα]) hpow.hlam.le
  have hh : h ∈ Ioc (0:ℝ) (r^a) := ⟨mul_pos hh₀.1 (by positivity),
    mul_le_of_le_one_left (by positivity) hh₀.2⟩

  have hhh : h ∈ Ioc (0:ℝ) 1 := ⟨hh.1,hh.2.trans (Real.rpow_le_one hr.le hr1 ha.le)⟩
  have hbb : b ∈ Ioc (0:ℝ) 1 := ⟨(Real.rpow_pos_of_pos hN0 _).trans_le hb',hb⟩
  have hc : c ∈ Ioc c₀ c₁ := logdiv_third hN1 h₁ h₀'
  have hscale : (N:ℝ)^(-c) = r := rpow_neg_logdiv hN1 hr
  have hgrad : Deleted.gradient K χ ψ r₀ M δ H (alpha d e) r b f a₀ Zf I h t (ENNReal.ofReal |G|) := by
    intro η hη hη1 Q hQ hQ1 B o ζ hζ
    have hv := (hG N hN₀ hN n hn h₂ h₀' _ _ hp t ht del hdel η hη hη1).1 h₁ Q hQ hQ1 B o o ζ hζ
    have hstep : G * (N:ℝ)^(-g) ≤ |G| :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
        (mul_le_of_le_one_right (abs_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos hN1.le (by linarith)))
    have hq := hv.1.trans (ENNReal.ofReal_le_ofReal (hv.2.trans hstep))
    simpa only [if_pos h₁] using! hq
  have hmoment : Deleted.Moments K χ r₀ M δ H e r b h f a₀ Zf t A I := by
    intro u hu ζ hζ i j hij l m hl hm' α W'
    have hu0 := (le_max_right _ _).trans hu.1
    have htau : t-u ≤ τ := (sub_le_comm.mp ((le_max_left _ _).trans hu.1)).trans hhτ
    exact hm N hN₁ hN H M hR t ht u hu0 hu.2 htau ζ hζ I i j hij r hr hr1 h₂ b hb' hb l m hl hm'
  have hrc : r ∈ Ioc (0:ℝ) (1/2) := ⟨hr,((dyadic_le_iff _ _).mpr hn).trans hn₀⟩
  have hcon : Continuous (clipTriangle t h) := by unfold clipTriangle; fun_prop
  have hbound := Deleted.interp_bound (N:=N) (J := ENNReal.ofReal (interpRate d C L P h H r e A N))
    hd hK2 hs hKb hrange hw hsol hZ hf₀ hχ hr₀ hM δ hH (alpha d e) ha₀ hT hψ hr hbb ht hh.1
    hN hj I (show 0 < r^ξ/8 by positivity) hgrad (clipTriangle_meas t h) (clipTriangle_le t h)
    hcon.continuousOn (fun u hu hut => hi hr₀ hM ⟨hH,hH1⟩ hhh hrc hbb ht hu hut (clipTriangle t h)
      (clipTriangle_le t h u) N hN A hA I hmoment)
  have he (ζ : ℝ) :
      W ζ = midW K χ ψ r₀ M δ H (alpha d e) r b h (max (t-h) 0) t ζ f a₀ Zf I I (clipTriangle t h) := by
    funext z
    have hl : max (t-h) 0 ≤ t := max_le (sub_le_self _ hh.1.le) ht.1
    unfold W midW
    refine congrArg (((N:ℝ)-1)⁻¹ * ·) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hl] at hu
    rw [clipTriangle_eq hh.1 hu]
  rw [he 1,he 0]
  refine le_trans (mul_le_mul_right hbound _)
    (Deleted.cost_bound hN1.le (hpow.hmid c hc _ _ hp).2 hhh hh.2 hscale rfl
      hC.le (abs_nonneg G) hA hL hP)

#print axioms displacement_tail
end Mid
end KineticRiesz.Pro.MainC
