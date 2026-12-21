module
public import KineticRiesz.Pro.MainCMidCharge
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

theorem extra_inputs
    (hd35 : 3 ≤ d ∧ d ≤ 5)
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂)
    (hpow : AllPowers d s xs e a c₀ c₁ c₂ κ p ξ γ)
    (hshift : shiftBounds K χ ψ f a₀ T Zf xs e a c₀ c₁ c₂ κ δ h₀ p n₀ N₀) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ n : ℕ, n₀ ≤ n →
      (N:ℝ)^(-c₁) ≤ (2:ℝ)^(-(n:ℝ)) → (2:ℝ)^(-(n:ℝ)) < (N:ℝ)^(-c₀) →
    ∀ t ∈ Icc (0:ℝ) T,
    let r := (2:ℝ)^(-(n:ℝ))
    let c := -Real.log r / Real.log N
    let r₀ := (2:ℝ)^(-(n₀:ℝ))
    let M := (N:ℝ)^(-shiftM d xs c₀ c₁ c)
    let H := (N:ℝ)^(-shiftQ d xs c₀ c₁ c)
    let h := h₀ * r^a
    let b := bb d e κ N r
    ∀ u ∈ Icc (max (t-h) 0) t, extraMoments K χ r₀ M δ H (alpha d e) r b f a₀ Zf t u
      (devCost d e M E r (alpha d e) N (t-u)) (pushCost d H E r (alpha d e) N (t-u)) N := by
  obtain ⟨⟨CD,hD⟩,_,⟨CO,hO⟩⟩ := hshift hd35
  let E := max |CD| |CO|
  refine ⟨E,(abs_nonneg _).trans (le_max_left _ _),?_⟩
  intro N hN₀ hN n hn h₁ h₀' t ht r c r₀ M H h b u hu i j hij l m hl hm
  have hN1 : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN0 : 0 < (N:ℝ) := by linarith
  have hr : 0 < r := by unfold r; positivity
  have h₂ := (Real.rpow_le_rpow_of_exponent_le hN1.le (neg_le_neg hpow.hc2)).trans h₁
  have hp := (shift_params_radius hrow hN1 h₂ h₀').2.2
  have ho := (hO N hN₀ hN n hn h₂ h₀' _ _ hp t ht u hu (fun h => (absurd h₁ (not_le.mpr h)))
    i j hij (Sum.inr (Sum.inl 1)) (by simp) (by simp) l m hl hm).2
  have hd := (hD N hN₀ hN n hn h₂ h₀' _ _ hp t ht u hu (fun h => (absurd h₁ (not_le.mpr h)))
    i j hij (Sum.inr (Sum.inl 1)) (by simp) (by simp) l m hl hm).2
  simp only [if_pos h₁] at ho hd
  have hmo : CO ≤ E := (le_abs_self _).trans (le_max_right _ _)
  have hmd : CD ≤ E := (le_abs_self _).trans (le_max_left _ _)
  have hM : 0 < M := by unfold M; positivity
  have hH : 0 < H := by unfold H; positivity
  have hτ := sub_nonneg.mpr hu.2
  refine ⟨ho.trans ?_,hd.trans ?_⟩
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmo (pow_nonneg hr.le _)) (by positivity))
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmd (pow_nonneg hr.le _)) (by positivity))

theorem moment_inputs
    (hd35 : 3 ≤ d ∧ d ≤ 5)
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ)
    (hx : 5 ≤ d → 0 < xs ∧ xs < 1/4 ∧ s ≤ ((d:ℝ)-1)/2-xs)
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo (0:ℝ) δ₁, ∀ h₀ ∈ Ioc (0:ℝ) 1, ∀ n₀ : ℕ, (2:ℝ)^(-(n₀:ℝ)) ≤ 1/2 →
    ∀ {κ p ξ γ : ℝ}, 0 < κ → AllPowers d s xs e a c₀ c₁ c₂ κ p ξ γ →
    ∃ A S : ℝ, 0 ≤ A ∧ 0 ≤ S ∧ ∀ᶠ N : ℕ in atTop, 2 ≤ N → ∀ n : ℕ, n₀ ≤ n →
      (N:ℝ)^(-c₁) ≤ (2:ℝ)^(-(n:ℝ)) → (2:ℝ)^(-(n:ℝ)) < (N:ℝ)^(-c₀) →
    ∀ t ∈ Icc (0:ℝ) T,
    let r := (2:ℝ)^(-(n:ℝ))
    let c := -Real.log r / Real.log N
    let r₀ := (2:ℝ)^(-(n₀:ℝ))
    let M := (N:ℝ)^(-shiftM d xs c₀ c₁ c)
    let H := (N:ℝ)^(-shiftQ d xs c₀ c₁ c)
    let h := h₀ * r^a
    let b := bb d e κ N r
    M > 0 ∧ H ∈ Ioc (0:ℝ) 1 ∧ h ∈ Ioc (0:ℝ) 1 ∧ b ∈ Ioc (0:ℝ) 1 ∧
    Moments K χ r₀ M δ H e r b h f a₀ Zf t p A S N ∧
    rate d e h H M p N r ≤ 6*(N:ℝ)^(-decay e γ) := by
  obtain ⟨κS,hκS,δ₁,hδ₁,hδ₁1,hreg⟩ := mid_regime hd35 hr hx hrow
  obtain ⟨_,he,he1,hα1,hαs,hαd,_,_,ha,_,hc₁,hc₂,_⟩ := row_facts hd35 hr hx hrow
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
  intro δ hδ h₀ hh₀ n₀ hn₀ κ p ξ γ hκ hpow
  have hr₀ : 0 < (2:ℝ)^(-(n₀:ℝ)) := by positivity
  obtain ⟨τ,hτ,A,S,hA,hS,N₁,hm⟩ := moments hd35 K s hs hK2 CK hKb hr w f₀ hw hf₀ ha₀ T hT f Φ
    hsol Zf hZ χ hχ _ hr₀ hn₀ ⟨n₀,rfl⟩ e κS 1 hκS he1 hα1 hαs hαd δ hδ.1
    (hδ.2.trans_le hδ₁1) c₂ (c₂*beta e) hc₂0.le (by positivity) he0 p hpow.hp.1 hpow.hp.2.le hpow.hpd
  obtain ⟨N₂,hreg'⟩ := hreg δ hδ.1 hδ.2 h₀ hh₀.2 _ hr₀ τ hτ
  refine ⟨A,S,hA,hS,?_⟩
  filter_upwards [eventually_ge_atTop N₁,eventually_ge_atTop N₂] with N hN₁ hN₂
  intro hN n hn h₁ h₀' t ht r c r₀ M H h b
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
  refine ⟨hM,⟨hH,hH1⟩,⟨hh.1,hh.2.trans (Real.rpow_le_one hr.le hr1 ha.le)⟩,
    ⟨(Real.rpow_pos_of_pos hN0 _).trans_le hb',hb⟩,
    hm N hN₁ hN H M hR t ht h ⟨hh.1,hhτ⟩ r hr hr1 h₂ b hb' hb,?_⟩
  have hc : c ∈ Ioc c₀ c₁ := logdiv_third hN1 h₁ h₀'
  have hdec := mid_margins hx hrow hpow hc hp
  have hscale : (N:ℝ)^(-c) = r := rpow_neg_logdiv hN1 hr
  have hh' : h ∈ Ioc (0:ℝ) (((N:ℝ)^(-c))^a) := by rw [hscale]; exact hh
  have hd := rate_decay hdec hN1.le hpow.hp.1 hh'
  rw [hscale] at hd
  exact hd

#print axioms extra_inputs
#print axioms moment_inputs
end Mid
end KineticRiesz.Pro.MainC
