module
public import KineticRiesz.Pro.MainCClipVelAverage
public import KineticRiesz.Pro.MainCMidDisplacement
public import KineticRiesz.Pro.MainCRemDiff
public import KineticRiesz.Pro.MainCMidPlainRaw
public import KineticRiesz.Pro.MainCClipThirdSum

/-! The weighted clipping estimate, including the two cases of the
split in the manuscript at line 3008. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Exponents KineticRiesz.LaneC.Sec2
open KineticRiesz.Impl.LaneC.LemPairAux KineticRiesz.Impl.LaneB.Vacuum
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneC.PropGradientAux

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {s CK Ca : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    {xs e₂ ε e a c₀ c₁ c₂ κ h₀ p ξ γ r c q g L U : ℝ}

theorem mid_scale_small {D C C₀ C₁ : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hC₀ : 0 ≤ C₀)
    (hC₁ : 0 ≤ C₁) (hU : 0 ≤ U) (hg : 0 < g)
    (hd : 3 ≤ d) (he : 0 ≤ e) (he1 : e < 1/2)
    (hpow : AllPowers d s xs e a c₀ c₁ c₂ κ p ξ γ)
    (hN : 1 ≤ (N:ℝ)) (hr : r ∈ Ioc (0:ℝ) 1)
    (hrt : r ≤ (N:ℝ)^(-c₀)) (hrc : r = (N:ℝ)^(-c))
    (ha : Acal d e N r ≤ r^(-2*e))
    (hh₀ : h₀ ∈ Ioc (0:ℝ) 1) (hL : r^ξ ≤ L) (hp : clipPowsP d e a ξ q c 2 ≤ -γ) :
    let b := bb d e κ N r
    let h := h₀*r^a
    let H := (N:ℝ)^(-q)
    ENNReal.ofReal (C₀ * (Real.sqrt N * r^rho d e + Acal d e N r * b^(3/2:ℝ))) +
        (ENNReal.ofReal C₁ * ENNReal.ofReal (U*(N:ℝ)^(-g)) + ENNReal.ofReal (2/L) *
          (ENNReal.ofReal (C * r^(2*xStar e)) + ENNReal.ofReal (D*Acal d e N r*r^(rho d e-1)*h^2*H))) ≤
      ENNReal.ofReal ((C₀*2+(C₁*U+(2*C+2*D))) * (N:ℝ)^(-min (g/2) (min (c₀*xStar e) γ))) := by
  intro b h H
  let z := min (g/2) (min (c₀*xStar e) γ)
  have hN₀ : 0 < (N:ℝ) := by linarith
  have hξ : ξ < xStar e := by linarith [hpow.hξκ,hpow.hξ,hpow.hkx]
  have hx : 0 < xStar e := by unfold xStar; linarith
  have hc := hpow.hc
  have hr₀ := hr.1
  have hxz : z ≤ c₀*xStar e := (min_le_right _ _).trans (min_le_left _ _)
  have hb : Real.sqrt N * r^rho d e + Acal d e N r * b^(3/2:ℝ) ≤ 2*(N:ℝ)^(-z) := by
    refine (mid_endpoint_power hd (by unfold beta; linarith) hpow.hkx hN₀ hr ha he1).trans ?_
    refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow hr₀.le hrt hx.le).trans ?_) (by norm_num)
    rw [← Real.rpow_mul hN₀.le,neg_mul]
    exact Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg hxz)
  have ht := mid_contact_clip hN hr₀ hrt hξ hpow.hξ hL hC
  have hs := mid_source_clip_power hN hr₀ hrc hD hh₀ hL hp
  change _ ≤ ENNReal.ofReal ((C₀*2+(C₁*U+(2*C+2*D))) * (N:ℝ)^(-z))
  rw [mul_add (ENNReal.ofReal (2/L)),add_mul,add_mul (C₁*U),add_mul (2*C),
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),mul_assoc C₀,mul_assoc C₁, ENNReal.ofReal_mul hC₁]
  refine add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hb hC₀))
    (add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _) (add_le_add
      (ht.trans (ENNReal.ofReal_le_ofReal ?_)) (hs.trans (ENNReal.ofReal_le_ofReal ?_))))
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN
      (neg_le_neg ((min_le_left _ _).trans (by linarith)))) hU
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg
      (hxz.trans (mul_le_mul_of_nonneg_left (by linarith) hc.le)))) (by positivity)
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN
      (neg_le_neg ((min_le_right _ _).trans (min_le_right _ _)))) (by positivity)

lemma mid_plain_pair {X : Type*} [MeasurableSpace X] {μ : Measure X} {A B C g₁ g₂ : ℝ}
    {Y V S : X → ℝ} (hN : 1 ≤ (N:ℝ)) (hL : 0 < L) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hS : ∀ x, S x = Y x + V x)
    (h₁ : ENNReal.ofReal A * μ {x | L/4 < |Y x|} ≤ ENNReal.ofReal (B*(N:ℝ)^(-g₁)))
    (h₂ : ENNReal.ofReal A * μ {x | L/8 < |V x|} ≤ ENNReal.ofReal (C*(N:ℝ)^(-g₂))) :
    ENNReal.ofReal A * μ {x | L/2 < |S x|} ≤ ENNReal.ofReal ((B+C)*(N:ℝ)^(-min g₁ g₂)) := by
  have hN₀ : 0 < (N:ℝ) := by linarith
  rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans ?_ (add_le_add (h₁.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg (min_le_left _ _))) hB)))
    (h₂.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg (min_le_right _ _))) hC))))
  rw [← mul_add]
  refine mul_le_mul_right ((measure_mono ?_).trans (measure_union_le _ _)) _
  intro x hx
  change L/2 < |S x| at hx
  rw [hS x] at hx
  change L/4 < |Y x| ∨ L/8 < |V x|
  by_contra! hn
  linarith [abs_add_le (Y x) (V x),hn.1,hn.2]

theorem mid_clip_at (hd35 : 3 ≤ d ∧ d ≤ 5) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT0 : 0 < (T:ℝ)) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    {e₂ xs ε a c₀ c₁ c₂ : ℝ} (hx : 5 ≤ d → 0 < xs ∧ xs < 1 / 4 ∧ s ≤ ((d : ℝ) - 1) / 2 - xs)
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂)
    {κ p ξ γ : ℝ} (hpow : AllPowers d s xs e a c₀ c₁ c₂ κ p ξ γ) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo (0:ℝ) δ₁, ∀ h₀ ∈ Ioc (0:ℝ) 1, ∀ i : ℕ,
    ∀ U g : ℝ, 0 ≤ U → 0 < g → ∃ C z : ℝ, 0 < z ∧
    ∀ᶠ N : ℕ in atTop, 2 ≤ N → ∀ {r R D : ℝ} {Cp : ℝ → ℝ}
      {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d},
      (N:ℝ)^(-c₁) ≤ r → r < (N:ℝ)^(-c₀) →
      WindowBounds K χ ψ f (aAt a₀ Zf) T N e c₀ r R (bb d e κ N r)
        (lam d e κ N r) (h₀*r^a) D Cp Q →
      ∀ t ∈ Icc (0:ℝ) T, ∀ L : ℝ, r^ξ ≤ L →
      let r₀ := (2:ℝ)^(-(i:ℝ))
      let c := -Real.log r / Real.log N
      let M := (N:ℝ)^(-shiftM d xs c₀ c₁ c)
      let H := (N:ℝ)^(-shiftQ d xs c₀ c₁ c)
      let h := h₀*r^a
      let b := bb d e κ N r
      let l := lam d e κ N r
      let Y := B K χ ψ f (aAt a₀ Zf) r b l h false Q
      let P := fun t p => project (fun t => densMeas (f t)) Y (t,p)
      let S := fun I : Finset (Fin N) => mid K χ ψ r₀ M δ H (alpha d e) r b h f a₀ Zf I P t
      (∀ del : Finset (Fin N), del.card ≤ 2 → ENNReal.ofReal (Acal d e N r) *
        prodLaw (f t) N {x | r^ξ/2 < |S (Finset.univ \ del) x|} ≤ ENNReal.ofReal (U*(N:ℝ)^(-g))) →
      Measurable (S Finset.univ) ∧
        (∫⁻ Z, clipCostAt L (S Finset.univ Z) (ustat (fluct (Kr K χ r) (f t)) Z) ∂prodLaw (f t) N) ≤
          ENNReal.ofReal (C*(N:ℝ)^(-z)) := by
  have hd : 2 ≤ d := by omega
  obtain ⟨κS,hκS,δ₁,hδ₁,hδ₁1,hreg⟩ := mid_regime hd35 hr hx hrow
  obtain ⟨_,he,he1,hα1,hαs,_,_,_,ha,_,hc₁,hc₂,_⟩ := row_facts hd35 hr hx hrow
  have hβ : 0 ≤ beta e := by unfold beta; linarith
  have hxe : 0 < xStar e := by unfold xStar; linarith
  obtain ⟨A,hA,hforce⟩ := mid_force_scale hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ
    hpow.toFirstPowers
  refine ⟨δ₁,hδ₁,?_⟩
  intro δ hδ h₀ hh₀ i U g hU hg
  have hr₀ : 0 < (2:ℝ)^(-(i:ℝ)) := by positivity
  obtain ⟨τ,hτ,C,D,C₀,C₁,hC,hD,hC₀,hC₁,N₁,hdel⟩ := mid_clip_rate hd hK2 hs hKb hr hw hf₀ ha₀
    hT hsol hZ hχ hr₀ hd35 ⟨i,rfl⟩ hκS hαs he1 δ hδ.1 (hδ.2.trans_le hδ₁1) hψ c₂
  obtain ⟨N₂,hreg'⟩ := hreg δ hδ.1 hδ.2 h₀ hh₀.2 _ hr₀ τ hτ
  let z := min (g/2) (min (c₀*xStar e) γ)
  have hz : 0 < z := lt_min (by positivity) (lt_min (mul_pos hpow.hc hxe) hpow.hγ)
  let B₁ := (2*A)^2 + U
  let B₂ := C₀*2+(C₁*U+(2*C+2*D))
  refine ⟨max B₁ B₂,z,hz,?_⟩
  filter_upwards [eventually_ge_atTop N₁,eventually_ge_atTop N₂] with N hN₁ hN₂
  intro hN r R D' Cp Q h₁ h₀' hQ t ht L hL r₀ c M H h b l Y P S htail
  have hN1 : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN0 : 0 < (N:ℝ) := by linarith
  have hrp := hQ.hr
  have hr1 := hQ.hr1.trans (by norm_num : (1:ℝ)/2 ≤ 1)
  have h₂ := (Real.rpow_le_rpow_of_exponent_le hN1.le (neg_le_neg hpow.hc2)).trans h₁
  have hp := (shift_params_radius hrow hN1 h₂ h₀').2.2
  obtain ⟨hR,_,_,hhτ⟩ := hreg' N hN₂ r h₁ h₀' _ _ hp
  have hH := KineticRiesz.Impl.LaneC.PropGradientAux.shiftRegime_H_pos hR
  have hM := shiftRegime_M_pos hR
  obtain ⟨hb',hb⟩ := bb_bounds hN1.le hrp hr1 h₂ (hc₁.trans_le hc₂).le hβ
    (by linarith [hpow.hα,hpow.hξκ,hpow.hξ]) hpow.hlam.le
  have hbb : b ∈ Ioc (0:ℝ) 1 := ⟨(Real.rpow_pos_of_pos hN0 _).trans_le hb',hb⟩
  have hc : c ∈ Ioc c₀ c₁ := logdiv_third hN1 h₁ h₀'
  have hscale : (N:ℝ)^(-c) = r := rpow_neg_logdiv hN1 hrp
  have hP : Measurable (P t) := by
    have hP' := (projected_transport hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hrp
      hbb.1 hN hQ.hR hQ.hR1 hQ.hh hQ.hh1 hQ.hr1 hb hQ.hl false hQ.path).2.1
    exact (hP'.continuousOn.comp_continuous
      (show Continuous (fun p : Phase d × Phase d => (t,p)) from continuous_const.prodMk continuous_id)
      (fun _ => ⟨ht,mem_univ _⟩)).measurable
  have hS : Measurable (S Finset.univ) :=
    mid_meas hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr₀ hM hH hrp hbb.1 hQ.hh ht hP _
  have hL₀ : 0 < r^ξ := by positivity
  refine ⟨hS,?_⟩
  rcases le_total (r^(-2*e)) (Acal d e N r) with hbig | hsmall
  · obtain ⟨hm,hv⟩ := hforce N r ⟨hrp,hQ.hr1⟩ t ht
    have ht' := htail ∅ (by simp)
    rw [Finset.sdiff_empty] at ht'
    refine (mid_large hL₀ hL hbig hrp hN0 (by positivity : (0:ℝ) ≤ 2*A) ht' hm hv hU).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul (le_max_left B₁ B₂)
      (Real.rpow_le_rpow_of_exponent_le hN1.le (neg_le_neg (min_le_left _ _)))
      (by positivity) (le_max_of_le_left (by unfold B₁; positivity)))
  have hplain (p : Tag N) (_ : p.1 ≠ p.2) : ENNReal.ofReal (Acal d e N r) *
      (∫⁻ Z, (if L/2 < |S (afterTag p) Z| then (1:ℝ≥0∞) else 0) ∂prodLaw (f t) N) ≤
      ENNReal.ofReal (U*(N:ℝ)^(-g)) :=
    (mul_le_mul_right (mid_clip_probability hL₀ hL) _).trans (htail (pairSet p) (card_pairSet_le p))
  have hq := rem_is_unshifted (by omega : d ≠ 2) hd hK2 hKb hr hw hsol hZ hN ht (hQ.path t ht)
  refine (hdel N hN₁ H M hR t ht b hbb r ⟨hrp,hQ.hr1⟩ h₂ hb' h ⟨hQ.hh,hhτ⟩ hsmall
    Q hq l L (hL₀.trans_le hL) _ hplain).trans ?_
  have hpp := (hpow.hmid _ hc _ _ hp).2 2
  exact (mid_scale_small hC hD hC₀ hC₁ hU hg hd35.1 he he1 hpow hN1.le ⟨hrp,hr1⟩
    h₀'.le hscale.symm hsmall hh₀ hL hpp).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right B₁ B₂) (by positivity)))

#print axioms mid_scale_small
#print axioms mid_plain_pair
#print axioms mid_clip_at
end KineticRiesz.Pro.MainC
