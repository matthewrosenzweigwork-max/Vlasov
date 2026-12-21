module
public import KineticRiesz.Pro.MainCMidDecay
public import KineticRiesz.Pro.MainCMidCharge
public import KineticRiesz.Impl.LaneC.LemFieldderRepeatSum
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC.Mid
open KineticRiesz.Exponents KineticRiesz.LaneC.Sec2
open KineticRiesz.Impl.LaneC.LemFieldderAux


open KineticRiesz.Pro.MainC.Fine

theorem kernel_le {α r τ x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (hα : 1 ≤ α)
    (hr : 0 < r) (hτ : 0 < τ) (hl : τ ≤ 1) :
    (r+τ)^(-α) ≤ r^(-α+(1-x)) * τ^(-(1-x)) ∧
    τ * (r+τ)^(-α) ≤ r^(-(max (α-(2-x)) 0)) * τ^(-(1-x)) := by
  have hx0 := hx.1
  have hx1 := hx.2
  constructor
  · rw [show -α+(1-x) = -(α-(1-x)) by ring]
    exact rpow_sum_neg_le hr hτ (by linarith) (by linarith)
  rcases le_total (2-x) α with h | h
  · rw [max_eq_left (by linarith : 0 ≤ α-(2-x))]
    refine le_trans (mul_le_mul_of_nonneg_left (rpow_sum_neg_le hr hτ (by linarith) h) hτ.le)
      (le_of_eq ?_)
    rw [mul_left_comm,mul_comm τ,← Real.rpow_add_one hτ.ne']
    congr 2
    ring
  · rw [max_eq_right (by linarith : α-(2-x) ≤ 0),neg_zero,Real.rpow_zero,one_mul]
    refine le_trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hτ (le_add_of_nonneg_left hr.le) (by linarith : -α ≤ 0)) hτ.le) ?_
    rw [mul_comm,← Real.rpow_add_one hτ.ne']
    exact Real.rpow_le_rpow_of_exponent_ge hτ hl (by linarith)

private theorem price_integral {A B h t x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hh : h ∈ Ioc (0:ℝ) 1) (ht : 0 ≤ t) {F : ℝ → ℝ}
    (hF : ∀ τ, 0 < τ → τ ≤ h → F τ ≤ A + B * τ^(-(1-x))) :
    (∫⁻ u in Ioc (max (t-h) 0) t, ENNReal.ofReal (F (t-u))) ≤
      ENNReal.ofReal ((1/x) * (A*h+B)) := by
  have h0 : max (t-h) 0 ≤ t := max_le (by linarith [hh.1]) ht
  have h1 : t - max (t-h) 0 ≤ h := by linarith [le_max_left (t-h) 0]
  have hi := lintegral_lag_rpow_le h0 (h1.trans hh.2) (by linarith [hx.1] : 1-x < 1)
  rw [Real.one_rpow,sub_sub_cancel] at hi
  calc
    _ ≤ ∫⁻ u in Ioc (max (t-h) 0) t, ENNReal.ofReal A +
        ENNReal.ofReal B * ENNReal.ofReal ((t-u)^(-(1-x))) := by
      apply lintegral_mono_ae
      have ht' : ∀ᵐ u : ℝ, u ≠ t := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae ht'] with u hu hne
      rw [← ENNReal.ofReal_mul hB]
      exact (ENNReal.ofReal_le_ofReal (hF (t-u) (sub_pos.mpr (lt_of_le_of_ne hu.2 hne))
        (by linarith [hu.1]))).trans ENNReal.ofReal_add_le
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal h + ENNReal.ofReal B * ENNReal.ofReal (1/x) := by
      rw [lintegral_add_left measurable_const,setLIntegral_const,Real.volume_Ioc,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal h1) _) (mul_le_mul_right hi _)
    _ ≤ _ := by
      have hh0 := hh.1
      have hx0 := hx.1
      rw [← ENNReal.ofReal_mul hA,← ENNReal.ofReal_mul hB,← ENNReal.ofReal_add
        (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by rw [mul_add]; exact add_le_add (le_mul_of_one_le_left (by positivity) ((one_le_div hx0).mpr hx.2)) (le_of_eq (mul_comm _ _)))


theorem field_sq {n e H : ℝ} (hH : H ∈ Ioc (0:ℝ) 1)
    (hn : 0 < n) (he : e ≤ 1/2) :
    H*(n^(-(1/2:ℝ))*H^(-e))^2 ≤ 1/n := by
  have hh := hH.1
  have h1 : (n^(-(1/2:ℝ)))^2 = 1/n := by
    rw [sq,←Real.rpow_add hn, show -(1/2:ℝ) + -(1/2) = -1 by norm_num, Real.rpow_neg_one,one_div]
  rw [mul_pow,h1,mul_left_comm,sq,←Real.rpow_add hh,mul_comm H,
    ←Real.rpow_add_one hh.ne']
  exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hh.le hH.2 (by linarith))

def lagConst (C L P A S E : ℝ) :=
  8*L*P*C*A + 4*L*P*C*E + 2*L*P*(2+C)*S

private theorem charge_numeric {w v P Y J Q h H τ F U Z n : ℝ}
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hp : 0 ≤ P) (hy : 0 ≤ Y)
    (hj : 0 ≤ J) (hq : 0 ≤ Q) (hh : 0 ≤ h) (ht : 0 ≤ τ) (hH : H ∈ Ioc (0:ℝ) 1)
    (hth : τ ≤ h) (hn : 0 ≤ n) (hA : J ≤ F) (hB : τ*J ≤ U)
    (hZ : H * Z ≤ n) :
    w*h*H*Z ≤ w*h*(P+Y+n) + w*n*U ∧
    w*τ*(P+n*J + (Y+H^2*n*J+n)) ≤ 2*(w*h*(P+Y+n) + w*n*U) ∧
    v*(Q+n*J) ≤ v*Q + v*n*F := by
  have hU := (mul_nonneg ht hj).trans hB
  have hH2 : H^2 ≤ 1 := pow_le_one₀ hH.1.le hH.2
  refine ⟨?_,?_,?_⟩
  · rw [mul_assoc _ H]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact mul_le_mul_of_nonneg_left (hZ.trans
      (le_add_of_nonneg_left (add_nonneg hp hy))) (mul_nonneg hw hh)
  · have h1 : τ * (P+Y+n) ≤ 2 * h * (P+Y+n) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (1+H^2)*(τ*J) ≤ 2*U :=
      mul_le_mul (by linarith) hB (by positivity) (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_left h1 hw,
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hw hn)]
  · rw [mul_add,← mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hA (mul_nonneg hv hn))


theorem lag_rate {d : ℕ} {C L P h H r t A S E e M p n : ℝ}
    (hc : 0 ≤ C) (hl : 0 ≤ L) (hp : 0 ≤ P) (ha : 0 ≤ A) (hs : 0 ≤ S) (hE : 0 ≤ E)
    (hH : H ∈ Ioc (0:ℝ) 1) (hh : h ∈ Ioc (0:ℝ) 1) (hr : 0 < r) (ht : 0 ≤ t)
    (hα : 1 ≤ alpha d e) (he : 0 ≤ e) (he1 : e < 1/2) (hM : 0 < M) (hn : 0 < n) :
    let α := alpha d e
    ENNReal.ofReal n * (∫⁻ u in Ioc (max (t-h) 0) t, ENNReal.ofReal
      (pairRate d C L P h H r α (t-u) (shiftCost d H e A r n)
        (devCost d e M E r α n (t-u)) (pushCost d H E r α n (t-u))
        (scoreCost d p h H e S r α n (t-u)))) ≤
      ENNReal.ofReal (lagConst C L P A S E * (1/xStar e) * rate d e h H M p n r) := by
  intro α
  have hH0 := hH.1
  have hh0 := hh.1
  have hx : xStar e ∈ Ioc (0:ℝ) 1 := by unfold xStar; constructor <;> linarith
  let Z := n^(-(1/2:ℝ))*H^(-e)
  let Q := n^(-(1-p⁻¹))*(h*H*Z/r)^(2*(1-1/p))
  let X := r^(-(α+1))*h*(M^rho d e+H^2*n^(-etaStar d)+1/n)
  let Y := r^(-(α+1))*(1/n)*r^(-(max (α-(2-xStar e)) 0))
  let U := r^(-α)*Q
  let V := r^(-α)*(1/n)*r^(-α+(1-xStar e))
  let G := lagConst C L P A S E
  let W := fun τ => pairRate d C L P h H r α τ (shiftCost d H e A r n)
    (devCost d e M E r α n τ) (pushCost d H E r α n τ) (scoreCost d p h H e S r α n τ)
  have hZ : 0 < Z := by unfold Z; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hX : 0 ≤ X := by unfold X; positivity
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hU : 0 ≤ U := by unfold U; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  have hG : 0 ≤ G := by unfold G lagConst; positivity
  have hW (τ : ℝ) (hτ : 0 < τ) (hτh : τ ≤ h) :
      W τ ≤ G*r^d*(X+U) + G*r^d*(Y+V)*τ^(-(1-xStar e)) := by
    let R := τ^(-(1-xStar e))
    have hR : 0 ≤ R := by unfold R; positivity
    obtain ⟨h1,h2⟩ := kernel_le hx hα hr hτ (hτh.trans hh.2)
    obtain ⟨ha',hb',hc'⟩ := charge_numeric (w:=r^(-(α+1))) (v:=r^(-α))
      (P:=M^rho d e) (Y:=H^2*n^(-etaStar d)) (n:=1/n)
      (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) hQ hh0.le hτ.le hH hτh (by positivity)
      h1 h2 (field_sq hH hn he1.le)
    have h3 := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left ha' (show 0 ≤ 8*L*P*C*A*r^d by positivity))
      (mul_le_mul_of_nonneg_left hb' (show 0 ≤ 2*L*P*C*E*r^d by positivity)))
      (mul_le_mul_of_nonneg_left hc' (show 0 ≤ 2*L*P*(2+C)*S*r^d by positivity))
    have h4 : (8*L*P*C*A*r^d*(X+Y*R) + 2*L*P*C*E*r^d*(2*(X+Y*R)) +
        2*L*P*(2+C)*S*r^d*(U+V*R)) ≤ G*r^d*(X+U) + G*r^d*(Y+V)*R := by
      have h₁ : 0 ≤ (8*L*P*C*A+4*L*P*C*E)*r^d*(U+V*R) := by positivity
      have h₂ : 0 ≤ 2*L*P*(2+C)*S*r^d*(X+Y*R) := by positivity
      unfold G lagConst
      linarith only [h₁,h₂]
    refine le_trans (le_of_eq ?_) (h3.trans (le_trans (le_of_eq ?_) h4))
    · unfold W pairRate fieldCost shiftCost devCost pushCost scoreCost Q Z
      dsimp only [α]
      ring
    · unfold X Y U V R
      ring
  refine (mul_le_mul_right (price_integral hx (by positivity) (by positivity) hh ht hW)
    (ENNReal.ofReal n)).trans_eq ?_
  rw [←ENNReal.ofReal_mul hn.le]
  refine congrArg ENNReal.ofReal ?_
  unfold G X U Q Z Y V rate
  dsimp only [α]
  ring

#print axioms lag_rate
end KineticRiesz.Pro.MainC.Mid
