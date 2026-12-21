module
public import KineticRiesz.Ext.KRTagMoment.Visit
public import KineticRiesz.Ext.SF14.ScoreFree
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Pro.MainC KineticRiesz.Pro.SF
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.PairFlow
open KineticRiesz.Impl.LaneC.LemPairAux KineticRiesz.Fluct
variable {d : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Z : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
  {L : ℝ≥0} {C : ℝ≥0∞} {α δ : ℝ}


theorem raw_row_scale (hd : 2 ≤ d) (ha : 1 ≤ α) (hδ : δ ∈ Ioc (0:ℝ) 1)
    (hC : C ≠ ⊤) (Cw Me M1 : ℝ) {M s : ℝ} (hM : 0 ≤ M) (hs : 1+s ≤ α) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ {Pd r h : ℝ} {t : Icc (0:ℝ) T},
    Window K χ f Z L t h → Control K f Z L Cw Me M1 Pd t →
    0 < r → r ≤ 1/2 → ∀ z : Phase d, ∀ k : Pos d → ℝ≥0∞,
    PairDecay k z.1 C α → (∀ x, k x ≠ ⊤) →
    ∀ D : Phase d × Phase d → ℝ≥0∞,
      (∀ q, D q ≤ ENNReal.ofReal (4*(M*r^(-(2+s)))*h) * occ Z t h (2*r) q) →
      ∫⁻ w, k w.1 * D (w,z) ∂densMeas (f t)
       ≤ B * ENNReal.ofReal (r^((d:ℝ)-2*α-δ)) := by
  obtain ⟨U,hU,hv⟩ := visit_weighted (K:=K) (χ:=χ) (f:=f) (Z:=Z) (L:=L)
    hd ha hδ hC Cw Me M1
  let a := lagPower d α δ + δ
  refine ⟨ENNReal.ofReal (4*M*2^a) * U,by finiteness,?_⟩
  intro Pd r h t W ctl hr hr1 z k hk hfin D hD
  have hb : 4*(M*r^(-(2+s)))*h ≤ 4*M*r^(-α-1) := by
    rw [← mul_assoc]
    apply le_trans (mul_le_of_le_one_right (by positivity) W.le)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hr (by linarith) (by linarith)) (by positivity)
  have hv' := hv W ctl (r:=2*r) (by positivity) (by linarith) z k hk hfin
  have hm := mul_le_mul_right hv' (ENNReal.ofReal (4*M*r^(-α-1)))
  refine le_trans ?_ (hm.trans_eq ?_)
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w => ?_
    rw [mul_left_comm (ENNReal.ofReal _)]
    exact mul_le_mul_right ((hD _).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hb) _)) _
  · have hq : (4*M*r^(-α-1)) * (2*r)^a = 4*M*2^a*r^((d:ℝ)-2*α-δ) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le,
        show (d:ℝ)-2*α-δ = -α-1 + a by unfold a lagPower; ring,Real.rpow_add hr (-α-1) a]
      ring
    change _ * (U * ENNReal.ofReal ((2*r)^a)) = _
    rw [mul_left_comm _ U, ← ENNReal.ofReal_mul (by positivity), hq,
        ENNReal.ofReal_mul (by positivity : 0 ≤ 4*M*2^a)]
    ac_rfl

#print axioms raw_row_scale
end KineticRiesz.Pro.Tagged
