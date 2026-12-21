module
public import KineticRiesz.Pro.MainCDeleteFine
public import KineticRiesz.Pro.MainCDeleteTag

/-! Clip control from raw endpoint, contacts and conditional tails. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneM.Grad KineticRiesz.Impl.LaneB.Vacuum

open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.LemPairAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ α r b h t u s CK Ca e : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

open KineticRiesz.Impl.LaneB.LemStats

lemma clipCost_error (L : ℝ) (P : Measure (Config d N))
    {S : Config d N → ℝ} (hS : Measurable S)
    {b : Phase d → Phase d → ℝ} (hb : Measurable (Function.uncurry b))
    {V : Config d N → ℝ} {E D : ℝ≥0∞}
    (hE : ∫⁻ Z, ‖V Z - ustat b Z‖ₑ ∂P ≤ E)
    (hD : ∫⁻ Z, clipCostAt L (S Z) (ustat b Z) ∂P ≤ D) :
    ∫⁻ Z, clipCostAt L (S Z) (V Z) ∂P ≤ E + D := by
  have hm : Measurable fun Z => clipCostAt L (S Z) (ustat b Z) :=
    (Measurable.ite (measurableSet_lt measurable_const hS.abs)
      (measurable_ustat hb).abs measurable_const).ennreal_ofReal
  refine le_trans ?_ (add_le_add hE hD)
  rw [← lintegral_add_right _ hm]
  refine lintegral_mono fun Z => ?_
  rw [clipCostAt_eq,clipCostAt_eq]
  split_ifs
  · rw [mul_one,mul_one]
    exact (show ‖V Z‖ₑ ≤ _ from (le_of_eq (congrArg (fun x : ℝ => ‖x‖ₑ)
      (sub_add_cancel (V Z) (ustat b Z)).symm)).trans (enorm_add_le _ _))
  · rw [mul_zero]; exact bot_le

theorem clip_ustat_independent (hN : 2 ≤ N) (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
    {b : Phase d → Phase d → ℝ} (hb : Measurable (Function.uncurry b))
    {S : Finset (Fin N) → Config d N → ℝ} (hS : ∀ A, Measurable (S A))
    {L : ℝ} (hL : 0 < L) {C B D : ℝ≥0∞}
    (hC : ∫⁻ t, ‖Function.uncurry b t‖ₑ ∂μ.prod μ ≤ C)
    (hfix : ∀ p : Tag N, ∀ x y, S (afterTag p) (zdMap (pairSet p) x y) = S (afterTag p) y)
    (hB : ∀ p : Tag N, p.1 ≠ p.2 →
      ∫⁻ Z, (if L/2 < |S (afterTag p) Z| then (1:ℝ≥0∞) else 0) ∂Measure.pi (fun _ => μ) ≤ B)
    (hD : ∀ p : Tag N, p.1 ≠ p.2 →
      ∫⁻ Z, tagW b p Z * ‖S Finset.univ Z - S (afterTag p) Z‖ₑ ∂Measure.pi (fun _ => μ) ≤ D) :
    ∫⁻ Z, clipCostAt L (S Finset.univ Z) (ustat b Z) ∂Measure.pi (fun _ => μ) ≤
      (N : ℝ≥0∞) * (C * B + ENNReal.ofReal (2/L)*D) := by
  refine clip_ustat hN μ hb (hS _) (fun p hp => ?_)
  let F := fun Z => (if L/2 < |S (afterTag p) Z| then (1:ℝ≥0∞) else 0)
  have hm : Measurable F := Measurable.ite (measurableSet_lt measurable_const (hS _).abs)
    measurable_const measurable_const
  have hdel := deleted_indicator μ (pairSet p) (tagW b p) F (tagW_meas hb p) hm
    (tagW_del _ _) (B := B) (fun x => by simpa only [F, hfix p] using hB p hp)
  rw [mass_tag μ hb p hp] at hdel
  refine le_trans ?_ (add_le_add (hdel.trans (mul_le_mul_left hC _))
    (mul_le_mul_right (hD p hp) _))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left (show Measurable (fun Z => tagW b p Z * F Z) from (tagW_meas hb p).mul hm)]
  refine lintegral_mono fun Z => ?_
  refine (mul_le_mul_right (clip_factor hL (S Finset.univ Z) (S (afterTag p) Z)) (tagW b p Z)).trans ?_
  rw [mul_add,mul_left_comm (tagW b p Z) (ENNReal.ofReal (2/L))]
 

#print axioms clip_ustat_independent

end KineticRiesz.Pro.MainC
