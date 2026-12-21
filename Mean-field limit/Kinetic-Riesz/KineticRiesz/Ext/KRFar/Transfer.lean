module
public import KineticRiesz.Ext.KRFar.Forces
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged.FarField
open KineticRiesz.Fluct KineticRiesz.Pro.Fluct

variable {d k m N : ℕ} {T : ℝ≥0} {K A : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {ψ : Phase d → ℝ} {R C : ℝ}


def G (A : Pos d → Pos d) (ψ : Phase d → ℝ) (R : ℝ)
    (f : ℝ → Phase d → ℝ) (T : ℝ≥0) (i N : ℕ) (p : ℝ × Config d N) : ℝ :=
  if hi : i < N then ‖avg (loss A ψ R) (f (clampT T p.1)) ⟨i,hi⟩ p.2‖ else 0

theorem G_meas (ha : Measurable A) (hψ : IsPhaseCutoff ψ)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (R : ℝ) (i N : ℕ) :
    Measurable (G A ψ R f T i N) := by
  unfold G
  by_cases hi : i < N
  · simp only [dite_eq_left hi]
    exact (avg_meas hsol (loss_meas ha hψ _) _).norm
  · simp only [dite_eq_right hi]
    exact measurable_const

theorem G_limit (ha : Measurable A) (hb : ∀ x, ‖A x‖ ≤ C) (hψ : IsPhaseCutoff ψ)
    (hf : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (i : ℕ) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ Z, ENNReal.ofReal (G A ψ (r N) f T i N (t,Z))
      ∂prodLaw (f t) N) atTop (𝓝 0) := by
  have hC := (norm_nonneg _).trans (hb 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((time_limit hψ hC hf hsol).comp hr) (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop 2,eventually_gt_atTop i] with N hN hi
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have ht' : clampT T t = ⟨t,ht⟩ := projIcc_of_mem _ ht
  simp only [Function.comp_apply,G,dite_eq_left hi,ht',ofReal_norm]
  exact pair_mean (prob hf hsol ⟨t,ht⟩) hN ⟨i,hi⟩ (loss_meas ha hψ _)
    (fun x y => (loss_weight hb hψ _ x y).trans (weight_bound hψ hC _ y))
    (weight_meas hψ C _) (loss_weight hb hψ _)

#print axioms G_limit
end KineticRiesz.Pro.Tagged.FarField
