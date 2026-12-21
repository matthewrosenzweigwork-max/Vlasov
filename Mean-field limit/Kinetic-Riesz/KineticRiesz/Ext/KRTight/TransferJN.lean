module
public import KineticRiesz.Ext.KRTight.ProbAdd
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct

variable {d k m : ℕ} {T : ℝ≥0}

private theorem velocity_error (tν : Fin m → ℝ)
    (v w : C(Icc (0:ℝ) T,Pos d)) (H : Icc (0:ℝ) T → ℝ≥0∞) (R : ℝ≥0∞)
    (h : ∀ t, ‖v t - w t‖ₑ ≤ H t + R) :
    ENNReal.ofReal (dist (velRecord tν w) (velRecord tν v)) ≤
      ((∫⁻ u in Icc (0:ℝ) T, H (clampT T u)) +
        volume (Icc (0:ℝ) T) * R) + ∑ ν, (H (clampT T (tν ν)) + R) := by
  rw [dist_comm, dist_eq_norm_sub,ofReal_norm]
  refine (vel_enorm_bounds (velRecord tν v - velRecord tν w)).1.trans (add_le_add ?_ (Finset.sum_le_sum fun ν _ => h (clampT T (tν ν))))
  change ‖velL1 v - velL1 w‖ₑ ≤ _
  rw [Lp.enorm_def,eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable _)]
  have he : (∫⁻ u in Icc (0:ℝ) T, H (clampT T u) + R) =
      (∫⁻ u in Icc (0:ℝ) T, H (clampT T u)) + volume (Icc (0:ℝ) T) * R := by
    rw [lintegral_add_right _ measurable_const, setLIntegral_const, mul_comm R]
  refine le_trans ?_ he.le
  refine lintegral_mono_ae ?_
  filter_upwards [Lp.coeFn_sub (velL1 v) (velL1 w),velL1_ae v,velL1_ae w] with u hu hv hw
  rw [hu,Pi.sub_apply,hv,hw]
  exact h _

theorem transfer_JN {K : Pos d → Pos d} {Kl : ℕ → Pos d → Pos d}
    {f : ℝ → Phase d → ℝ} {f₀ : Phase d → ℝ} {a : ℕ → ℕ}
    (i : Fin k) (tν : Fin m → ℝ)
    (H : (n : ℕ) → Config d (k+n) → Icc (0:ℝ) T → ℝ≥0∞)
    (R : (n : ℕ) → Config d (k+n) → ℝ≥0∞)
    (h : ∀ᶠ n in atTop, ∀ Z t, ‖JPath K K f T Z (Fin.castAdd n i) t -
        JPath K (Kl (a n)) f T Z (Fin.castAdd n i) t‖ₑ ≤ H n Z t + R n Z)
    (hr : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto
      (fun n => prodLaw f₀ (k+n) {Z | ε ≤ R n Z}) atTop (𝓝 0))
    (ho : ∀ ν, ∀ ε : ℝ≥0∞, 0 < ε → Tendsto
      (fun n => prodLaw f₀ (k+n) {Z | ε ≤ H n Z (clampT T (tν ν))}) atTop (𝓝 0))
    (ht : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n => prodLaw f₀ (k+n)
      {Z | ε ≤ ∫⁻ u in Icc (0:ℝ) T, H n Z (clampT T u)}) atTop (𝓝 0)) :
    ∀ ε > (0:ℝ), Tendsto (fun n => prodLaw f₀ (k+n)
      {Z | ε ≤ dist (JN K (Kl (a n)) f T tν Z (Fin.castAdd n i))
        (JN K K f T tν Z (Fin.castAdd n i))}) atTop (𝓝 0) := by
  intro ε hε
  have hC : volume (Icc (0:ℝ) T) ≠ ∞ := measure_Icc_lt_top.ne
  have hall := prob_add (prob_add ht (prob_const_mul hC hr))
    (prob_sum (fun ν n Z => H n Z (clampT T (tν ν)) + R n Z) (fun ν => prob_add (ho ν) hr)
      Finset.univ) _ (ENNReal.ofReal_pos.mpr hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hall
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h] with n hn
  refine measure_mono fun Z hZ => ?_
  exact (ENNReal.ofReal_le_ofReal hZ).trans
    (velocity_error tν (JPath K K f T Z (Fin.castAdd n i))
      (JPath K (Kl (a n)) f T Z (Fin.castAdd n i)) _ _ (hn Z))

#print axioms transfer_JN
end KineticRiesz.Pro.Tagged
