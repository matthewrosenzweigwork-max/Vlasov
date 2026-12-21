module
public import KineticRiesz.Ext.FTime.Power
public import Mathlib.MeasureTheory.Integral.Prod

/-! Fourier modulus estimate in exactly the space Hq d q. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology BesselPotentialSpace FourierTransform
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

variable {d k : ℕ} {T q M : ℝ} {Y D : ℝ → PhaseE d → ℂ}

theorem modeCost_nonneg (q : ℝ) (k : ℕ) (Y D : PhaseE d → ℂ) (ξ : PhaseE d) :
    0 ≤ modeCost q k Y D ξ := by
  unfold modeCost scalarCost
  positivity

theorem modeCost_measurable {α : Type} [MeasurableSpace α]
    (q : ℝ) (k : ℕ) {Y D : α → PhaseE d → ℂ}
    (hy : Measurable (Function.uncurry Y)) (hm : Measurable (Function.uncurry D)) :
    Measurable (fun p : α × PhaseE d => modeCost q k (Y p.1) (D p.1) p.2) := by
  unfold modeCost scalarCost decay
  change Measurable fun p : α × PhaseE d =>
    ((1+‖p.2‖^2)^(-(q-3/(k:ℝ))/2))^2 *
      (1 + ‖Function.uncurry Y p‖^(4*k) +
        (‖Function.uncurry D p‖ / (1+‖p.2‖^2))^((7:ℝ)/5))
  fun_prop

theorem shifted_decay (q : ℝ) (k : ℕ) (ξ : PhaseE d) :
    decay (q-3/(k:ℝ)) ξ ^ 2 =
      decay q ξ ^ 2 * (1+‖ξ‖^2)^(3/(k:ℝ)) := by
  have hv : 0 < 1 + ‖ξ‖^2 := by positivity
  unfold decay
  rw [← Real.rpow_mul_natCast hv.le,← Real.rpow_mul_natCast hv.le,← Real.rpow_add hv]
  congr 1
  push_cast
  ring

theorem mode_cost_bound (hk : 3 ≤ k) (hT : 0 < T)
    (hc : ∀ ξ, ContinuousOn (fun t => Y t ξ) (Icc 0 T))
    (hd : ∀ ξ, ∀ r ∈ Ioo 0 T, HasDerivAt (fun t => Y t ξ) (D r ξ) r)
    (hy : Measurable (Function.uncurry Y)) (hm : Measurable (Function.uncurry D))
    (t s : Icc 0 T) (ξ : PhaseE d)
    (hi : IntegrableOn (fun r => modeCost q k (Y r) (D r) ξ) (Icc 0 T)) :
    ‖Y t ξ * (decay q ξ:ℂ) - Y s ξ * (decay q ξ:ℂ)‖^2 ≤
    (4 * (1/T+(k:ℝ)+1) * |(t:ℝ)-s|^((2/7)/(k:ℝ))) *
        ∫ r in Icc 0 T, modeCost q k (Y r) (D r) ξ := by
  have hv : 0 < decay (q-3/(k:ℝ)) ξ ^ 2 := by unfold decay; positivity
  have hv' : 0 < decay q ξ := by unfold decay; positivity
  have hC : IntegrableOn
      (fun r => scalarCost k (1+‖ξ‖^2) (Y r ξ) (D r ξ)) (Icc 0 T) := by
    unfold modeCost at hi
    refine (hi.const_mul ((decay (q-3/(k:ℝ)) ξ ^ 2)⁻¹)).congr ?_
    filter_upwards with r
    rw [← mul_assoc,inv_mul_cancel₀ hv.ne',one_mul]
  have ht := scalar_modulus hk (le_add_of_nonneg_right (sq_nonneg ‖ξ‖)) hT s.2 t.2
    (hc ξ) (hd ξ) (hy.comp (measurable_id.prodMk measurable_const))
    (hm.comp (measurable_id.prodMk measurable_const)) hC
  rw [← sub_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hv'.le,mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_right ht (sq_nonneg _)) (le_of_eq ?_)
  unfold modeCost
  rw [integral_const_mul,shifted_decay]
  ring

theorem fourier_modulus (hk : 3 ≤ k) (hT : 0 < T) (hM : 0 ≤ M)
    (hc : ∀ ξ, ContinuousOn (fun t => Y t ξ) (Icc 0 T))
    (hd : ∀ ξ, ∀ r ∈ Ioo 0 T, HasDerivAt (fun t => Y t ξ) (D r ξ) r)
    (hy : Measurable (Function.uncurry Y)) (hm : Measurable (Function.uncurry D))
    (ζ : Icc 0 T → Hq d q)
    (hf : ∀ t, 𝓕 (ζ t).toLp =ᵐ[volume] fun ξ => Y t ξ * (decay q ξ : ℂ))
    (h : (∫⁻ t in Icc 0 T, ∫⁻ ξ, ENNReal.ofReal (modeCost q k (Y t) (D t) ξ)) ≤
      ENNReal.ofReal M) (t s : Icc 0 T) :
    dist (ζ t) (ζ s) ^ 2 ≤ 4 * (1/T+(k:ℝ)+1) * M * |(t:ℝ)-s|^((2/7)/(k:ℝ)) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  let C := fun p : ℝ × PhaseE d => modeCost q k (Y p.1) (D p.1) p.2
  have hmC : Measurable C := modeCost_measurable q k hy hm
  have hpC : 0 ≤ᵐ[μ.prod volume] C := Eventually.of_forall fun _ => modeCost_nonneg _ _ _ _ _
  have hlin : (∫⁻ p, ENNReal.ofReal (C p) ∂μ.prod volume) ≤ ENNReal.ofReal M := by
    rw [lintegral_prod _ hmC.ennreal_ofReal.aemeasurable]
    exact h
  have hint : Integrable C (μ.prod volume) :=
    ⟨hmC.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hpC).mpr
      (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  have htot : (∫ ξ, ∫ r, C (r, ξ) ∂μ) ≤ M := by
    rw [← integral_prod_symm _ hint,
      integral_eq_lintegral_of_nonneg_ae hpC hint.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hM hlin
  rw [dist_eq_norm,← norm_fourier_toLp_eq,toLp_sub,← fourierₗ_apply (R := ℂ), map_sub,
    fourierₗ_apply, fourierₗ_apply,l2_sq]
  let L := 4 * (1/T+(k:ℝ)+1) * |(t:ℝ)-s|^((2/7)/(k:ℝ))
  have hL : 0 ≤ L := by unfold L; positivity
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (hint.integral_prod_right.const_mul L) ?_) ?_
  · filter_upwards [hint.prod_left_ae,Lp.coeFn_sub (𝓕 (ζ t).toLp) (𝓕 (ζ s).toLp),
      hf t,hf s] with ξ hi he ht' hs'
    rw [he, Pi.sub_apply,ht',hs']
    exact mode_cost_bound hk hT hc hd hy hm t s ξ hi
  rw [integral_const_mul]
  refine le_trans (mul_le_mul_of_nonneg_left htot hL) (le_of_eq ?_)
  unfold L
  ring

#print axioms fourier_modulus
end KineticRiesz.Pro.Fluct
