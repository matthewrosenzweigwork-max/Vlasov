module
public import KineticRiesz.Pro.MainCFirst
public import KineticRiesz.Pro.MainCBudget
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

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

theorem dyadic_decay_sum {c γ C : ℝ} (hc : 0 < c) (hγ : 0 < γ) (hN : 2 ≤ N)
    {S : Finset ℕ} (hS : ∀ n ∈ S, (N:ℝ)^(-c) ≤ (2:ℝ)^(-(n:ℝ))) :
    ∑ _n ∈ S, ENNReal.ofReal (C * (N:ℝ)^(-γ)) ≤
      ENNReal.ofReal (|C| * (N:ℝ)^(-(γ/2)) * (1 / (1 - (2:ℝ)^(-(γ/2/c))))) := by
  let q := γ/2/c
  have hq : 0 < q := by unfold q; positivity
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsum := dyadic_sum_pos_le hq (show (0:ℝ)<1 by norm_num) S
    (fun j _ => Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp))
  rw [Real.one_rpow] at hsum
  let D := |C| * (N:ℝ)^(-(γ/2))
  have hD : 0 ≤ D := by unfold D; positivity
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum hD))
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
  refine Finset.sum_le_sum fun i hi => ENNReal.ofReal_le_ofReal ?_
  have hq' : -c * q = -(γ/2) := by unfold q; field_simp
  have hbase : C * (N:ℝ) ^ (-γ) ≤ D * ((N:ℝ)^(-c))^q := by
    unfold D
    rw [← Real.rpow_mul hN0.le,hq',mul_assoc,← Real.rpow_add hN0,
      show -(γ/2) + -(γ/2) = -γ by ring]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  exact hbase.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (hS i hi) hq.le) hD)

theorem dyadic_decay_tendsto {c γ p C : ℝ} (hc : 0 < c) (hγ : 0 < γ) (hp : 1 ≤ p)
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {S : ℕ → Finset ℕ} {U : (N : ℕ) → ℕ → ℝ → Config d N → ℝ}
    (h : ∀ᶠ N in atTop, ∀ n ∈ S N, (N:ℝ)^(-c) ≤ (2:ℝ)^(-(n:ℝ)) ∧
      ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), eLpNorm (U N n t) (ENNReal.ofReal p)
        (prodLaw (f t) N) ≤ ENNReal.ofReal (C * (N:ℝ)^(-γ))) :
    Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ Z,
      ∑ n ∈ S N, ‖U N n t Z‖ₑ ∂prodLaw (f t) N) atTop (𝓝 0) := by
  let B := 1 / (1 - (2:ℝ)^(-(γ/2/c)))
  have hB : 0 ≤ B := div_nonneg zero_le_one (sub_nonneg.mpr
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by exact neg_nonpos.mpr (by positivity))))
  have hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(γ/2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : 0 < γ/2)).comp tendsto_natCast_atTop_atTop
  have hlim' : Tendsto (fun N : ℕ =>
      ENNReal.ofReal (|C| * (N:ℝ)^(-(γ/2)) * B * (T : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp
      (((hlim.const_mul |C|).mul_const B).mul_const (T : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h,eventually_ge_atTop 2] with N h' hN
  have heT : ENNReal.ofReal (T : ℝ) = volume (Icc (0 : ℝ) T) := by
    rw [Real.volume_Icc, sub_zero]
  rw [ENNReal.ofReal_mul (by positivity),heT,← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    (Filter.eventually_all_finset (S N)).2 fun n hn => (h' n hn).2] with t ht hb
  have hμ := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have : IsProbabilityMeasure (prodLaw (f t) N) := by unfold prodLaw; infer_instance
  have hm (n) (hn : n ∈ S N) := aestronglyMeasurable_of_eLpNorm_ne_top
    ((hb n hn).trans_lt ENNReal.ofReal_lt_top).ne
  rw [lintegral_finsetSum' _ (fun n hn => (hm n hn).aemeasurable.enorm)]
  refine le_trans ?_ (dyadic_decay_sum (C := C) hc hγ hN (fun n hn => (h' n hn).1))
  refine Finset.sum_le_sum fun n hn => ?_
  rw [← eLpNorm_one_eq_lintegral_enorm (hm n hn)]
  exact (eLpNorm_le_eLpNorm_of_exponent_le (by simpa using ENNReal.ofReal_le_ofReal hp)).trans
    (hb n hn)

#print axioms dyadic_decay_tendsto
end KineticRiesz.Pro.MainC
