module
public import KineticRiesz.Pro.MainCFixedAJ
public import KineticRiesz.Impl.LaneC.LemFieldderRepeatSum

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

open KineticRiesz.Impl.LaneB.LemStats

open KineticRiesz.Impl.LaneA.ForceC1

attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos isAddHaarMeasure_volume_phase

variable {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

open KineticRiesz.Impl.LaneC.PairFlow
variable {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    {P : ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}

variable {e a' c₀ c₁ c₂ κ p ξ γ s h₀ : ℝ} {Cp : ℝ → ℝ}

theorem dyadic_count (hC : 0 ≤ C) :
    ∫⁻ n : ℕ, ENNReal.ofReal (C * (2:ℝ)^(-(n:ℝ))) ∂Measure.count =
      ENNReal.ofReal (C * 2) := by
  rw [lintegral_count]
  simp_rw [ENNReal.ofReal_mul hC]
  rw [ENNReal.tsum_mul_left]
  have hh := dyadic_tsum_eq (show (0:ℝ)<1 by norm_num)
  norm_num [Real.rpow_neg] at hh ⊢
  rw [hh]

theorem count_limsup {D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    {I : ℕ → Finset ℕ} {F : ℕ → ℕ → ℝ≥0∞}
    (hz : ∀ N n, n ∉ I N → F N n = 0)
    (hb : ∀ N n, F N n ≤ ENNReal.ofReal (C * (2:ℝ)^(-(n:ℝ))))
    (hl : ∀ n, limsup (fun N => F N n) atTop ≤ ENNReal.ofReal (D * (2:ℝ)^(-(n:ℝ)))) :
    limsup (fun N => ∑ n ∈ I N, F N n) atTop ≤ ENNReal.ofReal (D*2) := by
  have e (N) : (∑ n ∈ I N, F N n) = ∫⁻ n, F N n ∂Measure.count := by
    rw [lintegral_count,tsum_eq_sum (hz N)]
  simp_rw [e]
  refine (limsup_lintegral_le (fun n : ℕ => ENNReal.ofReal (C * (2:ℝ)^(-(n:ℝ))))
    (fun N => measurable_of_countable (F N))
    (fun N => Eventually.of_forall (hb N)) ?_).trans ?_
  · rw [dyadic_count hC]; finiteness
  · rw [← dyadic_count hD]
    exact lintegral_mono hl

theorem time_count_limsup {D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    {I : ℕ → Finset ℕ} {F : ℕ → ℕ → ℝ → ℝ≥0∞}
    (hm : ∀ N n, Measurable (F N n))
    (hz : ∀ N n, n ∉ I N → ∀ t, F N n t = 0)
    (hb : ∀ N n, ∀ t ∈ Icc (0:ℝ) T, F N n t ≤ ENNReal.ofReal (C * (2:ℝ)^(-(n:ℝ))))
    (hl : ∀ n, ∀ t ∈ Icc (0:ℝ) T,
      limsup (fun N => F N n t) atTop ≤ ENNReal.ofReal (D * (2:ℝ)^(-(n:ℝ)))) :
    limsup (fun N => ∫⁻ t in Icc (0:ℝ) T, ∑ n ∈ I N, F N n t) atTop ≤
      ENNReal.ofReal (D*2*(T:ℝ)) := by
  have hbm (N) : (fun t => ∑ n ∈ I N, F N n t) ≤ᵐ[volume.restrict (Icc (0:ℝ) T)]
      (fun _ => ENNReal.ofReal (C*2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [← dyadic_count hC,lintegral_count]
    exact (Finset.sum_le_sum (s := I N) fun n _ => hb N n t ht).trans (ENNReal.sum_le_tsum _)
  calc
    _ ≤ ∫⁻ t in Icc (0:ℝ) T, limsup (fun N => ∑ n ∈ I N, F N n t) atTop := by
      refine limsup_lintegral_le _ (fun N => Finset.measurable_sum _ fun n _ => hm N n) hbm ?_
      rw [setLIntegral_const,Real.volume_Icc]
      finiteness
    _ ≤ ∫⁻ _t in Icc (0:ℝ) T, ENNReal.ofReal (D*2) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact count_limsup hC hD (I := I) (F := fun N n => F N n t)
        (fun N n hn => hz N n hn t) (fun N n => hb N n t ht) (fun n => hl n t ht)
    _ ≤ _ := by
      rw [setLIntegral_const,Real.volume_Icc,sub_zero,← ENNReal.ofReal_mul (by positivity)]

#print axioms time_count_limsup
end KineticRiesz.Pro.MainC
