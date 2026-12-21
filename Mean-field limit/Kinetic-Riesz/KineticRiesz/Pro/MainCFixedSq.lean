module
public import KineticRiesz.Pro.MainCJActual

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

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {G : ℕ → E → E → ℝ} {G' : E → E → ℝ}

theorem sq_tendsto {x : ℕ → ℝ≥0∞} (h : Tendsto (fun n => x n ^ 2) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => (not_lt_of_ge zero_le ha).elim, ?_⟩
  intro a ha
  have ha' : 0 < a^2 := by rw [sq]; exact ENNReal.mul_pos ha.ne' ha.ne'
  filter_upwards [h.eventually (gt_mem_nhds ha')] with n hn
  exact lt_of_not_ge fun he => not_lt_of_ge (pow_le_pow_left' he 2) hn

theorem bounded_sq_limit {F : ℕ → E → ℝ} {F' : E → ℝ}
    (hm : ∀ᶠ n in atTop, Measurable (F n))
    (hb : ∀ᶠ n in atTop, ∀ x, |F n x| ≤ C)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (F' x))) :
    AEStronglyMeasurable F' μ ∧
    Tendsto (fun n => eLpNorm (F n - F') 2 μ) atTop (𝓝 0) := by
  have hm' : AEStronglyMeasurable F' μ := by
    obtain ⟨k,hk⟩ := eventually_atTop.1 hm
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n => F (n+k))
      (fun n => (hk _ (by omega)).aestronglyMeasurable) ?_
    exact hl.mono fun x hx => hx.comp (tendsto_add_atTop_nat k)
  have hb' : ∀ᵐ x ∂μ, |F' x| ≤ C := hl.mono fun x hx =>
    le_of_tendsto hx.abs (hb.mono fun n hn => hn x)
  have h : Tendsto (fun n => ∫⁻ x, ‖(F n - F') x‖ₑ ^ 2 ∂μ)
      atTop (𝓝 (∫⁻ _x : E, (0:ℝ≥0∞) ∂μ)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence'
      (fun _ => ENNReal.ofReal (C+C) ^ 2) ?_ ?_ ?_ ?_
    · exact hm.mono fun n hn =>
        ((hn.aestronglyMeasurable.sub hm').aemeasurable.enorm.pow_const 2)
    · filter_upwards [hb] with n hn
      filter_upwards [hb'] with x hx
      apply pow_le_pow_left'
      rw [Real.enorm_eq_ofReal_abs,Pi.sub_apply]
      exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (add_le_add (hn x) hx))
    · rw [lintegral_const,measure_univ,mul_one]
      exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    · filter_upwards [hl] with x hx
      simpa only [Pi.sub_apply, ← enorm_pow, sub_self, zero_pow (by norm_num : 2 ≠ 0), enorm_zero]
        using ((hx.sub_const (F' x)).pow 2).enorm
  rw [lintegral_zero] at h
  refine ⟨hm',?_⟩
  exact sq_tendsto (h.congr' (hm.mono fun n hn =>
    KineticRiesz.Impl.LemMom.lintegral_sq_eq_eLpNorm _ _
      (hn.aestronglyMeasurable.sub hm')))

#print axioms bounded_sq_limit
end KineticRiesz.Pro.MainC
