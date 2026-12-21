module
public import KineticRiesz.Pro.MainCFixedAJ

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

variable {ν : Measure (Phase d)} [IsProbabilityMeasure ν]

theorem limit_bound {W : ℕ → Phase d → Phase d → ℝ} {W' : Phase d → Phase d → ℝ}
    {D : ℝ≥0∞} (h : ∀ᶠ n in atTop, eLpNorm (Function.uncurry (W n)) 2 (ν.prod ν) ≤ D)
    (ht : Tendsto (fun n => eLpNorm (Function.uncurry (W n) - Function.uncurry W') 2
      (ν.prod ν)) atTop (𝓝 0)) :
    eLpNorm (Function.uncurry W') 2 (ν.prod ν) ≤ D := by
  have hd := ht.const_add D
  rw [add_zero] at hd
  refine ge_of_tendsto hd ?_
  filter_upwards [h] with n hn
  have he := eLpNorm_sub_le (f := Function.uncurry (W n))
    (g := Function.uncurry (W n) - Function.uncurry W') (μ := ν.prod ν) (p := 2) (by norm_num)
  rw [sub_sub_cancel] at he
  exact he.trans (add_le_add hn le_rfl)

theorem eventual_excess :
    ∃ A : ℝ, 0 < A ∧ ∀ (ν : Measure (Phase d)) [IsProbabilityMeasure ν]
      (W : ℕ → Phase d → Phase d → ℝ) (W' : Phase d → Phase d → ℝ)
      {L q ℓ : ℝ}, 0 < L → 1 ≤ q → A*L*q ≤ ℓ →
      (∀ᶠ n in atTop, IsCentered ν ν (W n) ∧
        eLpNorm (Function.uncurry (W n)) 2 (ν.prod ν) ≤ ENNReal.ofReal L) →
      AEStronglyMeasurable (Function.uncurry W') (ν.prod ν) →
      Tendsto (fun n => eLpNorm (Function.uncurry (W n) - Function.uncurry W') 2
        (ν.prod ν)) atTop (𝓝 0) →
      limsup (fun N => ∫⁻ z, ENNReal.ofReal (|ustat (W N) z| - ℓ)
        ∂Measure.pi fun _ : Fin N => ν) atTop ≤ ENNReal.ofReal (A * L * Real.exp (-q)) := by
  obtain ⟨A,hA,ht⟩ := (lem_stats (d := d)).2.2.1
  refine ⟨A,hA,?_⟩
  intro ν hν W W' L q ℓ hL hq hq' hw hm hl
  obtain ⟨k,hk⟩ := eventually_atTop.1 hw
  let W₀ := fun n => W (max k n)
  have hW₀ : Tendsto (fun n => eLpNorm (Function.uncurry (W₀ n) - Function.uncurry W') 2
      (ν.prod ν)) atTop (𝓝 0) := by
    refine hl.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    simp only [W₀,max_eq_right hn]
  refine le_trans (limsup_le_limsup ?_) (ht ν W₀ W' L q (fun n => (hk _ (le_max_left _ _)).1)
    hm hW₀ hL.le (limit_bound (hw.mono fun n hn => hn.2) hl) hq)
  filter_upwards [eventually_ge_atTop k] with n hn
  simp only [W₀,max_eq_right hn]
  exact lintegral_mono fun z => ENNReal.ofReal_le_ofReal (sub_le_sub_left hq' _)

#print axioms eventual_excess
end KineticRiesz.Pro.MainC
