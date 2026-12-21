module

public import KineticRiesz.Impl.LaneC.LemFieldderProvExps
public import KineticRiesz.Impl.LaneC.PropGradientTAsmParams
public import KineticRiesz.Impl.LaneC.PropGradientDischarge

/-!
# Second-range choice of parameters and decay for the gradient bound

The hypothesis on xs is uniform over the rows, chosen before the table
parameters. The second range includes equality at N^(-c₁). The time window
in the intersecting-pair theorem is supplied before the spatial thresholds.
See the supplied manuscript, lines 2478–2503 and 8554–8557.
-/

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneC.PropGradientAux

open Set Filter Topology KineticRiesz KineticRiesz.Exponents KineticRiesz.LaneC.Sec2
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.ShiftsAux

variable {d : ℕ} {s e₂ xs ε e a c₀ c₁ c₂ : ℝ}

/-- A uniform power saving, allowing γ to decrease at the merger of ranges. -/
theorem qasm_rate (hd35 : 3 ≤ d ∧ d ≤ 5) (hxs : d = 5 → 0 < xs ∧ xs < 1 / 1000)
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂) :
    ∃ γ₀ > (0 : ℝ), ∃ N₀ : ℕ, ∀ γ ∈ Ioc (0 : ℝ) γ₀, ∀ h₀ ∈ Ioc (0 : ℝ) 1,
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ r : ℝ, (N : ℝ) ^ (-c₁) ≤ r →
      ∀ q m₀ : ℝ, IsParamsRow d xs c₀ c₁ (-Real.log r / Real.log N) q m₀ →
        let h : ℝ := h₀ * r ^ a
        let H : ℝ := (N : ℝ) ^ (-q)
        let M : ℝ := (N : ℝ) ^ (-m₀)
        let Λ : ℝ := 1 / (N * r ^ (((d : ℝ) - 1) / 2) * Real.sqrt h) + 1 / Real.sqrt N +
          Real.sqrt (h * H / (N * r))
        let Zp : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)
        let Bp : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (3 / 2 : ℝ) * M ^ (-(1 - xStar e))
        let Dp : ℝ := Acal d e N r * h ^ 2 * Zp / r
        Dp * (Λ + Bp + r * H ^ e) ≤ (N : ℝ) ^ (-γ) := by
  obtain ⟨m,hm,hpow⟩ := grad_table d hd35 hrow hxs
  obtain ⟨N₀,hN₀⟩ := eventually_five_mul_le hm
  refine ⟨m/2,by positivity,N₀,?_⟩
  intro γ hγ h₀ hh₀ N hN hN2 r hr q m₀ hp
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN2
  have hr0 : 0 < r := (Real.rpow_pos_of_pos (zero_lt_one.trans hN1) _).trans_le hr
  have he := rpow_neg_logRatio hN1 hr0
  have hc : -Real.log r / Real.log N ≤ c₁ := by
    rw [← he] at hr
    exact neg_le_neg_iff.mp ((Real.rpow_le_rpow_left_iff hN1).mp hr)
  have h := grad_bound_le d e a q m₀ _ h₀ m N hN1 hh₀.1 hh₀.2 (hpow _ q m₀ hp hc)
  rw [he] at h
  exact h.trans ((hN₀ N hN).trans (Real.rpow_le_rpow_of_exponent_le hN1.le (neg_le_neg hγ.2)))

/-- Simultaneous discharge of the table constraints, the shift regime and
the window restriction in the G5-Q estimate. K₀ is exactly 1. -/
theorem qasm_regime (hd35 : 3 ≤ d ∧ d ≤ 5) (hrange : EqRange d s)
    (hx : 5 ≤ d → 0 < xs ∧ xs < 1 / 4 ∧ s ≤ ((d : ℝ) - 1) / 2 - xs)
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    0 < e ∧ e < 1/2 ∧ 1 + s ≤ alpha d e ∧
    ∃ κS > 0, ∃ δ₁ > 0, δ₁ ≤ 1 ∧ ∀ δ ∈ Ioo (0 : ℝ) δ₁,
    ∀ h₀ ∈ Ioc (0 : ℝ) (min 1 τ₀), ∀ r₀ > 0, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ r : ℝ, (N : ℝ) ^ (-c₁) ≤ r → r < (N : ℝ) ^ (-c₀) →
      ∀ q m₀ : ℝ, IsParamsRow d xs c₀ c₁ (-Real.log r / Real.log N) q m₀ →
        let h : ℝ := h₀ * r ^ a
        let H : ℝ := (N : ℝ)^(-q)
        let M : ℝ := (N : ℝ)^(-m₀)
        ShiftRegime d e κS 1 r₀ δ N H M ∧ (N : ℝ)^(-1+δ) * H^(-alpha d e) ≤ 1 ∧
        H ≤ τ₀ ∧ 0 < h ∧ h ≤ τ₀ ∧ ∀ t : ℝ, 0 ≤ t →
          max (t-τ₀) 0 ≤ max (t-h) 0 ∧ max (t-h) 0 ≤ t ∧ t - max (t-h) 0 ≤ h := by
  obtain ⟨-, -, he, -, hα, -, hρ, hρα, ha, hc₀, -, -, -, κS, δ₁, mlo, _, hκ, hδ, hδ1, hm, -, hmid, -⟩ :=
    row_facts hd35 hrange hx hrow
  refine ⟨table_e_pos hd35 (fun h => (hx h).2.1) hrow,he,hα,κS,hκ,δ₁,hδ,hδ1,?_⟩
  intro δ hd h₀ hh₀ r₀ hr₀
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (((eventually_rpow_neg_le hm hr₀).and
    (eventually_rpow_neg_le hκ hτ₀)).and (eventually_ge_atTop 2))
  refine ⟨N₀,?_⟩
  intro N hN r hr1 hr0 q m₀ hp
  obtain ⟨⟨hMr,hHτ⟩,hN2⟩ := hN₀ N hN
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN1 : (1 : ℝ) < N := by linarith
  obtain ⟨-,hc⟩ := logdiv_third hN1 hr1 hr0
  obtain ⟨hml,hm1,hqm,hκq,hp'⟩ := hmid _ q m₀ hp hc
  obtain ⟨i₁,i₂,i₃,i₄⟩ := hp' δ hd.1 hd.2
  obtain ⟨hreg,hpow,hH⟩ := regime_range2 (by omega) hN2' hρ hρα hd.1 (hd.2.trans_le hδ1)
    hml hm1 hqm hκq i₁ i₂ i₃ i₄ hMr hHτ
  have hr : 0 < r := (Real.rpow_pos_of_pos (zero_lt_one.trans hN1) _).trans_le hr1
  have hr' : r ≤ 1 := hr0.le.trans
    (Real.rpow_le_one_of_one_le_of_nonpos hN1.le (neg_nonpos.mpr hc₀.le))
  have hh := mul_pos hh₀.1 (Real.rpow_pos_of_pos hr a)
  have hh' : h₀ * r ^ a ≤ τ₀ :=
    (mul_le_of_le_one_right hh₀.1.le (Real.rpow_le_one hr.le hr' ha.le)).trans
      (hh₀.2.trans (min_le_right _ _))
  refine ⟨hreg,hpow,hH,hh,hh',fun t ht =>
    ⟨max_le_max ?_ le_rfl, max_le (sub_le_self t hh.le) ht, ?_⟩⟩
  · exact sub_le_sub_left hh' _
  · linarith [le_max_left (t-h₀*r^a) 0]

#print axioms qasm_rate
#print axioms qasm_regime

end KineticRiesz.Impl.LaneC.PropGradientAux
end
