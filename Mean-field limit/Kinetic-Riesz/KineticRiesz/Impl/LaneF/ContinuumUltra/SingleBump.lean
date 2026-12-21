module
public import KineticRiesz.Pro.CutFirst
public import KineticRiesz.Impl.LaneF.ContinuumUltra.SmoothBump

/-! One bump approximant for each tolerance and time horizon. -/
set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneE.C4
open MeasureTheory Set Metric Filter Topology KineticRiesz.LaneF
open scoped ENNReal NNReal
variable {d q : ℕ}
theorem single_bump_with_lifespan {s : ℝ} (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2*q ≤ d) (hp : 2 ≤ d - q)
    {f₀ : Phase d → ℝ} (hf : IsRotationAdmissible s q hq f₀)
    (horb : orbitExcess d q s < 1 / 4) (hgt : (d : ℝ) - 2 < s)
    {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∃ (u : Phase d → ℝ) (a : ℝ), BumpForm q hq u ∧ 0 < a ∧ a < 1 ∧
      1 - ε < a ∧ (∀ᵐ z, a * u z ≤ f₀ z) ∧
      (ENNReal.ofReal T < rieszTMax s f₀ →
        ENNReal.ofReal T < smoothLifespanFwd s 1 u ∧
        ∃ Ψ, IsRieszCharSol s u T Ψ ∧ ∀ Φ, IsRieszCharSol s f₀ T Φ →
          ∀ t ∈ Icc (0:ℝ) T, ∀ z, ‖Φ t z - Ψ t z‖ ≤ ε) := by
  obtain ⟨a,hlo,ha⟩ := exists_between (max_lt zero_lt_one (by linarith : 1 - ε < 1))
  obtain ⟨F,m,b,f,Φ,hpF,hcd,hc,hi,hm,ham,hle,hb,hf',hΦ,hcmp⟩ :=
    smooth_row hd hs0 hs hq hf hT (half_pos hε) ha
  have hr : a / m < 1 := (div_lt_one hm).2 ham
  obtain ⟨u,hu,hdom,hLife,Ψ,hΨ,hcl⟩ :=
    smooth_bump_with_lifespan hd hs0 hs hq hp horb hgt hpF hcd hc hi hb (half_pos hε) hr hf' hΦ
  refine ⟨u,a,hu,(max_lt_iff.mp hlo).1,ha,
    (max_lt_iff.mp hlo).2,?_,?_⟩
  · filter_upwards [hle] with z hz
    have hd' := (mul_le_mul_of_nonneg_left (hdom z) hm.le).trans hz
    rwa [← mul_assoc,mul_div_cancel₀ _ hm.ne'] at hd'
  · intro hl
    obtain ⟨he,hconv⟩ := hcmp hl
    subst b
    refine ⟨hLife,Ψ,hΨ,fun Θ hΘ t ht z => (norm_sub_le_norm_sub_add_norm_sub _ (Φ t z) _).trans ?_⟩
    exact (add_le_add (hconv Θ hΘ t ht z) (hcl t ht z)).trans_eq (add_halves ε)

#print axioms single_bump_with_lifespan
end KineticRiesz.Impl.LaneE.C4
