module

public import KineticRiesz.Pro.AngVisit
public import KineticRiesz.Impl.LaneE.C4Boot8

/-! First-exit argument for pathwise integrated derivatives. The upper bound used
to choose a time step can depend on the particular smooth solution. -/
set_option autoImplicit false

@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneE.C4

open Set MeasureTheory Metric Filter Topology KineticRiesz.Impl.LaneA.LemEst
open scoped ENNReal NNReal
open SingIBP N6Log

variable {d q : ℕ} {s ε M : ℝ}


theorem ang_boot {Z : Type*} {b D H : ℝ} (hb : 0 ≤ b) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (A : Z → ℝ → ℝ) (hA : ∀ z, ∀ t ∈ Icc 0 b, A z t ≤ D)
    (hi : ∀ z, ∀ t ∈ Icc 0 b, IntervalIntegrable (A z) volume 0 t)
    (hgain : ∀ t ∈ Icc 0 b, (∀ u ∈ Icc 0 t, ∀ z, ∫ r in (0:ℝ)..u, A z r ≤ H + 1) →
      ∀ z, ∫ r in (0:ℝ)..t, A z r ≤ H) :
    ∀ u ∈ Icc 0 b, ∀ z, ∫ r in (0:ℝ)..u, A z r ≤ H := by
  let ρ := (D + 1)⁻¹
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρD : ρ * D ≤ 1 := by
    unfold ρ
    rw [← div_eq_inv_mul,div_le_one (by positivity)]
    linarith
  have hstep (n : ℕ) : ∀ t ∈ Icc 0 b, t ≤ n * ρ → ∀ z, ∫ r in (0:ℝ)..t, A z r ≤ H := by
    induction n with
    | zero =>
      intro t ht hn z
      have ht0 : t = 0 := le_antisymm (by simpa using hn) ht.1
      simpa [ht0] using hH
    | succ n ih =>
      intro t ht hn
      apply hgain t ht
      intro u hu z
      have hub : u ∈ Icc 0 b := ⟨hu.1,hu.2.trans ht.2⟩
      let a := min u (n * ρ)
      have ha : a ∈ Icc 0 b :=
        ⟨le_min hu.1 (by positivity), (min_le_left _ _).trans hub.2⟩
      have hau : a ≤ u := min_le_left _ _
      have hshort : u - a ≤ ρ := by
        rw [Nat.cast_succ] at hn
        unfold a
        rcases le_total u (n*ρ) with h|h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith [hu.2]
      have hi' := (hi z a ha).symm.trans (hi z u hub)
      have hle := intervalIntegral.integral_mono_on hau hi' (intervalIntegrable_const (c := D))
        (fun r hr => hA z r ⟨ha.1.trans hr.1,hr.2.trans hub.2⟩)
      rw [intervalIntegral.integral_const,smul_eq_mul] at hle
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi z a ha) hi']
      exact add_le_add (ih a ha (min_le_right _ _) z)
        (hle.trans ((mul_le_mul_of_nonneg_right hshort hD).trans hρD))
  obtain ⟨n,hn⟩ := exists_nat_ge (b / ρ)
  exact fun u hu => hstep n u hu (hu.2.trans ((div_le_iff₀ hρ).mp hn))

theorem phase_grad_zero {F : Phase d → ℝ} (hF : ∀ z, 0 ≤ F z)
    {z : Phase d} (hz : F z = 0) : fderiv ℝ F z = 0 := by
  have hmin : IsLocalMin F z := Filter.Eventually.of_forall (fun z' => hz.trans_le (hF z'))
  exact hmin.fderiv_eq_zero


end KineticRiesz.Impl.LaneE.C4
