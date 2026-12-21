module

public import KineticRiesz.LaneG.FailureTimeFlow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# th:failure, sub-chain (v), node Fv4b: the displacement bound of eq:time from energy conservation

Source l.5795-5799 and l.6420-6426: the error term of eq:time is controlled by
`∫_{T-h}^{T+h} (N⁻¹ Σ_i |v_i(t)|²)^{1/2} dt`, and energy conservation bounds the kinetic energy.
For `s > 0` the pair potentials are positive, so the kinetic energy at every time is at most the
(conserved) energy `G = Σ_i |v_i|²/2 + (λ/2N) Σ_{i≠j} g_s(x_i - x_j)`. Hence
`Σ_j |x_j(b) - x_j(a)| ≤ (b - a) √(2 N G)`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open Set Filter Topology MeasureTheory KineticRiesz.LaneG

variable {d N : ℕ}

/-- For `s > 0`, `c ≥ 0` the kinetic part is at most the group energy. -/
theorem kinetic_le_groupEnergy {s c : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (Z : Config d N) :
    ∑ i, ‖(Z i).2‖ ^ 2 / 2 ≤ groupEnergy s c Z := by
  have hP : 0 ≤ c / 2 * ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i),
      KineticRiesz.rieszPotential s ((Z i).1 - (Z j).1) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      rieszPotential_nonneg_of_pos hs _)
  rw [groupEnergy]
  linarith

/-- Energy conservation along a global flow (both time directions). -/
theorem groupEnergy_flow {s lam : ℝ} {w : ℝ → Config d N}
    (hw : ∀ t, NoCollision (w t) ∧ HasDerivAt w (odeField s lam (w t)) t) (t : ℝ) :
    groupEnergy s (lam / N) (w t) = groupEnergy s (lam / N) (w 0) := by
  have hsol : ∀ a b : ℝ, ∀ u ∈ Icc a b, NoCollision (w u) ∧
      HasDerivWithinAt w (pairField (lam / N) (rieszForce s) (w u)) (Icc a b) u :=
    fun a b u _ => ⟨(hw u).1, (hw u).2.hasDerivWithinAt⟩
  rcases le_total 0 t with h | h
  · exact groupEnergy_eq s (lam / N) (hsol 0 t) t ⟨h, le_rfl⟩
  · exact (groupEnergy_eq s (lam / N) (hsol t 0) 0 ⟨h, le_rfl⟩).symm

/-- Cauchy–Schwarz: `Σ_j |v_j| ≤ √(N Σ_j |v_j|²)`. -/
theorem sum_norm_le_sqrt (v : Fin N → Pos d) :
    ∑ j, ‖v j‖ ≤ Real.sqrt (N * ∑ j, ‖v j‖ ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖v j‖) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h2
  linarith

/-- Displacement of member `j` over `[a,b]` is at most the integral of its speed. -/
theorem norm_disp_le_integral {F : Config d N → Config d N} (hF : ∀ Z i, (F Z i).1 = (Z i).2)
    {w : ℝ → Config d N} (hw : ∀ t, HasDerivAt w (F (w t)) t) {a b : ℝ} (hab : a ≤ b)
    (j : Fin N) :
    ‖(w b j).1 - (w a j).1‖ ≤ ∫ t in a..b, ‖(w t j).2‖ := by
  have hcont : Continuous w := continuous_iff_continuousAt.2 fun t => (hw t).continuousAt
  have hvc : Continuous fun t => (w t j).2 := (continuous_apply j |>.comp hcont).snd
  have hder : ∀ t ∈ uIcc a b, HasDerivAt (fun u => (w u j).1) (w t j).2 t := by
    intro t _
    have h := ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase d) j)).hasFDerivAt.comp_hasDerivAt
      t (hw t)
    convert h using 1
    · rfl
    · exact (hF (w t) j).symm
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hvc.intervalIntegrable a b)]
  exact intervalIntegral.norm_integral_le_integral_norm hab

/-- eq:time displacement bound for `s > 0`: `Σ_j |x_j(b) - x_j(a)| ≤ (b - a) √(2 N G)`. -/
theorem sum_disp_le {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam) {w : ℝ → Config d N}
    (hw : ∀ t, NoCollision (w t) ∧ HasDerivAt w (odeField s lam (w t)) t) {a b : ℝ} (hab : a ≤ b) :
    ∑ j, ‖(w b j).1 - (w a j).1‖ ≤
      (b - a) * Real.sqrt (2 * N * groupEnergy s (lam / N) (w 0)) := by
  have hF : ∀ (Z : Config d N) i, (odeField s lam Z i).1 = (Z i).2 := fun _ _ => rfl
  have hcont : Continuous w := continuous_iff_continuousAt.2 fun t => (hw t).2.continuousAt
  have hvc : ∀ j, Continuous fun t => ‖(w t j).2‖ := fun j =>
    ((continuous_apply j |>.comp hcont).snd).norm
  have hbound : ∀ t, ∑ j, ‖(w t j).2‖ ≤ Real.sqrt (2 * N * groupEnergy s (lam / N) (w 0)) := by
    intro t
    refine (sum_norm_le_sqrt _).trans (Real.sqrt_le_sqrt ?_)
    have hk := kinetic_le_groupEnergy hs (by positivity : (0 : ℝ) ≤ lam / N) (w t)
    rw [groupEnergy_flow hw t] at hk
    rw [← Finset.sum_div] at hk
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  calc ∑ j, ‖(w b j).1 - (w a j).1‖ ≤ ∑ j, ∫ t in a..b, ‖(w t j).2‖ :=
        Finset.sum_le_sum fun j _ => norm_disp_le_integral hF (fun t => (hw t).2) hab j
    _ = ∫ t in a..b, ∑ j, ‖(w t j).2‖ :=
        (intervalIntegral.integral_finsetSum fun j _ => (hvc j).intervalIntegrable a b).symm
    _ ≤ ∫ _ in a..b, Real.sqrt (2 * N * groupEnergy s (lam / N) (w 0)) :=
        intervalIntegral.integral_mono_on hab
          ((continuous_finsetSum _ fun j _ => hvc j).intervalIntegrable a b)
          intervalIntegrable_const fun t _ => hbound t
    _ = (b - a) * Real.sqrt (2 * N * groupEnergy s (lam / N) (w 0)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]

end KineticRiesz.Impl.LaneG.Failure
