module

public import KineticRiesz.Impl.LaneC.ShiftsGoodChernoff
public import KineticRiesz.Impl.LaneC.ShiftsGoodGrid

/-!
# S2 (eq:good) generic: uniform-in-the-target Chernoff bound via a polynomial grid (l.1946-1956)

For a kernel `φ(y, x) ∈ [0, B]` with `∫ φ(y,·) dμ ≤ m`, one-sided Lipschitz in the target `y` and
`≤ ε` when the target is at distance `≥ R` from the source, the event
`∃ y, Σ_{k∈S} φ(y, Z_k) > b` has `μ^{⊗N}`-measure at most `|S|·#grid·exp((-a + 2|S|m)/B)`:
"a polynomial grid suffices on each ball … centered at a source point. Condition on that source,
apply the bound to the others on the translated grid … A union bound covers all balls. Outside
their union …" (the far bound `ε`).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.ShiftsAux

open MeasureTheory Set KineticRiesz
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Deterministic part: if every translated conditional sum is `≤ a`, the sum is `≤ b` for every
target. -/
theorem sum_le_of_grid {N : ℕ} (S : Finset (Fin N)) (φ : Phase d → Phase d → ℝ)
    {B Λ ε R η a b : ℝ} (hφB : ∀ y x, φ y x ≤ B) (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ y y' x, φ y x ≤ φ y' x + Λ * ‖y - y'‖)
    (hfar : ∀ y x, R ≤ ‖y - x‖ → φ y x ≤ ε) (hb1 : S.card * ε ≤ b)
    (hb2 : a + B + S.card * (Λ * (d * η)) ≤ b) (G : Finset (Phase d))
    (hG : ∀ y : Phase d, ‖y‖ ≤ R → ∃ o ∈ G, ‖y - o‖ ≤ d * η) (Z : Fin N → Phase d)
    (hZ : ∀ k ∈ S, ∀ o ∈ G, ∑ k' ∈ S.erase k, φ (Z k + o) (Z k') ≤ a) (y : Phase d) :
    ∑ k ∈ S, φ y (Z k) ≤ b := by
  by_cases hnear : ∃ k ∈ S, ‖y - Z k‖ < R
  · obtain ⟨k, hk, hyk⟩ := hnear
    obtain ⟨o, ho, hyo⟩ := hG (y - Z k) hyk.le
    have hpt : ∀ x, φ y x ≤ φ (Z k + o) x + Λ * (d * η) := fun x => by
      refine (hΛ y (Z k + o) x).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hΛ0))
      rw [show y - (Z k + o) = y - Z k - o by abel]; exact hyo
    calc ∑ k' ∈ S, φ y (Z k') ≤ ∑ k' ∈ S, (φ (Z k + o) (Z k') + Λ * (d * η)) :=
          Finset.sum_le_sum fun k' _ => hpt _
      _ = φ (Z k + o) (Z k) + ∑ k' ∈ S.erase k, φ (Z k + o) (Z k') + S.card * (Λ * (d * η)) := by
          rw [Finset.sum_add_distrib, Finset.add_sum_erase S (fun k' => φ (Z k + o) (Z k')) hk,
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ B + a + S.card * (Λ * (d * η)) := by
          gcongr
          · exact hφB _ _
          · exact hZ k hk o ho
      _ ≤ b := by linarith
  · push Not at hnear
    calc ∑ k ∈ S, φ y (Z k) ≤ ∑ _k ∈ S, ε := Finset.sum_le_sum fun k hk => hfar _ _ (hnear k hk)
      _ = S.card * ε := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ b := hb1

/-- **Uniform Chernoff bound over all targets** (l.1946-1956). -/
theorem pi_exists_sum_gt_le (μ : Measure (Phase d)) [IsProbabilityMeasure μ] {N : ℕ}
    (S : Finset (Fin N)) (φ : Phase d → Phase d → ℝ)
    (hφc : Continuous fun p : Phase d × Phase d => φ p.1 p.2) {B m Λ ε R η a b : ℝ} (hB : 0 < B)
    (hφ0 : ∀ y x, 0 ≤ φ y x) (hφB : ∀ y x, φ y x ≤ B) (hm : ∀ y, ∫ x, φ y x ∂μ ≤ m)
    (hΛ0 : 0 ≤ Λ) (hΛ : ∀ y y' x, φ y x ≤ φ y' x + Λ * ‖y - y'‖) (hR : 0 ≤ R) (hη : 0 < η)
    (hfar : ∀ y x, R ≤ ‖y - x‖ → φ y x ≤ ε) (hb1 : S.card * ε ≤ b)
    (hb2 : a + B + S.card * (Λ * (d * η)) ≤ b) :
    Measure.pi (fun _ : Fin N => μ) {Z | ∃ y, b < ∑ k ∈ S, φ y (Z k)} ≤
      ENNReal.ofReal (S.card * (2 * R / η + 3) ^ (2 * d) *
        Real.exp ((-a + 2 * S.card * m) / B)) := by
  classical
  obtain ⟨G, hGc, hG⟩ := exists_grid d hη hR
  have hm0 : 0 ≤ m := (integral_nonneg fun x => hφ0 0 x).trans (hm 0)
  set E : ℝ := Real.exp ((-a + 2 * S.card * m) / B) with hE
  have hsub : {Z : Fin N → Phase d | ∃ y, b < ∑ k ∈ S, φ y (Z k)} ⊆
      ⋃ k ∈ S, ⋃ o ∈ G, {Z | a < ∑ k' ∈ S.erase k, φ (Z k + o) (Z k')} := by
    intro Z ⟨y, hy⟩
    by_contra hcon
    simp only [mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hcon
    exact absurd (sum_le_of_grid S φ hφB hΛ0 hΛ hfar hb1 hb2 G hG Z
      (fun k hk o ho => hcon k hk o ho) y) (not_le.2 hy)
  have hone : ∀ k ∈ S, ∀ o ∈ G, Measure.pi (fun _ : Fin N => μ)
      {Z | a < ∑ k' ∈ S.erase k, φ (Z k + o) (Z k')} ≤ ENNReal.ofReal E := by
    intro k hk o ho
    have hmeas : Measurable (Function.uncurry fun y x : Phase d => φ (y + o) x) :=
      (hφc.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)).measurable
    refine (chernoff_pi_cond μ k (S.erase k) (Finset.notMem_erase k S) hmeas hB
      (fun y x => hφ0 _ _) (fun y x => hφB _ _) (fun y => hm (y + o)) a).trans ?_
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    refine div_le_div_of_nonneg_right ?_ hB.le
    have : ((S.erase k).card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_erase_le
    nlinarith
  calc Measure.pi (fun _ : Fin N => μ) {Z | ∃ y, b < ∑ k ∈ S, φ y (Z k)}
      ≤ Measure.pi (fun _ : Fin N => μ)
          (⋃ k ∈ S, ⋃ o ∈ G, {Z | a < ∑ k' ∈ S.erase k, φ (Z k + o) (Z k')}) := measure_mono hsub
    _ ≤ ∑ k ∈ S, Measure.pi (fun _ : Fin N => μ)
          (⋃ o ∈ G, {Z | a < ∑ k' ∈ S.erase k, φ (Z k + o) (Z k')}) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ S, ∑ o ∈ G, Measure.pi (fun _ : Fin N => μ)
          {Z | a < ∑ k' ∈ S.erase k, φ (Z k + o) (Z k')} :=
        Finset.sum_le_sum fun k _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ S, ∑ _o ∈ G, ENNReal.ofReal E :=
        Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun o ho => hone k hk o ho
    _ = ENNReal.ofReal (S.card * (G.card * E)) := by
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    _ ≤ _ := by
        rw [← mul_assoc]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
        exact mul_le_mul_of_nonneg_left hGc (Nat.cast_nonneg _)

end KineticRiesz.Impl.LaneC.ShiftsAux
