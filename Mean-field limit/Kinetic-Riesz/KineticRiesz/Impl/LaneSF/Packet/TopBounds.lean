module

public import KineticRiesz.Impl.LaneN.Packet.Section0c
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # lem:packet S-F4 (top_order_equation), part 1: generic `C^2` bounds (lane SF)

Source: l.7455-7490 ("`L_u` has this bound with two initial derivatives", "the `A_{j,u}` are bounded with two initial
derivatives").  Generic analysis used for (c2) and (c4) of S-F4 (statement: Workers/H/probes/SF4_TopOrder_v1.lean).

* `norm_iteratedFDeriv_iteratedFDeriv'`: `‖D^i (D^j f) x‖ = ‖D^(i+j) f x‖`.
* `exists_bound_comp`: a fixed `C^∞` map `Ψ` on a finite-dimensional space composed with a map whose derivatives of order
  `≤ 2` are bounded by `R ≥ 1` is `CkBOn 2 C`, with `C` depending only on `Ψ, R` (compactness of the closed ball).
* `exists_bound_comp_lin`: the same when `Ψ = Φ` is linear in its first argument, whose derivatives are bounded by `μ`:
  the bound is `C μ` (rescaling; this is what makes the bound of `L` linear in `M`).
* `norm_iteratedFDeriv_comp_iteratedFDeriv_le`, `norm_iteratedFDeriv_prodMk_le`: derivative bounds of `D^j f ∘ Y` and of pairs.

Proof-internal helpers; no frozen statement. -/

set_option autoImplicit false

public section

open Set
open scoped ContDiff Nat

namespace KineticRiesz.Impl.LaneSF.Packet

open KineticRiesz.Impl.LaneN.Packet

theorem natCast_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

/-- `‖D^i (D^j f) x‖ = ‖D^(i+j) f x‖`. -/
theorem norm_iteratedFDeriv_iteratedFDeriv' {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) (i : ℕ) :
    ∀ j : ℕ, ‖iteratedFDeriv ℝ i (iteratedFDeriv ℝ j f) x‖ = ‖iteratedFDeriv ℝ (i + j) f x‖ := by
  induction i with
  | zero =>
    intro j
    rw [norm_iteratedFDeriv_zero, Nat.zero_add]
  | succ i ih =>
    intro j
    rw [← norm_iteratedFDeriv_fderiv]
    have e : fderiv ℝ (iteratedFDeriv ℝ j f) =
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F) ∘
          iteratedFDeriv ℝ (j + 1) f := by
      funext y
      rw [iteratedFDeriv_succ_eq_comp_left]
      simp
    rw [e, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, ih (j + 1),
      show i + 1 + j = i + (j + 1) by omega]

/-- Bounds on `D^n (Ψ ∘ b)`, `n ≤ 2`, from compactness, for a fixed smooth `Ψ` on a finite-dimensional space. -/
theorem exists_bound_comp {W Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Ψ : W → Z} (hΨ : ContDiff ℝ ∞ Ψ) (R : ℝ) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (b : X → W),
      ContDiff ℝ ∞ b → (∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i b x‖ ≤ R) → CkBOn 2 C (Ψ ∘ b) := by
  have hK : IsCompact (Metric.closedBall (0 : W) R) := isCompact_closedBall 0 R
  have hb : ∀ j : ℕ, ∃ C : ℝ, ∀ y ∈ Metric.closedBall (0 : W) R, ‖iteratedFDeriv ℝ j Ψ y‖ ≤ C :=
    fun j => hK.exists_bound_of_continuousOn
      ((hΨ.continuous_iteratedFDeriv (natCast_le_infty j)).continuousOn)
  obtain ⟨C0, h0⟩ := hb 0
  obtain ⟨C1, h1⟩ := hb 1
  obtain ⟨C2, h2⟩ := hb 2
  set B : ℝ := |C0| + |C1| + |C2| with hB
  have hB0 : 0 ≤ B := by positivity
  have hBj : ∀ j ≤ 2, ∀ y ∈ Metric.closedBall (0 : W) R, ‖iteratedFDeriv ℝ j Ψ y‖ ≤ B := by
    intro j hj y hy
    interval_cases j
    · exact (h0 y hy).trans (by rw [hB]; linarith [le_abs_self C0, abs_nonneg C1, abs_nonneg C2])
    · exact (h1 y hy).trans (by rw [hB]; linarith [le_abs_self C1, abs_nonneg C0, abs_nonneg C2])
    · exact (h2 y hy).trans (by rw [hB]; linarith [le_abs_self C2, abs_nonneg C1, abs_nonneg C0])
  refine ⟨2 * B * R ^ 2, by positivity, ?_⟩
  intro X _ _ b hbs hbb
  refine ⟨(hΨ.comp hbs).of_le (natCast_le_infty 2), fun n hn x => ?_⟩
  have hbx : b x ∈ Metric.closedBall (0 : W) R := by
    rw [mem_closedBall_zero_iff]
    simpa [norm_iteratedFDeriv_zero] using hbb 0 (by omega) x
  have key := norm_iteratedFDeriv_comp_le hΨ hbs (natCast_le_infty n) x (C := B) (D := R)
    (fun i hi => hBj i (hi.trans hn) _ hbx)
    (fun i hi1 hi2 => (hbb i (hi2.trans hn) x).trans (le_self_pow₀ hR (by omega)))
  refine key.trans ?_
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hf : (n ! : ℝ) ≤ 2 := by interval_cases n <;> norm_num
  have hp : R ^ n ≤ R ^ 2 := pow_le_pow_right₀ hR hn
  calc (n ! : ℝ) * B * R ^ n ≤ 2 * B * R ^ 2 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hf hB0) hp (by positivity) (by positivity)

/-- Derivatives of a pair. -/
theorem norm_iteratedFDeriv_prodMk_le {X F G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : X → F} {g : X → G} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : ℕ) (x : X) {A : ℝ}
    (hfA : ‖iteratedFDeriv ℝ i f x‖ ≤ A) (hgA : ‖iteratedFDeriv ℝ i g x‖ ≤ A) :
    ‖iteratedFDeriv ℝ i (fun y => (f y, g y)) x‖ ≤ A := by
  rw [iteratedFDeriv_prodMk hf.contDiffAt hg.contDiffAt (natCast_le_infty i),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le hfA hgA

/-- Derivatives of `x ↦ D^j f (Y x)`, orders `≤ 2`. -/
theorem norm_iteratedFDeriv_comp_iteratedFDeriv_le {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {Y : X → E} (hf : ContDiff ℝ ∞ f) (hY : ContDiff ℝ ∞ Y) (j : ℕ) {B R : ℝ} (hR : 1 ≤ R)
    (hfB : ∀ r ≤ j + 2, ∀ y, ‖iteratedFDeriv ℝ r f y‖ ≤ B)
    (hYR : ∀ r, 1 ≤ r → r ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ r Y x‖ ≤ R) :
    ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i (fun x => iteratedFDeriv ℝ j f (Y x)) x‖ ≤ 2 * B * R ^ 2 := by
  intro i hi x
  have hg : ContDiff ℝ ∞ (iteratedFDeriv ℝ j f) := hf.iteratedFDeriv_right (by exact_mod_cast le_top)
  have key := norm_iteratedFDeriv_comp_le hg hY (natCast_le_infty i) x (C := B) (D := R)
    (fun r hr => by
      rw [norm_iteratedFDeriv_iteratedFDeriv']
      exact hfB _ (by omega) _)
    (fun r hr1 hr2 => (hYR r hr1 (hr2.trans hi) x).trans (le_self_pow₀ hR (by omega)))
  have hB : 0 ≤ B := (norm_nonneg _).trans (hfB 0 (by omega) (Y x))
  have hf' : (i ! : ℝ) ≤ 2 := by interval_cases i <;> norm_num
  have hp : R ^ i ≤ R ^ 2 := pow_le_pow_right₀ hR hi
  refine key.trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right hf' hB) hp (by positivity) (by positivity)

/-- Rescaled form: `Φ` linear in its first argument gives a bound linear in the size `μ` of the first input. -/
theorem exists_bound_comp_lin {V W Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Φ : V × W → Z} (hΦ : ContDiff ℝ ∞ Φ)
    (hlin : ∀ (t : ℝ) (a : V) (b : W), Φ (t • a, b) = t • Φ (a, b)) (R : ℝ) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (a : X → V) (b : X → W) (μ : ℝ),
      0 ≤ μ → ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
      (∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i a x‖ ≤ μ) → (∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i b x‖ ≤ R) →
      CkBOn 2 (C * μ) (fun x => Φ (a x, b x)) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_comp hΦ R hR
  refine ⟨C, hC0, ?_⟩
  intro X _ _ a b μ hμ ha hb haμ hbR
  rcases eq_or_lt_of_le hμ with h0 | hpos
  · subst h0
    have ha0 : ∀ x, a x = 0 := fun x => by
      have := haμ 0 (by omega) x
      rw [norm_iteratedFDeriv_zero] at this
      exact norm_le_zero_iff.1 this
    have e : (fun x => Φ (a x, b x)) = (0 : X → Z) := by
      funext x
      rw [ha0 x, ← zero_smul ℝ (0 : V), hlin, zero_smul, Pi.zero_apply]
    rw [e, mul_zero]
    refine ⟨contDiff_const, fun j _ x => ?_⟩
    simp
  · set b' : X → V × W := fun x => (μ⁻¹ • a x, b x) with hb'
    have hb's : ContDiff ℝ ∞ b' := (ha.const_smul μ⁻¹).prodMk hb
    have hb'R : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i b' x‖ ≤ R := by
      intro i hi x
      refine norm_iteratedFDeriv_prodMk_le (ha.const_smul μ⁻¹) hb i x ?_ (hbR i hi x)
      have e : iteratedFDeriv ℝ i (fun y => μ⁻¹ • a y) x = μ⁻¹ • iteratedFDeriv ℝ i a x :=
        iteratedFDeriv_const_smul_apply (ha.contDiffAt.of_le (natCast_le_infty i))
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos)]
      calc μ⁻¹ * ‖iteratedFDeriv ℝ i a x‖ ≤ μ⁻¹ * μ :=
            mul_le_mul_of_nonneg_left (haμ i hi x) (inv_nonneg.2 hμ)
        _ = 1 := inv_mul_cancel₀ hpos.ne'
        _ ≤ R := hR
    have hc := hC b' hb's hb'R
    have e : (fun x => Φ (a x, b x)) = fun x => μ • (Φ ∘ b') x := by
      funext x
      simp only [Function.comp_apply, hb']
      rw [← hlin, smul_inv_smul₀ hpos.ne']
    rw [e]
    refine ⟨hc.1.const_smul μ, fun j hj x => ?_⟩
    show ‖iteratedFDeriv ℝ j (μ • (Φ ∘ b')) x‖ ≤ C * μ
    rw [iteratedFDeriv_const_smul_apply (hc.1.contDiffAt.of_le (by exact_mod_cast hj)), norm_smul,
      Real.norm_eq_abs, abs_of_pos hpos, mul_comm C μ]
    exact mul_le_mul_of_nonneg_left (hc.2 j hj x) hμ

end KineticRiesz.Impl.LaneSF.Packet

end
