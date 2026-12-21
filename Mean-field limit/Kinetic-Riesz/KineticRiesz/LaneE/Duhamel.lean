module

public import KineticRiesz.Shared.Basic
public import KineticRiesz.Shared.Vlasov
public import KineticRiesz.Frozen.LaneE.ClampT
public import KineticRiesz.Frozen.LaneE.ClampSub
public import KineticRiesz.Frozen.LaneE.LinSource
public import KineticRiesz.Frozen.LaneE.BackwardSolves
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# Lane E checked helpers: Duhamel uniqueness (node linBackward#unique, CONDITIONAL on B0)

`duhamel_eq_zero` is unconditional. `unique_of_B0` takes the conclusion of node linBackward#B0
as an explicit hypothesis. It is a conditional internal helper, never presented as
`linBackward_unique`. The definitions `clampT`, `clampSub`, `linSource`, `BackwardSolves` are the frozen
FREEZE-5b anchors `KineticRiesz.Fluct.*` (imported, no local copies).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KineticRiesz.LaneE

open KineticRiesz.Fluct

theorem integral_const_mul_sub_pow (t a M c : ℝ) (n : ℕ) :
    ∫ b in a..t, M * (c * (t - b) ^ n) = M * (c * ((t - a) ^ (n + 1) / (n + 1))) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun x => x ^ n), integral_pow]
  simp

/-- A bounded `D` on `[0,t]` obeying the iterated Duhamel bound with constant `C` vanishes. -/
theorem duhamel_eq_zero {X : Type*} {t : ℝ} (D : Icc (0 : ℝ) t → X → ℝ) {M C : ℝ}
    (hM : ∀ a z, |D a z| ≤ M) (_hC : 0 ≤ C)
    (hD : ∀ φ : ℝ → ℝ, Continuous φ → (∀ (b : Icc (0 : ℝ) t) y, |D b y| ≤ φ b) →
      ∀ a z, |D a z| ≤ C * ∫ b in (a : ℝ)..t, φ b) :
    D = 0 := by
  have key : ∀ n : ℕ, ∀ a z, |D a z| ≤ M * ((C * (t - a)) ^ n / n.factorial) := by
    intro n
    induction n with
    | zero => intro a z; simpa using hM a z
    | succ n ih =>
      intro a z
      have h := hD (fun b => M * (C ^ n / n.factorial * (t - b) ^ n)) (by fun_prop)
        (fun b y => by simpa only [mul_pow, mul_div_right_comm] using ih b y) a z
      rw [integral_const_mul_sub_pow] at h
      refine h.trans (le_of_eq ?_)
      rw [Nat.factorial_succ, mul_pow]
      push_cast
      field_simp
      ring
  funext a z
  have hlim : Tendsto (fun n : ℕ => M * ((C * (t - a)) ^ n / n.factorial)) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (C * (t - a))).const_mul M
  have h0 : |D a z| ≤ 0 := ge_of_tendsto' hlim fun n => key n a z
  simpa using abs_nonpos_iff.1 h0

/-- CONDITIONAL on node linBackward#B0 (hypothesis `hB0`, verbatim its conclusion): two Duhamel
solutions in the `C_b^1`-bounded class coincide (l.3265). -/
theorem unique_of_B0 {d : ℕ} {K : Pos d → Pos d} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hB0 : ∃ C : ℝ, ∀ a ∈ Icc (0 : ℝ) T, ∀ h : Phase d → ℝ, Measurable h → ∀ M : ℝ,
      (∀ z, |h z| ≤ M) → ∀ z : Phase d,
        Integrable (fun z' => fderiv ℝ (f a) z' (0, K (z'.1 - z.1)) * h z') ∧
        |linSource K (f a) h z| ≤ C * M)
    (t : Icc (0 : ℝ) T) (g : Phase d → ℝ)
    {G G' : Icc (0 : ℝ) t → Phase d → ℝ} (hG : BackwardSolves K T (fun t => f t) Zf t g G)
    (hG' : BackwardSolves K T (fun t => f t) Zf t g G') : G = G' := by
  obtain ⟨CB, hB⟩ := hB0
  obtain ⟨-, ⟨C1, hC1⟩, hm1, hI1⟩ := hG
  obtain ⟨-, ⟨C2, hC2⟩, hm2, hI2⟩ := hG'
  set D : Icc (0 : ℝ) t → Phase d → ℝ := fun a z => G a z - G' a z with hD_def
  have hDm : ∀ b, Measurable (D b) := fun b =>
    (hm1.comp measurable_prodMk_left).sub (hm2.comp measurable_prodMk_left)
  have hval : ∀ b ∈ Icc (0 : ℝ) t, ((clampSub t b : Icc (0 : ℝ) t) : ℝ) = b := fun b hb =>
    congrArg Subtype.val (projIcc_of_mem _ hb)
  have hD0 : D = 0 := by
    refine duhamel_eq_zero D (M := C1 + C2) (C := max CB 0) (fun a z => ?_) (le_max_right _ _)
      (fun φ hφ hφD a z => ?_)
    · exact (abs_sub _ _).trans (add_le_add (hC1 a z).1 (hC2 a z).1)
    · obtain ⟨hint1, hii1, heq1⟩ := hI1 a z
      obtain ⟨hint2, hii2, heq2⟩ := hI2 a z
      have hDa : D a z = ∫ b in (a : ℝ)..t,
          (linSource K (f (clampT T b)) (G (clampSub t b)) (Zf (clampT T b) (clampT T a) z) -
            linSource K (f (clampT T b)) (G' (clampSub t b)) (Zf (clampT T b) (clampT T a) z)) := by
        rw [intervalIntegral.integral_sub hii1 hii2, hD_def]
        dsimp only
        rw [heq1, heq2]
        ring
      rw [hDa, ← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le a.2.2
        (Eventually.of_forall fun b hb => ?_) ((hφ.const_mul _).intervalIntegrable _ _)
      have hb' : b ∈ Icc (a : ℝ) t := ⟨hb.1.le, hb.2⟩
      have hb0 : b ∈ Icc (0 : ℝ) t := ⟨a.2.1.trans hb.1.le, hb.2⟩
      have hsub : linSource K (f (clampT T b)) (G (clampSub t b)) (Zf (clampT T b) (clampT T a) z) -
          linSource K (f (clampT T b)) (G' (clampSub t b)) (Zf (clampT T b) (clampT T a) z) =
          linSource K (f (clampT T b)) (D (clampSub t b)) (Zf (clampT T b) (clampT T a) z) := by
        simp only [linSource, hD_def]
        rw [← neg_sub', ← integral_sub (hint1 b hb') (hint2 b hb')]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun z' => ?_)
        simp only
        ring
      have hφb : ∀ y, |D (clampSub t b) y| ≤ φ b := fun y => by
        simpa [hval b hb0] using hφD (clampSub t b) y
      have hφ0 : 0 ≤ φ b := (abs_nonneg _).trans (hφb (Zf (clampT T b) (clampT T a) z))
      rw [hsub, Real.norm_eq_abs]
      refine ((hB _ (clampT T b).2 _ (hDm _) _ hφb _).2).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hφ0
  funext a z
  have := congrFun (congrFun hD0 a) z
  simpa [hD_def, sub_eq_zero] using this

end KineticRiesz.LaneE
