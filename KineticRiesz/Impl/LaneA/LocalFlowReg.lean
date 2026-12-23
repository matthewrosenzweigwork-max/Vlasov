module

public import KineticRiesz.Impl.LaneA.LocalFlowKin
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A, L1 (lem:local): the regularized Lagrangian flow (`regFlow`, interface v2)

For a smooth kernel `W` with bounded derivatives, integrable `f₀` and `κ ∈ ℝ`:
- Picard iterates start from the free flow, and `iter (n+1) = pic (iter n)`;
- `pic_diff`: if `‖Φ - Ψ‖ ≤ M (L|u|)^n/n!` on `[-T, T]`, then `‖pic Φ - pic Ψ‖ ≤ M (L|t|)^(n+1)/(n+1)!`;
- the limit is a telescoping `tsum`; it is jointly continuous (M-test) and solves the equation;
- any two continuous solutions differ by a bounded amount on `[-T, T]`, hence agree;
- the kinetic field is `IsSmoothBddField` (`kinField_isSmoothBddField`).
-/

set_option autoImplicit false

public section

namespace KineticRiesz.LaneA.LocalFlow

open Set MeasureTheory Filter Topology
open scoped ContDiff NNReal Nat

section Reg

variable {d : ℕ}

/-- The mean-field force of the flow `Φ` at time `u`. -/
@[expose] noncomputable def frc (W : Pos d → Pos d) (f₀ : Phase d → ℝ) (κ : ℝ)
    (Φ : ℝ → Phase d → Phase d) (u : ℝ) (x : Pos d) : Pos d :=
  κ • ∫ z', f₀ z' • W (x - (Φ u z').1)

/-- The kinetic field of the flow `Φ`. -/
@[expose] noncomputable def fld (W : Pos d → Pos d) (f₀ : Phase d → ℝ) (κ : ℝ)
    (Φ : ℝ → Phase d → Phase d) (u : ℝ) (p : Phase d) : Phase d :=
  (p.2, frc W f₀ κ Φ u p.1)

/-- One Picard step. -/
@[expose] noncomputable def pic (W : Pos d → Pos d) (f₀ : Phase d → ℝ) (κ : ℝ)
    (Φ : ℝ → Phase d → Phase d) (t : ℝ) (z : Phase d) : Phase d :=
  z + ∫ u in (0 : ℝ)..t, fld W f₀ κ Φ u (Φ u z)

/-- The free flow. -/
@[expose] def freeF (t : ℝ) (z : Phase d) : Phase d := (z.1 + t • z.2, z.2)

/-- Picard iterates. -/
@[expose] noncomputable def iter (W : Pos d → Pos d) (f₀ : Phase d → ℝ) (κ : ℝ) :
    ℕ → ℝ → Phase d → Phase d
  | 0 => freeF
  | n + 1 => pic W f₀ κ (iter W f₀ κ n)

variable {W : Pos d → Pos d} {f₀ : Phase d → ℝ} {κ : ℝ} {C0 C1 : ℝ}

theorem abs_le_of_mem_uIcc {u t : ℝ} (hu : u ∈ uIcc 0 t) : |u| ≤ |t| := by
  rcases mem_uIcc.1 hu with h | h
  · rw [abs_of_nonneg h.1, abs_of_nonneg (h.1.trans h.2)]; exact h.2
  · rw [abs_of_nonpos h.2, abs_of_nonpos (h.1.trans h.2)]; linarith [h.1]

theorem abs_integral_abs_pow (n : ℕ) (t : ℝ) :
    |∫ u in (0 : ℝ)..t, |u| ^ n| = |t| ^ (n + 1) / (n + 1) := by
  rcases le_total 0 t with ht | ht
  · have e : ∫ u in (0 : ℝ)..t, |u| ^ n = ∫ u in (0 : ℝ)..t, u ^ n :=
      intervalIntegral.integral_congr fun u hu => by
        rw [uIcc_of_le ht] at hu; rw [abs_of_nonneg hu.1]
    rw [e, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, abs_of_nonneg ht,
      abs_of_nonneg (by positivity)]
  · have e : ∫ u in (0 : ℝ)..t, |u| ^ n = ∫ u in (0 : ℝ)..t, (fun x : ℝ => x ^ n) (-u) :=
      intervalIntegral.integral_congr fun u hu => by
        rw [uIcc_of_ge ht] at hu; simp only; rw [abs_of_nonpos hu.2]
    rw [e, intervalIntegral.integral_comp_neg (f := fun x : ℝ => x ^ n), neg_zero, intervalIntegral.integral_symm, integral_pow,
      zero_pow (Nat.succ_ne_zero n), sub_zero, abs_neg, abs_of_nonpos ht,
      abs_of_nonneg (by have : 0 ≤ -t := by linarith
                        positivity)]

section Est

variable (hWc : Continuous W) (hC0 : ∀ x, ‖W x‖ ≤ C0) (hC1n : 0 ≤ C1)
  (hC1 : ∀ a b, ‖W a - W b‖ ≤ C1 * ‖a - b‖) (hf₀ : Integrable f₀)
include hWc hC0 hf₀

omit hWc in
theorem frc_bound (Φ : ℝ → Phase d → Phase d) (u : ℝ) (x : Pos d) :
    ‖frc W f₀ κ Φ u x‖ ≤ |κ| * ((∫ z, |f₀ z|) * C0) := by
  rw [frc, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (conv_bound0 (y := fun z' => (Φ u z').1) hf₀ hC0 x) (abs_nonneg _)

omit hC0 in
theorem conv_integrable' {y : Phase d → Pos d} (hy : Continuous y) (hC0 : ∀ x, ‖W x‖ ≤ C0)
    (x : Pos d) : Integrable (fun z' => f₀ z' • W (x - y z')) := by
  refine Integrable.mono' (hf₀.abs.mul_const C0)
    (hf₀.aestronglyMeasurable.smul (hWc.comp (continuous_const.sub hy)).aestronglyMeasurable)
    (ae_of_all _ fun z => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hC0 _) (abs_nonneg _)

include hC1n hC1 in
theorem frc_sub_le {Φ Ψ : ℝ → Phase d → Phase d} (hΦ : Continuous (fun p : ℝ × Phase d => Φ p.1 p.2))
    (hΨ : Continuous (fun p : ℝ × Phase d => Ψ p.1 p.2)) (u : ℝ) {δ : ℝ}
    (hδ : ∀ z', ‖Φ u z' - Ψ u z'‖ ≤ δ) (x x' : Pos d) :
    ‖frc W f₀ κ Φ u x - frc W f₀ κ Ψ u x'‖ ≤ |κ| * ((∫ z, |f₀ z|) * (C1 * (‖x - x'‖ + δ))) := by
  have hyΦ : Continuous (fun z' => (Φ u z').1) :=
    continuous_fst.comp (hΦ.comp (continuous_const.prodMk continuous_id))
  have hyΨ : Continuous (fun z' => (Ψ u z').1) :=
    continuous_fst.comp (hΨ.comp (continuous_const.prodMk continuous_id))
  rw [frc, frc, ← smul_sub, norm_smul, Real.norm_eq_abs,
    ← integral_sub (conv_integrable' hWc hf₀ hyΦ hC0 x) (conv_integrable' hWc hf₀ hyΨ hC0 x')]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hf₀.abs.mul_const _) (ae_of_all _ fun z => ?_)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((hC1 _ _).trans ?_) (abs_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ hC1n
  have h1 : ‖(Φ u z).1 - (Ψ u z).1‖ ≤ δ := (norm_fst_le (Φ u z - Ψ u z)).trans (hδ z)
  calc ‖x - (Φ u z).1 - (x' - (Ψ u z).1)‖ = ‖(x - x') - ((Φ u z).1 - (Ψ u z).1)‖ := by
        congr 1; abel
    _ ≤ ‖x - x'‖ + ‖(Φ u z).1 - (Ψ u z).1‖ := norm_sub_le _ _
    _ ≤ ‖x - x'‖ + δ := by linarith

/-- The Lipschitz constant of the Picard map. -/
@[expose] noncomputable def lipC (f₀ : Phase d → ℝ) (κ C1 : ℝ) : ℝ :=
  1 + 2 * |κ| * ((∫ z, |f₀ z|) * C1)

include hC1n hC1 in
theorem fld_sub_le {Φ Ψ : ℝ → Phase d → Phase d} (hΦ : Continuous (fun p : ℝ × Phase d => Φ p.1 p.2))
    (hΨ : Continuous (fun p : ℝ × Phase d => Ψ p.1 p.2)) (u : ℝ) {δ : ℝ}
    (hδ : ∀ z', ‖Φ u z' - Ψ u z'‖ ≤ δ) (p q : Phase d) (hpq : ‖p - q‖ ≤ δ) :
    ‖fld W f₀ κ Φ u p - fld W f₀ κ Ψ u q‖ ≤ lipC f₀ κ C1 * δ := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hpq
  have hm : 0 ≤ ∫ z, |f₀ z| := integral_nonneg fun _ => abs_nonneg _
  have hK : 0 ≤ |κ| * ((∫ z, |f₀ z|) * C1) := by positivity
  have h1 := frc_sub_le (κ := κ) hWc hC0 hC1n hC1 hf₀ hΦ hΨ u hδ p.1 q.1
  have h1' : ‖p.1 - q.1‖ ≤ δ := (norm_fst_le (p - q)).trans hpq
  have h2' : ‖p.2 - q.2‖ ≤ δ := (norm_snd_le (p - q)).trans hpq
  rw [fld, fld, Prod.mk_sub_mk]
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · show ‖p.2 - q.2‖ ≤ _
    rw [lipC]; nlinarith
  · show ‖frc W f₀ κ Φ u p.1 - frc W f₀ κ Ψ u q.1‖ ≤ _
    refine h1.trans ?_
    rw [lipC]
    have : |κ| * ((∫ z, |f₀ z|) * (C1 * (‖p.1 - q.1‖ + δ))) =
        (|κ| * ((∫ z, |f₀ z|) * C1)) * (‖p.1 - q.1‖ + δ) := by ring
    rw [this]
    nlinarith

theorem frc_continuous {Φ : ℝ → Phase d → Phase d}
    (hΦ : Continuous (fun p : ℝ × Phase d => Φ p.1 p.2)) :
    Continuous (fun p : ℝ × Pos d => frc W f₀ κ Φ p.1 p.2) := by
  have h := conv_continuous (y := fun u z' => (Φ u z').1) hf₀ (continuous_fst.comp hΦ) hWc hC0
  show Continuous (fun p : ℝ × Pos d => κ • convF f₀ (fun z' => (Φ p.1 z').1) W p.2)
  exact h.const_smul κ

theorem fld_continuous {Φ : ℝ → Phase d → Phase d}
    (hΦ : Continuous (fun p : ℝ × Phase d => Φ p.1 p.2)) :
    Continuous (fun q : ℝ × Phase d => fld W f₀ κ Φ q.1 q.2) :=
  (continuous_snd.comp continuous_snd).prodMk
    ((frc_continuous hWc hC0 hf₀ hΦ).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))

theorem integrand_continuous {Φ Ψ : ℝ → Phase d → Phase d}
    (hΦ : Continuous (fun p : ℝ × Phase d => Φ p.1 p.2))
    (hΨ : Continuous (fun p : ℝ × Phase d => Ψ p.1 p.2)) (z : Phase d) :
    Continuous (fun u => fld W f₀ κ Φ u (Ψ u z)) :=
  (fld_continuous hWc hC0 hf₀ hΦ).comp (continuous_id.prodMk (hΨ.comp (continuous_id.prodMk continuous_const)))

theorem pic_continuous {Φ : ℝ → Phase d → Phase d}
    (hΦ : Continuous (fun p : ℝ × Phase d => Φ p.1 p.2)) :
    Continuous (fun p : ℝ × Phase d => pic W f₀ κ Φ p.1 p.2) := by
  have hf : Continuous (fun q : (ℝ × Phase d) × ℝ => fld W f₀ κ Φ q.2 (Φ q.2 q.1.2)) :=
    (fld_continuous hWc hC0 hf₀ hΦ).comp
      (continuous_snd.prodMk (hΦ.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
  exact continuous_snd.add (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (x : ℝ × Phase d) u => fld W f₀ κ Φ u (Φ u x.2)) (a₀ := 0) hf continuous_fst)

omit hWc hC0 hf₀ in
theorem freeF_continuous : Continuous (fun p : ℝ × Phase d => freeF p.1 p.2) :=
  ((continuous_fst.comp continuous_snd).add
    (continuous_fst.smul (continuous_snd.comp continuous_snd))).prodMk
    (continuous_snd.comp continuous_snd)

theorem iter_continuous (n : ℕ) : Continuous (fun p : ℝ × Phase d => iter W f₀ κ n p.1 p.2) := by
  induction n with
  | zero => exact freeF_continuous
  | succ n ih => exact pic_continuous hWc hC0 hf₀ ih

include hC1n hC1 in
theorem pic_diff {Φ Ψ : ℝ → Phase d → Phase d} (hΦ : Continuous (fun p : ℝ × Phase d => Φ p.1 p.2))
    (hΨ : Continuous (fun p : ℝ × Phase d => Ψ p.1 p.2)) (T M : ℝ) (hM : 0 ≤ M) (n : ℕ)
    (h : ∀ u ∈ Icc (-T) T, ∀ z, ‖Φ u z - Ψ u z‖ ≤ M * ((lipC f₀ κ C1 * |u|) ^ n / n !)) :
    ∀ t ∈ Icc (-T) T, ∀ z, ‖pic W f₀ κ Φ t z - pic W f₀ κ Ψ t z‖ ≤
      M * ((lipC f₀ κ C1 * |t|) ^ (n + 1) / (n + 1) !) := by
  intro t ht z
  set L := lipC f₀ κ C1 with hL
  have hm : 0 ≤ ∫ z, |f₀ z| := integral_nonneg fun _ => abs_nonneg _
  have hL0 : 0 ≤ L := by rw [hL, lipC]; positivity
  have hi1 := (integrand_continuous (κ := κ) hWc hC0 hf₀ hΦ hΦ z).intervalIntegrable (μ := volume) 0 t
  have hi2 := (integrand_continuous (κ := κ) hWc hC0 hf₀ hΨ hΨ z).intervalIntegrable (μ := volume) 0 t
  have e : pic W f₀ κ Φ t z - pic W f₀ κ Ψ t z =
      ∫ u in (0 : ℝ)..t, (fld W f₀ κ Φ u (Φ u z) - fld W f₀ κ Ψ u (Ψ u z)) := by
    rw [pic, pic, add_sub_add_left_eq_sub, intervalIntegral.integral_sub hi1 hi2]
  have hT : ∀ u ∈ uIcc 0 t, u ∈ Icc (-T) T := fun u hu => by
    have h1 := abs_le_of_mem_uIcc hu
    have h2 : |t| ≤ T := abs_le.2 ⟨ht.1, ht.2⟩
    exact abs_le.1 (h1.trans h2)
  rw [e]
  refine (intervalIntegral.norm_integral_le_abs_of_norm_le (g := fun u => L * (M * ((L * |u|) ^ n / n !)))
    ((ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun u hu => ?_)) ?_).trans ?_
  · exact fld_sub_le hWc hC0 hC1n hC1 hf₀ hΦ hΨ u (h u (hT u (uIoc_subset_uIcc hu)))
      _ _ (h u (hT u (uIoc_subset_uIcc hu)) z)
  · exact (continuous_const.mul (continuous_const.mul
      (((continuous_const.mul continuous_abs).pow n).div_const _))).intervalIntegrable _ _
  · have e2 : (fun u : ℝ => L * (M * ((L * |u|) ^ n / n !))) =
        fun u => (L ^ (n + 1) * M / n !) * |u| ^ n := by
      funext u; rw [mul_pow, pow_succ]; ring
    rw [e2, intervalIntegral.integral_const_mul, abs_mul, abs_integral_abs_pow,
      abs_of_nonneg (by positivity), Nat.factorial_succ, mul_pow]
    push_cast
    apply le_of_eq
    field_simp
    try ring


omit hWc hC0 hf₀ in
theorem freeF_eq (t : ℝ) (z : Phase d) :
    freeF t z = z + ∫ _u in (0 : ℝ)..t, ((z.2, 0) : Phase d) := by
  rw [intervalIntegral.integral_const, sub_zero]
  refine Prod.ext ?_ ?_ <;> simp [freeF]

theorem iter_one_sub (t : ℝ) (z : Phase d) :
    ‖iter W f₀ κ 1 t z - iter W f₀ κ 0 t z‖ ≤ |κ| * ((∫ z, |f₀ z|) * C0) * |t| := by
  have hi1 := (integrand_continuous (κ := κ) hWc hC0 hf₀ freeF_continuous freeF_continuous z).intervalIntegrable
    (μ := volume) 0 t
  show ‖pic W f₀ κ freeF t z - freeF t z‖ ≤ _
  rw [freeF_eq t z, pic, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub hi1 intervalIntegrable_const]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (C := |κ| * ((∫ z, |f₀ z|) * C0))
    (f := fun u => fld W f₀ κ freeF u (freeF u z) - ((z.2, 0) : Phase d)) (fun u _ => by
      rw [fld, Prod.mk_sub_mk]
      refine norm_prod_le_iff.2 ⟨?_, ?_⟩
      · have : (freeF u z).2 - z.2 = 0 := by simp [freeF]
        rw [this, norm_zero]
        have hm : 0 ≤ ∫ z, |f₀ z| := integral_nonneg fun _ => abs_nonneg _
        have hC : 0 ≤ C0 := (norm_nonneg _).trans (hC0 0)
        positivity
      · rw [sub_zero]; exact frc_bound hC0 hf₀ freeF u _)
  rwa [sub_zero] at this

include hC1n hC1 in
theorem iter_diff (hL : 0 < lipC f₀ κ C1) (n : ℕ) : ∀ t z,
    ‖iter W f₀ κ (n + 1) t z - iter W f₀ κ n t z‖ ≤
      (|κ| * ((∫ z, |f₀ z|) * C0) / lipC f₀ κ C1) *
        ((lipC f₀ κ C1 * |t|) ^ (n + 1) / (n + 1) !) := by
  have hm : 0 ≤ ∫ z, |f₀ z| := integral_nonneg fun _ => abs_nonneg _
  have hC : 0 ≤ C0 := (norm_nonneg _).trans (hC0 0)
  have hA : 0 ≤ |κ| * ((∫ z, |f₀ z|) * C0) / lipC f₀ κ C1 := by positivity
  induction n with
  | zero =>
    intro t z
    refine (iter_one_sub hWc hC0 hf₀ t z).trans (le_of_eq ?_)
    field_simp
    simp
    ring
  | succ n ih =>
    intro t z
    show ‖pic W f₀ κ (iter W f₀ κ (n + 1)) t z - pic W f₀ κ (iter W f₀ κ n) t z‖ ≤ _
    exact pic_diff hWc hC0 hC1n hC1 hf₀ (iter_continuous hWc hC0 hf₀ (n + 1))
      (iter_continuous hWc hC0 hf₀ n) |t| _ hA (n + 1) (fun u _ z => ih u z) t
      ⟨neg_abs_le t, le_abs_self t⟩ z

/-- The limit of the Picard iterates. -/
@[expose] noncomputable def limF (W : Pos d → Pos d) (f₀ : Phase d → ℝ) (κ : ℝ) (t : ℝ)
    (z : Phase d) : Phase d :=
  freeF t z + ∑' n, (iter W f₀ κ (n + 1) t z - iter W f₀ κ n t z)


/-- The summable majorant on `|t| ≤ T`. -/
@[expose] noncomputable def bnd (A L T : ℝ) (n : ℕ) : ℝ := (A / L) * ((L * T) ^ (n + 1) / (n + 1) !)

omit hWc hC0 hf₀ in
theorem bnd_summable (A L T : ℝ) : Summable (bnd A L T) := by
  have hs := (summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial (L * T))
  exact hs.mul_left (A / L)

omit hWc hC0 hf₀ in
theorem bnd_nonneg {A L T : ℝ} (hA : 0 ≤ A) (hL : 0 < L) (hT : 0 ≤ T) (n : ℕ) : 0 ≤ bnd A L T n := by
  unfold bnd; positivity

include hC1n hC1 in
theorem iter_diff_le (hL : 0 < lipC f₀ κ C1) (n : ℕ) {T t : ℝ} (ht : |t| ≤ T) (z : Phase d) :
    ‖iter W f₀ κ (n + 1) t z - iter W f₀ κ n t z‖ ≤
      bnd (|κ| * ((∫ z, |f₀ z|) * C0)) (lipC f₀ κ C1) T n := by
  have hm : 0 ≤ ∫ z, |f₀ z| := integral_nonneg fun _ => abs_nonneg _
  have hC : 0 ≤ C0 := (norm_nonneg _).trans (hC0 0)
  refine (iter_diff hWc hC0 hC1n hC1 hf₀ hL n t z).trans ?_
  unfold bnd
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ht hL.le) _

include hC1n hC1 in
theorem limF_tail (hL : 0 < lipC f₀ κ C1) (N : ℕ) {T t : ℝ} (ht : |t| ≤ T) (z : Phase d) :
    ‖limF W f₀ κ t z - iter W f₀ κ N t z‖ ≤
      ∑' n, bnd (|κ| * ((∫ z, |f₀ z|) * C0)) (lipC f₀ κ C1) T (n + N) := by
  set A := |κ| * ((∫ z, |f₀ z|) * C0)
  have hsz : Summable (fun n => iter W f₀ κ (n + 1) t z - iter W f₀ κ n t z) :=
    (bnd_summable A _ T).of_norm_bounded fun n => iter_diff_le hWc hC0 hC1n hC1 hf₀ hL n ht z
  have tele : iter W f₀ κ N t z = freeF t z +
      ∑ n ∈ Finset.range N, (iter W f₀ κ (n + 1) t z - iter W f₀ κ n t z) := by
    rw [Finset.sum_range_sub (fun n => iter W f₀ κ n t z)]
    simp [iter]
  have e : limF W f₀ κ t z - iter W f₀ κ N t z =
      ∑' n, (iter W f₀ κ (n + N + 1) t z - iter W f₀ κ (n + N) t z) := by
    rw [limF, tele, ← hsz.sum_add_tsum_nat_add N]
    abel
  rw [e]
  exact tsum_of_norm_bounded ((summable_nat_add_iff N).2 (bnd_summable A _ T)).hasSum
    fun n => iter_diff_le hWc hC0 hC1n hC1 hf₀ hL (n + N) ht z

include hC1n hC1 in
theorem limF_continuous (hL : 0 < lipC f₀ κ C1) :
    Continuous (fun p : ℝ × Phase d => limF W f₀ κ p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  set S : Set (ℝ × Phase d) := {q | |q.1| < |p.1| + 1}
  have hS : IsOpen S := isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  have hpS : p ∈ S := show |p.1| < |p.1| + 1 by linarith
  have hon : ContinuousOn (fun q : ℝ × Phase d =>
      ∑' n, (iter W f₀ κ (n + 1) q.1 q.2 - iter W f₀ κ n q.1 q.2)) S :=
    continuousOn_tsum (fun n => ((iter_continuous hWc hC0 hf₀ (n + 1)).sub
      (iter_continuous hWc hC0 hf₀ n)).continuousOn) (bnd_summable _ _ (|p.1| + 1))
      fun n q hq => iter_diff_le hWc hC0 hC1n hC1 hf₀ hL n (le_of_lt hq) q.2
  exact (freeF_continuous.continuousAt).add (hon.continuousAt (hS.mem_nhds hpS))

include hC1n hC1 in
theorem limF_eq (hL : 0 < lipC f₀ κ C1) (t : ℝ) (z : Phase d) :
    limF W f₀ κ t z = pic W f₀ κ (limF W f₀ κ) t z := by
  set A := |κ| * ((∫ z, |f₀ z|) * C0)
  set L := lipC f₀ κ C1
  set T := |t|
  have hm : 0 ≤ ∫ z, |f₀ z| := integral_nonneg fun _ => abs_nonneg _
  have hC : 0 ≤ C0 := (norm_nonneg _).trans (hC0 0)
  have hA : 0 ≤ A := by positivity
  set ε : ℕ → ℝ := fun N => ∑' n, bnd A L T (n + N)
  have hε0 : ∀ N, 0 ≤ ε N := fun N =>
    tsum_nonneg fun n => bnd_nonneg hA hL (abs_nonneg t) (n + N)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_sum_nat_add (bnd A L T)
  have hcont := limF_continuous hWc hC0 hC1n hC1 hf₀ hL
  have h1 : Tendsto (fun N => iter W f₀ κ N t z) atTop (𝓝 (limF W f₀ κ t z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hε
    rw [norm_sub_rev]
    exact limF_tail hWc hC0 hC1n hC1 hf₀ hL N le_rfl z
  have h1' : Tendsto (fun N => pic W f₀ κ (iter W f₀ κ N) t z) atTop (𝓝 (limF W f₀ κ t z)) :=
    h1.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun N => pic W f₀ κ (iter W f₀ κ N) t z) atTop
      (𝓝 (pic W f₀ κ (limF W f₀ κ) t z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun N => ε N * ((L * |t|) ^ (0 + 1) / (0 + 1) !)) atTop (𝓝 0) := by
      have := hε.mul_const ((L * |t|) ^ (0 + 1) / (0 + 1) !)
      rwa [zero_mul] at this
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hlim
    refine pic_diff hWc hC0 hC1n hC1 hf₀ (iter_continuous hWc hC0 hf₀ N) hcont T (ε N) (hε0 N) 0
      (fun u hu z' => ?_) t ⟨neg_abs_le t, le_abs_self t⟩ z
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    rw [norm_sub_rev]
    exact limF_tail hWc hC0 hC1n hC1 hf₀ hL N (abs_le.2 ⟨hu.1, hu.2⟩) z'
  exact tendsto_nhds_unique h1' h2

/-- Any continuous solution stays within `A|t| + A|t|²` of the free flow. -/
theorem sol_free_bound {Ψ : ℝ → Phase d → Phase d}
    (hΨc : Continuous (fun p : ℝ × Phase d => Ψ p.1 p.2))
    (hΨ : ∀ t z, Ψ t z = pic W f₀ κ Ψ t z) (t : ℝ) (z : Phase d) :
    ‖Ψ t z - freeF t z‖ ≤
      |κ| * ((∫ z, |f₀ z|) * C0) * |t| + |κ| * ((∫ z, |f₀ z|) * C0) * |t| * |t| := by
  set A := |κ| * ((∫ z, |f₀ z|) * C0)
  have hm : 0 ≤ ∫ z, |f₀ z| := integral_nonneg fun _ => abs_nonneg _
  have hC : 0 ≤ C0 := (norm_nonneg _).trans (hC0 0)
  have hA : 0 ≤ A := by positivity
  have hi : ∀ s, IntervalIntegrable (fun u => fld W f₀ κ Ψ u (Ψ u z)) volume 0 s := fun s =>
    (integrand_continuous hWc hC0 hf₀ hΨc hΨc z).intervalIntegrable 0 s
  have hv : ∀ s, (Ψ s z).2 = z.2 + ∫ u in (0 : ℝ)..s, frc W f₀ κ Ψ u (Ψ u z).1 := fun s => by
    have h := congrArg (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)) (hΨ s z)
    rw [pic, map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hi s)] at h
    simpa [fld] using h
  have hp : (Ψ t z).1 = z.1 + ∫ u in (0 : ℝ)..t, (Ψ u z).2 := by
    have h := congrArg (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) (hΨ t z)
    rw [pic, map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hi t)] at h
    simpa [fld] using h
  have hvb : ∀ s, ‖(Ψ s z).2 - z.2‖ ≤ A * |s| := fun s => by
    rw [hv s, add_sub_cancel_left]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := A)
      (f := fun u => frc W f₀ κ Ψ u (Ψ u z).1) (fun u _ => frc_bound hC0 hf₀ Ψ u _)
    rwa [sub_zero] at this
  have hvc : Continuous (fun u => (Ψ u z).2) :=
    continuous_snd.comp (hΨc.comp (continuous_id.prodMk continuous_const))
  have hpos : (Ψ t z).1 - (z.1 + t • z.2) = ∫ u in (0 : ℝ)..t, ((Ψ u z).2 - z.2) := by
    rw [intervalIntegral.integral_sub (hvc.intervalIntegrable 0 t) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, hp]
    abel
  have hpb : ‖(Ψ t z).1 - (z.1 + t • z.2)‖ ≤ A * |t| * |t| := by
    rw [hpos]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := A * |t|)
      (f := fun u => (Ψ u z).2 - z.2) (fun u hu =>
        (hvb u).trans (mul_le_mul_of_nonneg_left (abs_le_of_mem_uIcc (uIoc_subset_uIcc hu)) hA))
    rwa [sub_zero] at this
  have e : Ψ t z - freeF t z = ((Ψ t z).1 - (z.1 + t • z.2), (Ψ t z).2 - z.2) := rfl
  rw [e]
  refine norm_prod_le_iff.2 ⟨hpb.trans ?_, (hvb t).trans ?_⟩
  · have : 0 ≤ A * |t| := by positivity
    linarith
  · have : 0 ≤ A * |t| * |t| := by positivity
    linarith

include hC1n hC1 in
theorem sol_unique {Φ Ψ : ℝ → Phase d → Phase d}
    (hΦc : Continuous (fun p : ℝ × Phase d => Φ p.1 p.2))
    (hΨc : Continuous (fun p : ℝ × Phase d => Ψ p.1 p.2))
    (hΦ : ∀ t z, Φ t z = pic W f₀ κ Φ t z) (hΨ : ∀ t z, Ψ t z = pic W f₀ κ Ψ t z) : Φ = Ψ := by
  set A := |κ| * ((∫ z, |f₀ z|) * C0)
  set L := lipC f₀ κ C1
  have hm : 0 ≤ ∫ z, |f₀ z| := integral_nonneg fun _ => abs_nonneg _
  have hC : 0 ≤ C0 := (norm_nonneg _).trans (hC0 0)
  have hA : 0 ≤ A := by positivity
  funext u z
  set T := |u|
  set K := 2 * (A * T + A * T * T)
  have hK : 0 ≤ K := by positivity
  have key : ∀ n : ℕ, ∀ s ∈ Icc (-T) T, ∀ z', ‖Φ s z' - Ψ s z'‖ ≤ K * ((L * |s|) ^ n / n !) := by
    intro n
    induction n with
    | zero =>
      intro s hs z'
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      have hsT : |s| ≤ T := abs_le.2 ⟨hs.1, hs.2⟩
      have h1 := sol_free_bound hWc hC0 hf₀ hΦc hΦ s z'
      have h2 := sol_free_bound hWc hC0 hf₀ hΨc hΨ s z'
      have h3 := norm_sub_le_norm_sub_add_norm_sub (Φ s z') (freeF s z') (Ψ s z')
      rw [norm_sub_rev (freeF s z')] at h3
      have h4 : A * |s| + A * |s| * |s| ≤ A * T + A * T * T := by
        have := mul_le_mul hsT hsT (abs_nonneg s) (abs_nonneg u)
        nlinarith
      linarith
    | succ n ih =>
      intro s hs z'
      rw [hΦ s z', hΨ s z']
      exact pic_diff hWc hC0 hC1n hC1 hf₀ hΦc hΨc T K hK n ih s hs z'
  have hlim : Tendsto (fun n : ℕ => K * ((L * |u|) ^ n / n !)) atTop (𝓝 (K * 0)) :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop (L * |u|)).const_mul K
  rw [mul_zero] at hlim
  have h0 : ‖Φ u z - Ψ u z‖ ≤ 0 :=
    ge_of_tendsto' hlim fun n => key n u ⟨neg_abs_le u, le_abs_self u⟩ z
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

end Est

end Reg

/-- L1b (interface v2, `regFlow`). -/
theorem regFlow {d : ℕ} {W : Pos d → Pos d} (hW : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W)
    (hWb : ∀ j : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ j W x‖ ≤ C)
    {f₀ : Phase d → ℝ} (hf₀ : Integrable f₀) (κ : ℝ) :
    ∃ Φ : ℝ → Phase d → Phase d,
      Continuous (fun p : ℝ × Phase d => Φ p.1 p.2) ∧
      (∀ t z, Φ t z = z + ∫ u in (0 : ℝ)..t,
        ((Φ u z).2, κ • ∫ z', f₀ z' • W ((Φ u z).1 - (Φ u z').1))) ∧
      (∀ Φ' : ℝ → Phase d → Phase d, Continuous (fun p : ℝ × Phase d => Φ' p.1 p.2) →
        (∀ t z, Φ' t z = z + ∫ u in (0 : ℝ)..t,
          ((Φ' u z).2, κ • ∫ z', f₀ z' • W ((Φ' u z).1 - (Φ' u z').1))) → Φ' = Φ) ∧
      IsSmoothBddField (fun t (p : Phase d) => (p.2, κ • ∫ z', f₀ z' • W (p.1 - (Φ t z').1))) := by
  obtain ⟨C0, hC0'⟩ := hWb 0
  have hC0 : ∀ x, ‖W x‖ ≤ C0 := fun x => by simpa [norm_iteratedFDeriv_zero] using hC0' x
  obtain ⟨C1, hC1'⟩ := hWb 1
  have hC1n : 0 ≤ C1 := (norm_nonneg _).trans (hC1' 0)
  have hC1 : ∀ a b, ‖W a - W b‖ ≤ C1 * ‖a - b‖ := lipschitz_of_iteratedFDeriv_one hW hC1'
  have hWc : Continuous W := hW.continuous
  have hm : 0 ≤ ∫ z, |f₀ z| := integral_nonneg fun _ => abs_nonneg _
  have hL : 0 < lipC f₀ κ C1 := by unfold lipC; positivity
  have hcont := limF_continuous (κ := κ) hWc hC0 hC1n hC1 hf₀ hL
  refine ⟨limF W f₀ κ, hcont, fun t z => limF_eq hWc hC0 hC1n hC1 hf₀ hL t z,
    fun Φ' hΦ' heq => sol_unique hWc hC0 hC1n hC1 hf₀ hΦ' hcont (fun t z => heq t z)
      (fun t z => limF_eq hWc hC0 hC1n hC1 hf₀ hL t z),
    kinField_isSmoothBddField hW hWb hf₀ κ hcont⟩

end KineticRiesz.LaneA.LocalFlow
