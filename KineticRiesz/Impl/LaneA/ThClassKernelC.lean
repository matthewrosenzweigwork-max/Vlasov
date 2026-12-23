module

public import KineticRiesz.Frozen.Shared.rieszForce
public import KineticRiesz.Frozen.Shared.planeRotation
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# th:class TC-17a layer 3 (author A): the complexified Riesz kernel and the complex angular rotation

This file supplies the complex extension used in eq:strip (l.4665-4675):
- `cRot q hq ζ p` is the plane rotation with complex angles (`Complex.cos/sin`);
- `cK s p = (∑ p_i²)^{-(s+2)/2} • p` is the kernel on `ℂ^d`, with the principal branch.
Facts proved here:
- (G1) restriction: `cK s (ι p) = ι (rieszForce s p)` and `cRot (ι α) (ι x) = ι (O_α x)`;
- (G4) "the complex bilinear square stays in the disk centred at `D_*²` of radius `D_*²/2`": if
  `‖P - ι p‖∞ ≤ ‖p‖/(8d)` then `∑ P_i²` lies in the slit plane and `‖cK s P‖ ≤ 2^{(s+4)/2} ‖p‖^{-(s+1)}`;
- (G5) `‖cos(a+w) - cos a‖, ‖sin(a+w) - sin a‖ ≤ 4‖w‖` for real `a` and `‖w‖ ≤ 1`.
-/

set_option autoImplicit false

@[expose] public section

open Complex

namespace KineticRiesz.Impl.LaneA.ThClassStrip

open KineticRiesz

/-- Complexification of a real vector. -/
noncomputable def cι {d : ℕ} (x : Pos d) : Fin d → ℂ := fun i => ((x.ofLp i : ℝ) : ℂ)

/-- Plane rotation with complex angles (same index layout as `planeRotation`). -/
noncomputable def cRot {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (ζ : Fin q → ℂ) (p : Fin d → ℂ) : Fin d → ℂ :=
  fun i =>
    if h : i.val / 2 < q then
      if he : i.val % 2 = 0 then
        Complex.cos (ζ ⟨i.val / 2, h⟩) * p i - Complex.sin (ζ ⟨i.val / 2, h⟩) * p ⟨i.val + 1, by omega⟩
      else
        Complex.sin (ζ ⟨i.val / 2, h⟩) * p ⟨i.val - 1, by omega⟩ + Complex.cos (ζ ⟨i.val / 2, h⟩) * p i
    else p i

/-- The complexified kernel `(∑ p_i²)^{-(s+2)/2} • p`. -/
noncomputable def cK {d : ℕ} (s : ℝ) (p : Fin d → ℂ) : Fin d → ℂ :=
  ((∑ i, p i ^ 2) ^ (((-(s + 2) / 2 : ℝ)) : ℂ)) • p

theorem cRot_real {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (x : Pos d) :
    cRot q hq (fun j => (α j : ℂ)) (cι x) = cι (planeRotation q hq α x) := by
  funext i
  simp only [cRot, cι, planeRotation]
  split_ifs <;> push_cast <;> rfl

theorem cK_real {d : ℕ} (s : ℝ) (p : Pos d) : cK s (cι p) = cι (rieszForce s p) := by
  have hsq : (∑ i, (cι p) i ^ 2) = (((‖p‖ ^ 2 : ℝ)) : ℂ) := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [cι]
  have hpow : ((‖p‖ ^ 2 : ℝ) : ℂ) ^ (((-(s + 2) / 2 : ℝ)) : ℂ) = (((‖p‖ ^ (s + 2))⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cpow (by positivity)]
    congr 1
    rw [← Real.rpow_natCast_mul (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _)]
    congr 1; push_cast; ring
  rw [cK, hsq, hpow]
  funext i
  simp only [rieszForce, cι, Pi.smul_apply, smul_eq_mul, PiLp.smul_apply]
  push_cast; ring

/-! ### Trigonometric perturbation bounds -/

theorem norm_cos_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖Complex.cos w - 1‖ ≤ 2 * ‖w‖ := by
  have h1 : ‖w * I‖ ≤ 1 := by simpa using hw
  have h2 : ‖-w * I‖ ≤ 1 := by simpa using hw
  have e : Complex.cos w - 1 = ((Complex.exp (w * I) - 1) + (Complex.exp (-w * I) - 1)) / 2 := by
    rw [Complex.cos]; ring
  rw [e, norm_div]
  have := norm_add_le (Complex.exp (w * I) - 1) (Complex.exp (-w * I) - 1)
  have a1 := Complex.norm_exp_sub_one_le h1
  have a2 := Complex.norm_exp_sub_one_le h2
  simp only [norm_mul, Complex.norm_I, mul_one, norm_neg] at a1 a2
  rw [show ‖(2 : ℂ)‖ = 2 by simp]
  linarith

theorem norm_sin_le_two {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖Complex.sin w‖ ≤ 2 * ‖w‖ := by
  have h1 : ‖w * I‖ ≤ 1 := by simpa using hw
  have h2 : ‖-w * I‖ ≤ 1 := by simpa using hw
  have e : Complex.sin w = ((Complex.exp (-w * I) - 1) - (Complex.exp (w * I) - 1)) * I / 2 := by
    rw [Complex.sin]; ring
  rw [e, norm_div, norm_mul, Complex.norm_I, mul_one]
  have := norm_sub_le (Complex.exp (-w * I) - 1) (Complex.exp (w * I) - 1)
  have a1 := Complex.norm_exp_sub_one_le h1
  have a2 := Complex.norm_exp_sub_one_le h2
  simp only [norm_mul, Complex.norm_I, mul_one, norm_neg] at a1 a2
  rw [show ‖(2 : ℂ)‖ = 2 by simp]
  linarith

theorem norm_cos_real_le (a : ℝ) : ‖Complex.cos (a : ℂ)‖ ≤ 1 := by
  rw [← Complex.ofReal_cos, Complex.norm_real]; exact Real.abs_cos_le_one a

theorem norm_sin_real_le (a : ℝ) : ‖Complex.sin (a : ℂ)‖ ≤ 1 := by
  rw [← Complex.ofReal_sin, Complex.norm_real]; exact Real.abs_sin_le_one a

theorem norm_cos_add_sub_le (a : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.cos (a + w) - Complex.cos a‖ ≤ 4 * ‖w‖ := by
  have e : Complex.cos (a + w) - Complex.cos a =
      Complex.cos a * (Complex.cos w - 1) - Complex.sin a * Complex.sin w := by
    rw [Complex.cos_add]; ring
  rw [e]
  calc _ ≤ ‖Complex.cos a * (Complex.cos w - 1)‖ + ‖Complex.sin a * Complex.sin w‖ := norm_sub_le _ _
    _ ≤ 1 * (2 * ‖w‖) + 1 * (2 * ‖w‖) := by
        rw [norm_mul, norm_mul]
        gcongr
        · exact norm_cos_real_le a
        · exact norm_cos_sub_one_le hw
        · exact norm_sin_real_le a
        · exact norm_sin_le_two hw
    _ = 4 * ‖w‖ := by ring

theorem norm_sin_add_sub_le (a : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.sin (a + w) - Complex.sin a‖ ≤ 4 * ‖w‖ := by
  have e : Complex.sin (a + w) - Complex.sin a =
      Complex.sin a * (Complex.cos w - 1) + Complex.cos a * Complex.sin w := by
    rw [Complex.sin_add]; ring
  rw [e]
  calc _ ≤ ‖Complex.sin a * (Complex.cos w - 1)‖ + ‖Complex.cos a * Complex.sin w‖ := norm_add_le _ _
    _ ≤ 1 * (2 * ‖w‖) + 1 * (2 * ‖w‖) := by
        rw [norm_mul, norm_mul]
        gcongr
        · exact norm_sin_real_le a
        · exact norm_cos_sub_one_le hw
        · exact norm_cos_real_le a
        · exact norm_sin_le_two hw
    _ = 4 * ‖w‖ := by ring

/-! ### (G4) the kernel bound near a real point -/

theorem abs_ofLp_le_norm {d : ℕ} (p : Pos d) (i : Fin d) : |p.ofLp i| ≤ ‖p‖ := by
  have h : (p.ofLp i) ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f := fun j => (p.ofLp j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact abs_le_of_sq_le_sq' h (norm_nonneg _) |> fun h => abs_le.2 h

theorem norm_cι_le {d : ℕ} (p : Pos d) : ‖cι p‖ ≤ ‖p‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  simp only [cι, Complex.norm_real, Real.norm_eq_abs]
  exact abs_ofLp_le_norm p i

theorem cK_bound {d : ℕ} (s : ℝ) (hs : 0 ≤ s) (p : Pos d) (hp : p ≠ 0) (P : Fin d → ℂ)
    (hP : ‖P - cι p‖ ≤ ‖p‖ / (8 * d)) :
    (∑ i, P i ^ 2) ∈ slitPlane ∧ ‖cK s P‖ ≤ 2 ^ ((s + 4) / 2) * ‖p‖ ^ (-(s + 1)) := by
  have hp0 : 0 < ‖p‖ := norm_pos_iff.2 hp
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · exact absurd (by ext i; exact i.elim0) hp
    · exact h
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set W := P - cι p with hW
  have hWi : ∀ i, ‖W i‖ ≤ ‖p‖ / (8 * d) := fun i => (norm_le_pi_norm W i).trans hP
  have hpi : ∀ i, ‖((p.ofLp i : ℝ) : ℂ)‖ ≤ ‖p‖ := fun i => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_ofLp_le_norm p i
  have hE : ‖(∑ i, P i ^ 2) - ((‖p‖ ^ 2 : ℝ) : ℂ)‖ ≤ ‖p‖ ^ 2 / 2 := by
    have e : (∑ i, P i ^ 2) - ((‖p‖ ^ 2 : ℝ) : ℂ) =
        ∑ i, W i * (2 * ((p.ofLp i : ℝ) : ℂ) + W i) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hW, Pi.sub_apply, cι]; ring
    rw [e]
    calc ‖∑ i, W i * (2 * ((p.ofLp i : ℝ) : ℂ) + W i)‖
        ≤ ∑ i : Fin d, ‖p‖ / (8 * d) * (2 * ‖p‖ + ‖p‖ / (8 * d)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [norm_mul]
          refine mul_le_mul (hWi i) ((norm_add_le _ _).trans ?_) (norm_nonneg _) (by positivity)
          rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by simp]
          gcongr
          · exact hpi i
          · exact hWi i
      _ = ‖p‖ ^ 2 * (1 / 4 + 1 / (64 * d)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp; ring
      _ ≤ ‖p‖ ^ 2 / 2 := by
          have : 1 / (64 * (d : ℝ)) ≤ 1 / 64 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [(by exact_mod_cast hd : (1 : ℝ) ≤ d)]
          nlinarith [sq_nonneg ‖p‖]
  have hre : ‖p‖ ^ 2 / 2 ≤ (∑ i, P i ^ 2).re := by
    have h1 : |((∑ i, P i ^ 2) - ((‖p‖ ^ 2 : ℝ) : ℂ)).re| ≤ ‖p‖ ^ 2 / 2 :=
      (Complex.abs_re_le_norm _).trans hE
    have h2 : ((∑ i, P i ^ 2) - ((‖p‖ ^ 2 : ℝ) : ℂ)).re = (∑ i, P i ^ 2).re - ‖p‖ ^ 2 := by
      rw [Complex.sub_re, Complex.ofReal_re]
    rw [h2] at h1
    linarith [(abs_le.1 h1).1]
  have hpos : 0 < ‖p‖ ^ 2 / 2 := by positivity
  refine ⟨mem_slitPlane_iff.2 (Or.inl (hpos.trans_le hre)), ?_⟩
  have hnorm : ‖p‖ ^ 2 / 2 ≤ ‖∑ i, P i ^ 2‖ := hre.trans (Complex.re_le_norm _)
  have hPn : ‖P‖ ≤ 2 * ‖p‖ := by
    have : P = cι p + W := by rw [hW]; abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    have : ‖p‖ / (8 * d) ≤ ‖p‖ := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [(by exact_mod_cast hd : (1 : ℝ) ≤ d)]
    linarith [norm_cι_le p]
  set y : ℝ := -(s + 2) / 2 with hy
  have hy0 : y ≤ 0 := by rw [hy]; linarith
  rw [cK, norm_smul, Complex.norm_cpow_real]
  calc ‖∑ i, P i ^ 2‖ ^ y * ‖P‖ ≤ (‖p‖ ^ 2 / 2) ^ y * (2 * ‖p‖) := by
        exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hpos hnorm hy0) hPn (norm_nonneg _) (by positivity)
    _ = 2 ^ ((s + 4) / 2) * ‖p‖ ^ (-(s + 1)) := by
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast_mul hp0.le]
        have h1 : ‖p‖ ^ (((2 : ℕ) : ℝ) * y) * ‖p‖ = ‖p‖ ^ (-(s + 1)) := by
          rw [← Real.rpow_add_one hp0.ne']; congr 1; rw [hy]; push_cast; ring
        have h2 : (2 : ℝ) ^ ((s + 4) / 2) = 2 * ((2 : ℝ) ^ y)⁻¹ := by
          rw [← Real.rpow_neg (by norm_num), show (s + 4) / 2 = 1 + -y by rw [hy]; ring,
            Real.rpow_add (by norm_num), Real.rpow_one]
        rw [h2, ← h1]; field_simp

/-! ### (G5) the complex rotation near a real angle -/

theorem cRot_sub_le {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (ζ : Fin q → ℂ) {r : ℝ} (hr1 : r ≤ 1)
    (hζ : ‖ζ - fun j => (α j : ℂ)‖ ≤ r) (p : Fin d → ℂ) :
    ‖cRot q hq ζ p - cRot q hq (fun j => (α j : ℂ)) p‖ ≤ 8 * r * ‖p‖ := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hζ
  have hw : ∀ j, ‖ζ j - (α j : ℂ)‖ ≤ r := fun j => (norm_le_pi_norm (ζ - fun j => (α j : ℂ)) j).trans hζ
  have hz : ∀ j, ζ j = (α j : ℂ) + (ζ j - (α j : ℂ)) := fun j => by ring
  have hc : ∀ j, ‖Complex.cos (ζ j) - Complex.cos (α j)‖ ≤ 4 * r := fun j => by
    rw [hz j]; exact (norm_cos_add_sub_le _ ((hw j).trans hr1)).trans (by gcongr; exact hw j)
  have hs : ∀ j, ‖Complex.sin (ζ j) - Complex.sin (α j)‖ ≤ 4 * r := fun j => by
    rw [hz j]; exact (norm_sin_add_sub_le _ ((hw j).trans hr1)).trans (by gcongr; exact hw j)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have hp : ∀ k, ‖p k‖ ≤ ‖p‖ := fun k => norm_le_pi_norm p k
  simp only [cRot, Pi.sub_apply]
  split_ifs with h he
  · set j : Fin q := ⟨i.val / 2, h⟩
    have e : Complex.cos (ζ j) * p i - Complex.sin (ζ j) * p ⟨i.val + 1, by omega⟩ -
        (Complex.cos (α j) * p i - Complex.sin (α j) * p ⟨i.val + 1, by omega⟩) =
        (Complex.cos (ζ j) - Complex.cos (α j)) * p i -
          (Complex.sin (ζ j) - Complex.sin (α j)) * p ⟨i.val + 1, by omega⟩ := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    nlinarith [hc j, hs j, hp i, hp ⟨i.val + 1, by omega⟩, norm_nonneg (p i),
      norm_nonneg (p ⟨i.val + 1, by omega⟩), norm_nonneg (Complex.cos (ζ j) - Complex.cos (α j)),
      norm_nonneg (Complex.sin (ζ j) - Complex.sin (α j))]
  · set j : Fin q := ⟨i.val / 2, h⟩
    have e : Complex.sin (ζ j) * p ⟨i.val - 1, by omega⟩ + Complex.cos (ζ j) * p i -
        (Complex.sin (α j) * p ⟨i.val - 1, by omega⟩ + Complex.cos (α j) * p i) =
        (Complex.sin (ζ j) - Complex.sin (α j)) * p ⟨i.val - 1, by omega⟩ +
          (Complex.cos (ζ j) - Complex.cos (α j)) * p i := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    nlinarith [hc j, hs j, hp i, hp ⟨i.val - 1, by omega⟩, norm_nonneg (p i),
      norm_nonneg (p ⟨i.val - 1, by omega⟩), norm_nonneg (Complex.cos (ζ j) - Complex.cos (α j)),
      norm_nonneg (Complex.sin (ζ j) - Complex.sin (α j))]
  · simp only [sub_self, norm_zero]; positivity

theorem norm_cRot_real_le {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (p : Fin d → ℂ) :
    ‖cRot q hq (fun j => (α j : ℂ)) p‖ ≤ 2 * ‖p‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have hp : ∀ k, ‖p k‖ ≤ ‖p‖ := fun k => norm_le_pi_norm p k
  simp only [cRot]
  split_ifs with h he
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    nlinarith [norm_cos_real_le (α ⟨i.val / 2, h⟩), norm_sin_real_le (α ⟨i.val / 2, h⟩), hp i,
      hp ⟨i.val + 1, by omega⟩, norm_nonneg (p i), norm_nonneg (p ⟨i.val + 1, by omega⟩)]
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    nlinarith [norm_cos_real_le (α ⟨i.val / 2, h⟩), norm_sin_real_le (α ⟨i.val / 2, h⟩), hp i,
      hp ⟨i.val - 1, by omega⟩, norm_nonneg (p i), norm_nonneg (p ⟨i.val - 1, by omega⟩)]
  · linarith [hp i, norm_nonneg p]

end KineticRiesz.Impl.LaneA.ThClassStrip
