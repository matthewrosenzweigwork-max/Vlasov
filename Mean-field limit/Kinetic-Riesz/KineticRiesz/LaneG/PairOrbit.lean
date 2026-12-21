module

public import KineticRiesz.LaneG.GroupOrbit
public import KineticRiesz.LaneG.PairAngle
public import KineticRiesz.LaneG.PairAngleLog

/-!
# Limiting velocities of the isolated pair orbit (sec:isolated, l.5841-5912)

For the isolated pair orbit `w` with parameters `k = (p, e, A, B, u₀)` (`e = η` for `s > 0`,
`e = b` for `s = 0`):
* `s > 0`: the velocity `y'` of the first member tends to `p n₊` as `t → +∞` and to `p n₋` as
  `t → -∞`, with `n± = ±cos θ A + sin θ B` and `θ` given by eq:angle;
* `s = 0`: the speed tends to infinity, and the direction `y'/|y'|` tends to `n₊` resp. `n₋`, with
  `θ = ∫₀¹ b/√(b²(1-u²) - 2 log u)` (l.5896-5898, "limiting directions of velocity", l.5912).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.LaneG

open Complex Filter Topology Set

/-- The scattering angle: eq:angle for `s > 0` (l.5858-5860), the `b`-integral of l.5896-5898
for `s = 0`. -/
@[expose] def pairTheta (s e : ℝ) : ℝ :=
  if s = 0 then PairAngle.thetaLog e else PairAngle.thetaPos s e

/-- `n₊ = cos θ A + sin θ B` (l.5843). -/
@[expose] def pairNPlus {d : ℕ} (s : ℝ) (k : PairParam d) : Pos d :=
  Real.cos (pairTheta s k.2.1) • k.2.2.1 + Real.sin (pairTheta s k.2.1) • k.2.2.2.1

/-- `n₋ = -cos θ A + sin θ B` (l.5843). -/
@[expose] def pairNMinus {d : ℕ} (s : ℝ) (k : PairParam d) : Pos d :=
  (-Real.cos (pairTheta s k.2.1)) • k.2.2.1 + Real.sin (pairTheta s k.2.1) • k.2.2.2.1

theorem rieszForce_neg' {d : ℕ} (s : ℝ) (x : Pos d) : rieszForce s (-x) = -rieszForce s x := by
  simp [rieszForce, norm_neg, smul_neg]

/-- Componentwise equations of a two-member group orbit. -/
theorem pair_hasDerivAt {d : ℕ} {s c : ℝ} {w : ℝ → Config d 2} (hw : IsGroupOrbit s c w)
    (i j : Fin 2) (hij : i ≠ j) (t : ℝ) :
    HasDerivAt (fun t => (w t i).1) (w t i).2 t ∧
      HasDerivAt (fun t => (w t i).2) (c • rieszForce s ((w t i).1 - (w t j).1)) t := by
  have hi := hasDerivAt_pi.1 (hw.2 t) i
  have hfil : Finset.univ.filter (· ≠ i) = ({j} : Finset (Fin 2)) := by
    ext l; fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all
  have h1 : HasDerivAt (fun t => (w t i).1) (w t i).2 t :=
    (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt t hi
  have h2 : HasDerivAt (fun t => (w t i).2)
      (c • ∑ l ∈ Finset.univ.filter (· ≠ i), rieszForce s ((w t i).1 - (w t l).1)) t :=
    (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt t hi
  rw [hfil, Finset.sum_singleton] at h2
  exact ⟨h1, h2⟩

theorem pair_tau_eq {d : ℕ} {s lam : ℝ} {N : ℕ} {k : PairParam d} {w : ℝ → Config d 2}
    (hw : IsPairOrbit s lam N k w) :
    w (pairTau s lam N k.1 k.2.1 k.2.2.2.2) 0 =
        (pairR0 s lam N k.1 k.2.1 • k.2.2.1, pairV0 s lam N k.1 k.2.1 • k.2.2.2.1) ∧
      w (pairTau s lam N k.1 k.2.1 k.2.2.2.2) 1 =
        (-(pairR0 s lam N k.1 k.2.1 • k.2.2.1), -(pairV0 s lam N k.1 k.2.1 • k.2.2.2.1)) := by
  rw [hw.2]; exact ⟨rfl, rfl⟩

/-- The center of mass stays at rest at the origin: the second member is at `-y` with
velocity `-y'`. -/
theorem pair_antisymm {d : ℕ} {s lam : ℝ} {N : ℕ} {k : PairParam d} {w : ℝ → Config d 2}
    (hw : IsPairOrbit s lam N k w) (t : ℝ) :
    (w t 1).1 = -(w t 0).1 ∧ (w t 1).2 = -(w t 0).2 := by
  have hg := hw.1
  obtain ⟨hτ0, hτ1⟩ := pair_tau_eq hw
  have hS : ∀ t, HasDerivAt (fun t => (w t 0).2 + (w t 1).2) 0 t := fun t => by
    have a := (pair_hasDerivAt hg 0 1 (by decide) t).2
    have b := (pair_hasDerivAt hg 1 0 (by decide) t).2
    convert a.add b using 1
    rw [show (w t 1).1 - (w t 0).1 = -((w t 0).1 - (w t 1).1) by abel, rieszForce_neg', smul_neg,
      add_neg_cancel]
  have hSc : ∀ t, (w t 0).2 + (w t 1).2 = 0 := fun t => by
    rw [is_const_of_deriv_eq_zero (fun t => (hS t).differentiableAt) (fun t => (hS t).deriv) t
      (pairTau s lam N k.1 k.2.1 k.2.2.2.2), hτ0, hτ1]
    simp
  have hX : ∀ t, HasDerivAt (fun t => (w t 0).1 + (w t 1).1) 0 t := fun t => by
    have a := (pair_hasDerivAt hg 0 1 (by decide) t).1
    have b := (pair_hasDerivAt hg 1 0 (by decide) t).1
    convert a.add b using 1
    rw [hSc t]
  have hXc : ∀ t, (w t 0).1 + (w t 1).1 = 0 := fun t => by
    rw [is_const_of_deriv_eq_zero (fun t => (hX t).differentiableAt) (fun t => (hX t).deriv) t
      (pairTau s lam N k.1 k.2.1 k.2.2.2.2), hτ0, hτ1]
    simp
  exact ⟨by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact hXc t,
    by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact hSc t⟩

theorem pair_y_ne {d : ℕ} {s lam : ℝ} {N : ℕ} {k : PairParam d} {w : ℝ → Config d 2}
    (hw : IsPairOrbit s lam N k w) (t : ℝ) : (w t 0).1 ≠ 0 := by
  intro h0
  apply hw.1.1 t 0 1 (by decide)
  rw [(pair_antisymm hw t).1, h0, neg_zero]

/-- The relative equation `y'' = κ |y|^{-s-2} y` (l.5837-5839). -/
theorem pair_y_ddot {d : ℕ} {s lam : ℝ} {N : ℕ} {k : PairParam d} {w : ℝ → Config d 2}
    (hw : IsPairOrbit s lam N k w) (t : ℝ) :
    HasDerivAt (fun t => (w t 0).2)
      ((pairKappa s lam N * (‖(w t 0).1‖ ^ (s + 2))⁻¹) • (w t 0).1) t := by
  have h2 : (2 : ℝ) ^ (-s - 1) = 2 / 2 ^ (s + 2) := by
    rw [show -s - 1 = (1 : ℝ) - (s + 2) by ring, Real.rpow_sub two_pos, Real.rpow_one]
  have hy : ‖(w t 0).1‖ ^ (s + 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (norm_pos_iff.2 (pair_y_ne hw t)) _).ne'
  have h22 : (2 : ℝ) ^ (s + 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  convert (pair_hasDerivAt hw.1 0 1 (by decide) t).2 using 1
  rw [(pair_antisymm hw t).1, sub_neg_eq_add, ← two_smul ℝ, rieszForce, norm_smul, Real.norm_two,
    Real.mul_rpow (by norm_num) (norm_nonneg _), smul_smul, smul_smul, pairKappa, h2]
  congr 1
  field_simp

/-- Planarity of a central motion: with `y(τ) = r₀ A`, `y'(τ) = v₀ B` (`r₀ v₀ ≠ 0`, `A, B`
orthonormal), `y` and `y'` stay in `span {A, B}` (conservation of `y ∧ y'`). -/
theorem planar_of_central {d : ℕ} {y v : ℝ → Pos d} {g : ℝ → ℝ}
    (hy : ∀ t, HasDerivAt y (v t) t) (hv : ∀ t, HasDerivAt v (g t • y t) t) {A B : Pos d}
    (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hAB : inner ℝ A B = 0) {τ r₀ v₀ : ℝ} (hr : r₀ ≠ 0)
    (hv0 : v₀ ≠ 0) (hyτ : y τ = r₀ • A) (hvτ : v τ = v₀ • B) (t : ℝ) :
    y t = inner ℝ (y t) A • A + inner ℝ (y t) B • B ∧
      v t = inner ℝ (v t) A • A + inner ℝ (v t) B • B := by
  have hd : ∀ (a b : Pos d) t, HasDerivAt
      (fun t => inner ℝ (y t) a * inner ℝ (v t) b - inner ℝ (y t) b * inner ℝ (v t) a) 0 t := by
    intro a b t
    have h1 := fun c : Pos d => HasDerivAt.inner ℝ (hy t) (hasDerivAt_const t c)
    have h2 := fun c : Pos d => HasDerivAt.inner ℝ (hv t) (hasDerivAt_const t c)
    have := ((h1 a).mul (h2 b)).sub ((h1 b).mul (h2 a))
    convert this using 1
    simp only [inner_zero_right, zero_add, real_inner_smul_left]
    ring
  have hc : ∀ a b : Pos d, inner ℝ (y t) a * inner ℝ (v t) b - inner ℝ (y t) b * inner ℝ (v t) a =
      inner ℝ (y τ) a * inner ℝ (v τ) b - inner ℝ (y τ) b * inner ℝ (v τ) a := fun a b =>
    is_const_of_deriv_eq_zero (fun t => (hd a b t).differentiableAt) (fun t => (hd a b t).deriv) t τ
  have hAA : inner ℝ A A = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hA, one_pow]
  have hBB : inner ℝ B B = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hB, one_pow]
  have hBA : inner ℝ B A = (0 : ℝ) := by rw [real_inner_comm, hAB]
  have eAB := hc A B
  rw [hyτ, hvτ, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, hAA, hBB, hAB, hBA] at eAB
  have key : ∀ u : Pos d, inner ℝ A u = 0 → inner ℝ B u = 0 →
      inner ℝ (y t) u = 0 ∧ inner ℝ (v t) u = 0 := by
    intro u hAu hBu
    have hUA : inner ℝ u A = (0 : ℝ) := by rw [real_inner_comm, hAu]
    have hUB : inner ℝ u B = (0 : ℝ) := by rw [real_inner_comm, hBu]
    have eA := hc u A
    have eB := hc u B
    rw [hyτ, hvτ, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hAu, hBu, hBA, hAA] at eA
    rw [hyτ, hvτ, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hAu, hBu, hBB, hAB] at eB
    have hrv : r₀ * v₀ ≠ 0 := mul_ne_zero hr hv0
    constructor
    · have : inner ℝ (y t) u * (r₀ * v₀) = 0 := by
        linear_combination (-(inner ℝ (y t) u)) * eAB + inner ℝ (y t) A * eB -
          inner ℝ (y t) B * eA
      exact (mul_eq_zero.1 this).resolve_right hrv
    · have : inner ℝ (v t) u * (r₀ * v₀) = 0 := by
        linear_combination (-(inner ℝ (v t) u)) * eAB - inner ℝ (v t) B * eA +
          inner ℝ (v t) A * eB
      exact (mul_eq_zero.1 this).resolve_right hrv
  have proj : ∀ x : Pos d, inner ℝ x (x - inner ℝ x A • A - inner ℝ x B • B) = 0 →
      x = inner ℝ x A • A + inner ℝ x B • B := by
    intro x hx
    have hA' : inner ℝ A (x - inner ℝ x A • A - inner ℝ x B • B) = 0 := by
      simp only [inner_sub_right, real_inner_smul_right, hAA, hAB, real_inner_comm A x]; ring
    have hB' : inner ℝ B (x - inner ℝ x A • A - inner ℝ x B • B) = 0 := by
      simp only [inner_sub_right, real_inner_smul_right, hBB, hBA, real_inner_comm B x]; ring
    have h0 : ‖x - inner ℝ x A • A - inner ℝ x B • B‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      conv_lhs => arg 2; rw [show x - inner ℝ x A • A - inner ℝ x B • B =
        x - inner ℝ x A • A - inner ℝ x B • B from rfl]
      rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hx, hA', hB']
      ring
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
    rw [norm_eq_zero, sub_sub, sub_eq_zero] at this
    exact this
  refine ⟨proj _ ?_, proj _ ?_⟩
  · have hA' : inner ℝ A (y t - inner ℝ (y t) A • A - inner ℝ (y t) B • B) = 0 := by
      simp only [inner_sub_right, real_inner_smul_right, hAA, hAB, real_inner_comm A (y t)]; ring
    have hB' : inner ℝ B (y t - inner ℝ (y t) A • A - inner ℝ (y t) B • B) = 0 := by
      simp only [inner_sub_right, real_inner_smul_right, hBB, hBA, real_inner_comm B (y t)]; ring
    exact (key _ hA' hB').1
  · have hA' : inner ℝ A (v t - inner ℝ (v t) A • A - inner ℝ (v t) B • B) = 0 := by
      simp only [inner_sub_right, real_inner_smul_right, hAA, hAB, real_inner_comm A (v t)]; ring
    have hB' : inner ℝ B (v t - inner ℝ (v t) A • A - inner ℝ (v t) B • B) = 0 := by
      simp only [inner_sub_right, real_inner_smul_right, hBB, hBA, real_inner_comm B (v t)]; ring
    exact (key _ hA' hB').2

theorem norm_sq_plane {d : ℕ} {A B : Pos d} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hAB : inner ℝ A B = 0)
    (a b : ℝ) : ‖a • A + b • B‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have hBA : inner ℝ B A = (0 : ℝ) := by rw [real_inner_comm, hAB]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hAB, hBA]
  rw [norm_smul, norm_smul, mul_pow, mul_pow, hA, hB, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]
  ring

/-- Reduction of the pair orbit to the planar complex problem: `z = ⟪y,A⟫ + i⟪y,B⟫` in time
measured from closest approach. -/
theorem pair_reduce {d : ℕ} {s lam : ℝ} {N : ℕ} {k : PairParam d} {w : ℝ → Config d 2}
    (hw : IsPairOrbit s lam N k w) (hA : ‖k.2.2.1‖ = 1) (hB : ‖k.2.2.2.1‖ = 1)
    (hAB : inner ℝ k.2.2.1 k.2.2.2.1 = 0) (hr : pairR0 s lam N k.1 k.2.1 ≠ 0)
    (hv0 : pairV0 s lam N k.1 k.2.1 ≠ 0) :
    ∃ z z' : ℝ → ℂ, (∀ t, z t ≠ 0) ∧ (∀ t, HasDerivAt z (z' t) t) ∧
      (∀ t, HasDerivAt z' (((pairKappa s lam N * (‖z t‖ ^ (s + 2))⁻¹ : ℝ) : ℂ) * z t) t) ∧
      z 0 = (pairR0 s lam N k.1 k.2.1 : ℂ) ∧ z' 0 = (pairV0 s lam N k.1 k.2.1 : ℂ) * I ∧
      ∀ t, (w t 0).2 = (z' (t - pairTau s lam N k.1 k.2.1 k.2.2.2.2)).re • k.2.2.1 +
        (z' (t - pairTau s lam N k.1 k.2.1 k.2.2.2.2)).im • k.2.2.2.1 := by
  have hAA : inner ℝ k.2.2.1 k.2.2.1 = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hA, one_pow]
  have hBB : inner ℝ k.2.2.2.1 k.2.2.2.1 = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hB, one_pow]
  have hBA : inner ℝ k.2.2.2.1 k.2.2.1 = (0 : ℝ) := by rw [real_inner_comm, hAB]
  have hy : ∀ t, HasDerivAt (fun t => (w t 0).1) (w t 0).2 t := fun t =>
    (pair_hasDerivAt hw.1 0 1 (by decide) t).1
  have hv : ∀ t, HasDerivAt (fun t => (w t 0).2)
      ((pairKappa s lam N * (‖(w t 0).1‖ ^ (s + 2))⁻¹) • (w t 0).1) t := fun t => pair_y_ddot hw t
  have hτ := (pair_tau_eq hw).1
  have hpl := planar_of_central (y := fun t => (w t 0).1) (v := fun t => (w t 0).2) hy hv hA hB hAB
    hr hv0 (congrArg Prod.fst hτ) (congrArg Prod.snd hτ)
  set τ := pairTau s lam N k.1 k.2.1 k.2.2.2.2 with hτdef
  have hin : ∀ (f f' : ℝ → Pos d) (c : Pos d), (∀ t, HasDerivAt f (f' t) t) → ∀ t,
      HasDerivAt (fun t => inner ℝ (f (t + τ)) c) (inner ℝ (f' (t + τ)) c) t := by
    intro f f' c hf t
    have := HasDerivAt.inner ℝ (hf (t + τ)) (hasDerivAt_const (t + τ) c)
    simp only [inner_zero_right, zero_add] at this
    exact HasDerivAt.comp_add_const t τ this
  have hcx : ∀ (f f' : ℝ → Pos d), (∀ t, HasDerivAt f (f' t) t) → ∀ t,
      HasDerivAt (fun t => ((inner ℝ (f (t + τ)) k.2.2.1 : ℝ) : ℂ) +
          ((inner ℝ (f (t + τ)) k.2.2.2.1 : ℝ) : ℂ) * I)
        (((inner ℝ (f' (t + τ)) k.2.2.1 : ℝ) : ℂ) +
          ((inner ℝ (f' (t + τ)) k.2.2.2.1 : ℝ) : ℂ) * I) t := by
    intro f f' hf t
    exact ((hin f f' _ hf t).ofReal_comp).add ((hin f f' _ hf t).ofReal_comp.mul_const I)
  set z : ℝ → ℂ := fun t => ((inner ℝ ((w (t + τ) 0).1) k.2.2.1 : ℝ) : ℂ) +
    ((inner ℝ ((w (t + τ) 0).1) k.2.2.2.1 : ℝ) : ℂ) * I with hz
  set z' : ℝ → ℂ := fun t => ((inner ℝ ((w (t + τ) 0).2) k.2.2.1 : ℝ) : ℂ) +
    ((inner ℝ ((w (t + τ) 0).2) k.2.2.2.1 : ℝ) : ℂ) * I with hz'
  have hnorm : ∀ t, ‖z t‖ = ‖(w (t + τ) 0).1‖ := fun t => by
    have h1 : ‖z t‖ ^ 2 = ‖(w (t + τ) 0).1‖ ^ 2 := by
      rw [Complex.sq_norm, hz, Complex.normSq_add_mul_I]
      conv_rhs => rw [(hpl (t + τ)).1]
      rw [norm_sq_plane hA hB hAB]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1
  refine ⟨z, z', fun t h0 => pair_y_ne hw (t + τ) (norm_eq_zero.1 (by rw [← hnorm t, h0, norm_zero])),
    fun t => hcx _ _ hy t, fun t => ?_, ?_, ?_, fun t => ?_⟩
  · have := hcx _ _ hv t
    convert this using 1
    rw [real_inner_smul_left, real_inner_smul_left, hnorm t]
    push_cast
    ring
  · rw [hz]; simp only [zero_add]
    rw [congrArg Prod.fst hτ, real_inner_smul_left, real_inner_smul_left, hAA, hAB]
    simp
  · rw [hz']; simp only [zero_add]
    rw [congrArg Prod.snd hτ, real_inner_smul_left, real_inner_smul_left, hBA, hBB]
    simp
  · rw [hz']
    simp only [sub_add_cancel, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, zero_add]
    exact (hpl t).2

theorem plane_tendsto {d : ℕ} {A B : Pos d} {f : ℝ → ℂ} {l : Filter ℝ} {ζ : ℂ}
    (h : Tendsto f l (𝓝 ζ)) :
    Tendsto (fun t => (f t).re • A + (f t).im • B) l (𝓝 (ζ.re • A + ζ.im • B)) :=
  ((((Complex.continuous_re.tendsto ζ).comp h).smul_const A)).add
    (((Complex.continuous_im.tendsto ζ).comp h).smul_const B)

theorem exp_I_mul_re_im (θ : ℝ) : (Complex.exp (I * (θ : ℂ))).re = Real.cos θ ∧
    (Complex.exp (I * (θ : ℂ))).im = Real.sin θ := by
  rw [mul_comm]; exact ⟨Complex.exp_ofReal_mul_I_re θ, Complex.exp_ofReal_mul_I_im θ⟩

theorem neg_exp_eq (p θ : ℝ) : -(p : ℂ) * Complex.exp (-(I * (θ : ℂ))) =
    ((-p : ℝ) : ℂ) * Complex.exp (I * ((-θ : ℝ) : ℂ)) := by
  push_cast; ring_nf

theorem tendsto_sub_atTop (τ : ℝ) : Tendsto (fun t : ℝ => t - τ) atTop atTop :=
  tendsto_atTop_add_const_right _ (-τ) tendsto_id

theorem tendsto_sub_atBot (τ : ℝ) : Tendsto (fun t : ℝ => t - τ) atBot atBot :=
  tendsto_atBot_add_const_right _ (-τ) tendsto_id

/-- sec:isolated, pairs with `s > 0` (l.5852-5879): the relative velocity `y'` tends to `p n₊`
as `t → +∞` and to `p n₋` as `t → -∞`, with `θ` given by eq:angle. -/
theorem pairOrbit_tendsto_vel_pos {d : ℕ} {s lam : ℝ} {N : ℕ} (hs : 0 < s) (hlam : 0 < lam)
    (hN : 0 < N) {k : PairParam d} (hk : IsPairParamDomain s k) {w : ℝ → Config d 2}
    (hw : IsPairOrbit s lam N k w) :
    Tendsto (fun t => (w t 0).2) atTop (𝓝 (k.1 • pairNPlus s k)) ∧
      Tendsto (fun t => (w t 0).2) atBot (𝓝 (k.1 • pairNMinus s k)) := by
  obtain ⟨hp, he, -, hA, hB, hAB⟩ := hk
  obtain ⟨he0, he1⟩ := he hs
  have hκ := pairKappa_pos (s := s) hlam hN
  have hR0 : pairR0 s lam N k.1 k.2.1 = PairAngle.rZero (pairKappa s lam N) s k.1 k.2.1 := by
    simp only [pairR0, hs.ne', ↓reduceIte, PairAngle.rZero]
  have hV0 : pairV0 s lam N k.1 k.2.1 = k.1 * Real.sqrt (1 - k.2.1) := by
    simp only [pairV0, hs.ne', ↓reduceIte]
  have hr : pairR0 s lam N k.1 k.2.1 ≠ 0 := (pairR0_pos hlam hN hp (fun _ => he0) hs.le).ne'
  have hv0 : pairV0 s lam N k.1 k.2.1 ≠ 0 := by
    rw [hV0]; exact (mul_pos hp (Real.sqrt_pos.2 (by linarith))).ne'
  obtain ⟨z, z', hne, hdz, hddz, h0, h0', hrep⟩ := pair_reduce hw hA hB hAB hr hv0
  have hP : PairAngle.IsRieszPair (pairKappa s lam N) s k.1 k.2.1 z z' :=
    ⟨hκ, hs, hp, he0, he1, hne, hdz, hddz, by rw [h0, hR0], by rw [h0', hV0]⟩
  have hθ : pairTheta s k.2.1 = PairAngle.thetaPos s k.2.1 := by
    simp only [pairTheta, hs.ne', ↓reduceIte]
  refine ⟨?_, ?_⟩
  · have h1 := plane_tendsto (A := k.2.2.1) (B := k.2.2.2.1)
      (hP.tendsto_vel_theta.comp (tendsto_sub_atTop (pairTau s lam N k.1 k.2.1 k.2.2.2.2)))
    rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, (exp_I_mul_re_im _).1,
      (exp_I_mul_re_im _).2, ← hθ] at h1
    have hval : (k.1 * Real.cos (pairTheta s k.2.1)) • k.2.2.1 +
        (k.1 * Real.sin (pairTheta s k.2.1)) • k.2.2.2.1 = k.1 • pairNPlus s k := by
      rw [pairNPlus, smul_add, smul_smul, smul_smul]
    rw [hval] at h1
    exact h1.congr fun t => (hrep t).symm
  · have h1 := plane_tendsto (A := k.2.2.1) (B := k.2.2.2.1)
      (hP.tendsto_vel_theta_atBot.comp (tendsto_sub_atBot (pairTau s lam N k.1 k.2.1 k.2.2.2.2)))
    rw [neg_exp_eq, Complex.re_ofReal_mul, Complex.im_ofReal_mul, (exp_I_mul_re_im _).1,
      (exp_I_mul_re_im _).2, Real.cos_neg, Real.sin_neg, ← hθ] at h1
    have hval : (-k.1 * Real.cos (pairTheta s k.2.1)) • k.2.2.1 +
        (-k.1 * -Real.sin (pairTheta s k.2.1)) • k.2.2.2.1 = k.1 • pairNMinus s k := by
      rw [pairNMinus, smul_add, smul_smul, smul_smul]
      congr 1 <;> congr 1 <;> ring
    rw [hval] at h1
    exact h1.congr fun t => (hrep t).symm

/-- sec:isolated, pairs with `s = 0` (eq:logorbit, l.5888-5912): the speed is unbounded, and the
direction of the relative velocity tends to `n₊` as `t → +∞` and to `n₋` as `t → -∞`, with
`θ = ∫₀¹ b/√(b²(1-u²) - 2 log u)` ("`n±` are the limiting directions of velocity"). -/
theorem pairOrbit_tendsto_dir_log {d : ℕ} {lam : ℝ} {N : ℕ} (hlam : 0 < lam) (hN : 0 < N)
    {k : PairParam d} (hk : IsPairParamDomain 0 k) {w : ℝ → Config d 2}
    (hw : IsPairOrbit 0 lam N k w) :
    Tendsto (fun t => ‖(w t 0).2‖⁻¹ • (w t 0).2) atTop (𝓝 (pairNPlus 0 k)) ∧
      Tendsto (fun t => ‖(w t 0).2‖⁻¹ • (w t 0).2) atBot (𝓝 (pairNMinus 0 k)) := by
  obtain ⟨hp, -, hb, hA, hB, hAB⟩ := hk
  have hb0 := hb rfl
  have hκ := pairKappa_pos (s := 0) hlam hN
  have hsk := Real.sqrt_pos.2 hκ
  have hR0 : pairR0 0 lam N k.1 k.2.1 = Real.exp (-(k.1 ^ 2) / (2 * pairKappa 0 lam N)) := by
    simp only [pairR0, ↓reduceIte]
  have hV0 : pairV0 0 lam N k.1 k.2.1 = Real.sqrt (pairKappa 0 lam N) * k.2.1 := by
    simp only [pairV0, ↓reduceIte]
  have hr : pairR0 0 lam N k.1 k.2.1 ≠ 0 := by rw [hR0]; exact (Real.exp_pos _).ne'
  have hv0 : pairV0 0 lam N k.1 k.2.1 ≠ 0 := by rw [hV0]; exact (mul_pos hsk hb0).ne'
  obtain ⟨z, z', hne, hdz, hddz, h0, h0', hrep⟩ := pair_reduce hw hA hB hAB hr hv0
  have hL : PairAngle.IsLogPair (pairKappa 0 lam N) (pairR0 0 lam N k.1 k.2.1)
      (pairV0 0 lam N k.1 k.2.1) z z' :=
    ⟨hκ, by rw [hR0]; exact Real.exp_pos _, by rw [hV0]; exact mul_pos hsk hb0, hne, hdz,
      fun t => by have := hddz t; rwa [zero_add, Real.rpow_two] at this, h0, h0'⟩
  have hθ : pairTheta 0 k.2.1 =
      PairAngle.thetaLog (pairV0 0 lam N k.1 k.2.1 / Real.sqrt (pairKappa 0 lam N)) := by
    simp only [pairTheta, ↓reduceIte]
    rw [hV0, mul_div_cancel_left₀ _ hsk.ne']
  have hdirrep : ∀ t, ‖(w t 0).2‖⁻¹ • (w t 0).2 =
      (z' (t - pairTau 0 lam N k.1 k.2.1 k.2.2.2.2) /
        ((‖z' (t - pairTau 0 lam N k.1 k.2.1 k.2.2.2.2)‖ : ℝ) : ℂ)).re • k.2.2.1 +
      (z' (t - pairTau 0 lam N k.1 k.2.1 k.2.2.2.2) /
        ((‖z' (t - pairTau 0 lam N k.1 k.2.1 k.2.2.2.2)‖ : ℝ) : ℂ)).im • k.2.2.2.1 := by
    intro t
    have hn : ‖(w t 0).2‖ = ‖z' (t - pairTau 0 lam N k.1 k.2.1 k.2.2.2.2)‖ := by
      have h1 : ‖(w t 0).2‖ ^ 2 = ‖z' (t - pairTau 0 lam N k.1 k.2.1 k.2.2.2.2)‖ ^ 2 := by
        rw [hrep t, norm_sq_plane hA hB hAB, Complex.sq_norm, Complex.normSq_apply]; ring
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1
    rw [hn, div_eq_inv_mul, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      hrep t, smul_add, smul_smul, smul_smul]
  refine ⟨?_, ?_⟩
  · have h1 := plane_tendsto (A := k.2.2.1) (B := k.2.2.2.1)
      (hL.tendsto_dir.comp (tendsto_sub_atTop (pairTau 0 lam N k.1 k.2.1 k.2.2.2.2)))
    rw [(exp_I_mul_re_im _).1, (exp_I_mul_re_im _).2, ← hθ] at h1
    exact h1.congr fun t => (hdirrep t).symm
  · have h1 := plane_tendsto (A := k.2.2.1) (B := k.2.2.2.1)
      (hL.tendsto_dir_atBot.comp (tendsto_sub_atBot (pairTau 0 lam N k.1 k.2.1 k.2.2.2.2)))
    have hm : ∀ θ : ℝ, -Complex.exp (-(I * (θ : ℂ))) =
        ((-1 : ℝ) : ℂ) * Complex.exp (I * ((-θ : ℝ) : ℂ)) := fun θ => by push_cast; ring_nf
    rw [hm, Complex.re_ofReal_mul, Complex.im_ofReal_mul, (exp_I_mul_re_im _).1,
      (exp_I_mul_re_im _).2, Real.cos_neg, Real.sin_neg, ← hθ] at h1
    have hval : (-1 * Real.cos (pairTheta 0 k.2.1)) • k.2.2.1 +
        (-1 * -Real.sin (pairTheta 0 k.2.1)) • k.2.2.2.1 = pairNMinus 0 k := by
      rw [pairNMinus]
      congr 1 <;> congr 1 <;> ring
    rw [hval] at h1
    exact h1.congr fun t => (hdirrep t).symm

end KineticRiesz.LaneG
