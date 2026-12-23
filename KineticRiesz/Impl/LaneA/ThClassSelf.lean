module

public import KineticRiesz.Impl.LaneF.GridJ
public import KineticRiesz.Impl.LaneA.ThClassLattice
public import KineticRiesz.Frozen.LaneF.SelfForce
public import KineticRiesz.Frozen.LaneF.GridAngle
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# th:class TC-1 (eq:self, l.3916-3951), author A: `‖S_i‖_{C^k} ≲ (1 + log m) m^{max(q,s)} / N`

The source argument (l.3937-3951) runs as follows.
- Pairing `α` with `-α` cancels the tangential components:
  `½(K_s(x - O_θ x) + K_s(x - O_{-θ} x)) = (I - C_θ) x / |x - O_θ x|^{s+2}`.
  Here `I - C_θ` multiplies plane `j` by `u_j = 1 - cos θ_j`, and `|x - O_θ x|² = 2 ∑_j u_j r_j²`.
- Factoring `w = ∑_j u_j` out of the numerator and the denominator gives `w^{-s/2} G(p, x)`, with `p = u / w`.
  The function `G` is smooth with bounded derivatives on `[0,1]^q × K` (compactness, radii `≥ δ`).
- Since `w ≳ |θ|²` (`one_sub_cos_ge`), each summand costs `C_k |α|^{-s}`.
- Summing with `grid_sum_le` (staged, ThClassLattice) gives the bound.

Output form. The sides only need to be bounded by `M`. The bound is `C (1 + log M) M^{s + max(q-s,0)} / N`.
With `N ≍ n m^q` and `M ≍ m` this is the source's `ε_n² = (1 + log m) m^{(s-q)+}/n`. Consumers: TC-2 (Gronwall
for `E(t)`) and TC-18/19.

Provenance (reused unchanged): F's staged `planeRotation_even/odd/rest`, `sum_split_planes`, `one_sub_cos_ge`
(Impl/LaneF/GridJ.lean); A's staged `grid_sum_le`, `supAbs`, `repVec` (ThClassLattice).
-/

set_option autoImplicit false

public section

open Finset Filter Topology

namespace KineticRiesz.Impl.LaneA.ThClass

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

variable {d : ℕ}

/-! ### 1. Geometry of `x - O_θ x` -/

/-- `r_j(y)²`. -/
@[expose] def rsq (q : ℕ) (hq : 2 * q ≤ d) (j : Fin q) (y : Pos d) : ℝ :=
  y.ofLp ⟨2 * j.val, by omega⟩ ^ 2 + y.ofLp ⟨2 * j.val + 1, by omega⟩ ^ 2

theorem rsq_nonneg (q : ℕ) (hq : 2 * q ≤ d) (j : Fin q) (y : Pos d) : 0 ≤ rsq q hq j y := by
  unfold rsq; positivity

theorem rsq_eq_planeRadius_sq (q : ℕ) (hq : 2 * q ≤ d) (j : Fin q) (y : Pos d) :
    rsq q hq j y = planeRadius q hq j y ^ 2 := by
  unfold planeRadius rsq; rw [Real.sq_sqrt (by positivity)]

/-- The plane-diagonal map: multiply plane `j` by `p j`, kill the remaining coordinates. -/
@[expose] noncomputable def planeDiag (q : ℕ) (_hq : 2 * q ≤ d) (p : Fin q → ℝ) (y : Pos d) : Pos d :=
  WithLp.toLp 2 (fun i : Fin d => if h : i.val / 2 < q then p ⟨i.val / 2, h⟩ * y.ofLp i else 0)

/-- Pairing `θ` with `-θ`: `(y - O_θ y) + (y - O_{-θ} y) = 2 (I - C_θ) y`. -/
theorem sub_rot_add_sub_rot_neg (q : ℕ) (hq : 2 * q ≤ d) (θ : Fin q → ℝ) (y : Pos d) :
    (y - planeRotation q hq θ y) + (y - planeRotation q hq (-θ) y) =
      (2 : ℝ) • planeDiag q hq (fun j => 1 - Real.cos (θ j)) y := by
  ext i
  simp only [planeRotation, planeDiag, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Pi.neg_apply, Real.cos_neg, Real.sin_neg]
  split_ifs <;> ring

/-- `|y - O_θ y|² = 2 ∑_j (1 - cos θ_j) r_j(y)²`. -/
theorem norm_sub_rot_sq (q : ℕ) (hq : 2 * q ≤ d) (θ : Fin q → ℝ) (y : Pos d) :
    ‖y - planeRotation q hq θ y‖ ^ 2 = 2 * ∑ j, (1 - Real.cos (θ j)) * rsq q hq j y := by
  rw [EuclideanSpace.real_norm_sq_eq, sum_split_planes q hq, mul_sum]
  have hrest : ∑ c ∈ univ.filter (fun c : Fin d => 2 * q ≤ c.val),
      (y - planeRotation q hq θ y).ofLp c ^ 2 = 0 := by
    refine sum_eq_zero fun c hc => ?_
    simp only [mem_filter, mem_univ, true_and] at hc
    simp [PiLp.sub_apply, planeRotation_rest q hq θ y c hc]
  rw [hrest, add_zero]
  refine sum_congr rfl fun j _ => ?_
  simp only [PiLp.sub_apply, planeRotation_even, planeRotation_odd, rsq]
  linear_combination (y.ofLp ⟨2 * j.val, by omega⟩ ^ 2 + y.ofLp ⟨2 * j.val + 1, by omega⟩ ^ 2) *
    Real.sin_sq_add_cos_sq (θ j)

/-- The quadratic form `Q_p(y) = ∑_j p_j r_j(y)²`. -/
@[expose] noncomputable def quadP (q : ℕ) (hq : 2 * q ≤ d) (p : Fin q → ℝ) (y : Pos d) : ℝ :=
  ∑ j, p j * rsq q hq j y

/-- The normalized paired kernel `G(p, y) = (2 Q_p(y))^{-(s+2)/2} P_p y`. -/
@[expose] noncomputable def pairG (q : ℕ) (hq : 2 * q ≤ d) (s : ℝ) (p : Fin q → ℝ) (y : Pos d) : Pos d :=
  (2 * quadP q hq p y) ^ (-(s + 2) / 2) • planeDiag q hq p y

theorem planeDiag_smul (q : ℕ) (hq : 2 * q ≤ d) (w : ℝ) (p : Fin q → ℝ) (y : Pos d) :
    planeDiag q hq (fun j => w * p j) y = w • planeDiag q hq p y := by
  ext i
  simp only [planeDiag, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul]
  split_ifs <;> ring

/-- **Pair formula.** With `u_j = 1 - cos θ_j`, `w = ∑ u_j > 0`, `p = u / w` and `Q_p(y) > 0`:
`K_s(y - O_θ y) + K_s(y - O_{-θ} y) = 2 w^{-s/2} G(p, y)`. -/
theorem rieszForce_pair (q : ℕ) (hq : 2 * q ≤ d) (s : ℝ) (θ : Fin q → ℝ) (y : Pos d)
    (hw : 0 < ∑ j, (1 - Real.cos (θ j)))
    (hQ : 0 < quadP q hq (fun j => (1 - Real.cos (θ j)) / ∑ l, (1 - Real.cos (θ l))) y) :
    rieszForce s (y - planeRotation q hq θ y) + rieszForce s (y - planeRotation q hq (-θ) y) =
      (2 * (∑ j, (1 - Real.cos (θ j))) ^ (-s / 2)) •
        pairG q hq s (fun j => (1 - Real.cos (θ j)) / ∑ l, (1 - Real.cos (θ l))) y := by
  set w : ℝ := ∑ j, (1 - Real.cos (θ j)) with hw_def
  set p : Fin q → ℝ := fun j => (1 - Real.cos (θ j)) / w with hp_def
  set Q := quadP q hq p y with hQ_def
  have hu' : ∀ j, 1 - Real.cos (θ j) = w * p j := fun j => by
    simp only [hp_def]; field_simp
  have hu : (fun j => 1 - Real.cos (θ j)) = fun j => w * p j := funext hu'
  have hsq : ∀ φ : Fin q → ℝ, (∀ j, Real.cos (φ j) = Real.cos (θ j)) →
      ‖y - planeRotation q hq φ y‖ ^ 2 = 2 * w * Q := by
    intro φ hφ
    have hj : ∀ j, (1 - Real.cos (φ j)) * rsq q hq j y = w * (p j * rsq q hq j y) := fun j => by
      rw [hφ j, hu' j]; ring
    rw [norm_sub_rot_sq, Finset.sum_congr rfl (fun j _ => hj j), ← Finset.mul_sum, hQ_def, quadP]
    ring
  have hpow : ∀ φ : Fin q → ℝ, (∀ j, Real.cos (φ j) = Real.cos (θ j)) →
      (‖y - planeRotation q hq φ y‖ ^ (s + 2))⁻¹ = (2 * w * Q) ^ (-(s + 2) / 2) := by
    intro φ hφ
    have h0 : 0 ≤ ‖y - planeRotation q hq φ y‖ := norm_nonneg _
    have e : ‖y - planeRotation q hq φ y‖ = (2 * w * Q) ^ (1 / 2 : ℝ) := by
      rw [← hsq φ hφ, ← Real.sqrt_eq_rpow, Real.sqrt_sq h0]
    have hpos : 0 ≤ 2 * w * Q := by positivity
    rw [e, ← Real.rpow_mul hpos, ← Real.rpow_neg hpos]
    congr 1; ring
  have hA := hpow θ (fun _ => rfl)
  have hB := hpow (-θ) (fun j => by simp [Real.cos_neg])
  have hsum := sub_rot_add_sub_rot_neg q hq θ y
  rw [hu, planeDiag_smul] at hsum
  unfold rieszForce
  rw [hA, hB, ← smul_add, hsum, pairG]
  have hsplit : (2 * w * Q) ^ (-(s + 2) / 2) = w ^ (-(s + 2) / 2) * (2 * Q) ^ (-(s + 2) / 2) := by
    rw [show 2 * w * Q = w * (2 * Q) by ring, Real.mul_rpow hw.le (by positivity)]
  have hw' : w * w ^ (-(s + 2) / 2) = w ^ (-s / 2) := by
    have e : -s / 2 = 1 + (-(s + 2) / 2) := by ring
    rw [e, Real.rpow_add hw, Real.rpow_one]
  rw [hsplit, smul_smul, smul_smul, smul_smul]
  congr 1
  calc w ^ (-(s + 2) / 2) * (2 * Q) ^ (-(s + 2) / 2) * 2 * w
      = 2 * (w * w ^ (-(s + 2) / 2)) * (2 * Q) ^ (-(s + 2) / 2) := by ring
    _ = 2 * w ^ (-s / 2) * (2 * Q) ^ (-(s + 2) / 2) := by rw [hw']

/-! ### 2. Pairing the grid sum -/

/-- Negation on a grid index, `α ↦ -α mod side`. -/
@[expose] def gridNeg {q : ℕ} {side : Fin q → ℕ} (α : GridIdx side) : GridIdx side :=
  fun ℓ => ⟨(side ℓ - (α ℓ).val) % side ℓ, Nat.mod_lt _ (by have := (α ℓ).isLt; omega)⟩

theorem gridNeg_val_eq_zero {q : ℕ} {side : Fin q → ℕ} (α : GridIdx side) (ℓ : Fin q) :
    (gridNeg α ℓ).val = 0 ↔ (α ℓ).val = 0 := by
  have hlt := (α ℓ).isLt
  simp only [gridNeg]
  by_cases h0 : (α ℓ).val = 0
  · simp [h0]
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem gridNeg_gridNeg {q : ℕ} {side : Fin q → ℕ} (α : GridIdx side) : gridNeg (gridNeg α) = α := by
  funext ℓ
  have hlt := (α ℓ).isLt
  ext
  simp only [gridNeg]
  by_cases h0 : (α ℓ).val = 0
  · simp [h0]
  · rw [Nat.mod_eq_of_lt (a := side ℓ - (α ℓ).val) (by omega),
      show side ℓ - (side ℓ - (α ℓ).val) = (α ℓ).val by omega, Nat.mod_eq_of_lt hlt]

theorem planeRotation_congr (q : ℕ) (hq : 2 * q ≤ d) {α β : Fin q → ℝ}
    (hc : ∀ ℓ, Real.cos (α ℓ) = Real.cos (β ℓ)) (hs : ∀ ℓ, Real.sin (α ℓ) = Real.sin (β ℓ)) :
    planeRotation q hq α = planeRotation q hq β := by
  funext y; ext i
  simp only [planeRotation, PiLp.toLp_apply]
  split_ifs <;> simp only [hc, hs]

theorem planeRotation_gridNeg (q : ℕ) (hq : 2 * q ≤ d) {side : Fin q → ℕ} (α : GridIdx side) :
    planeRotation q hq (gridAngle (gridNeg α)) = planeRotation q hq (-gridAngle α) := by
  have key : ∀ ℓ, Real.cos (gridAngle (gridNeg α) ℓ) = Real.cos ((-gridAngle α) ℓ) ∧
      Real.sin (gridAngle (gridNeg α) ℓ) = Real.sin ((-gridAngle α) ℓ) := by
    intro ℓ
    have hlt := (α ℓ).isLt
    have hn : (0 : ℝ) < side ℓ := by exact_mod_cast (show 0 < side ℓ by omega)
    simp only [gridAngle, gridNeg, Pi.neg_apply, Real.cos_neg, Real.sin_neg]
    by_cases h0 : (α ℓ).val = 0
    · simp [h0]
    · rw [Nat.mod_eq_of_lt (by omega), Nat.cast_sub hlt.le]
      have e : 2 * Real.pi * ((side ℓ : ℝ) - ((α ℓ : ℕ) : ℝ)) / (side ℓ : ℝ) =
          2 * Real.pi - 2 * Real.pi * ((α ℓ : ℕ) : ℝ) / (side ℓ : ℝ) := by
        field_simp
      rw [e, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
      exact ⟨rfl, rfl⟩
  exact planeRotation_congr q hq (fun ℓ => (key ℓ).1) (fun ℓ => (key ℓ).2)

/-- The nonzero grid indices (the filter of the frozen `selfForce`). -/
@[expose] noncomputable def nzIdx {q : ℕ} (side : Fin q → ℕ) : Finset (GridIdx side) :=
  univ.filter fun α : GridIdx side => ∃ ℓ, (α ℓ).val ≠ 0

theorem sum_rieszForce_neg (q : ℕ) (hq : 2 * q ≤ d) (s : ℝ) (side : Fin q → ℕ) (y : Pos d) :
    ∑ α ∈ nzIdx side, rieszForce s (y - planeRotation q hq (gridAngle α) y) =
      ∑ α ∈ nzIdx side, rieszForce s (y - planeRotation q hq (-gridAngle α) y) := by
  have hmem : ∀ α ∈ nzIdx side, gridNeg α ∈ nzIdx side := by
    intro α hα
    simp only [nzIdx, mem_filter, mem_univ, true_and] at hα ⊢
    obtain ⟨ℓ, hℓ⟩ := hα
    exact ⟨ℓ, fun h => hℓ ((gridNeg_val_eq_zero α ℓ).1 h)⟩
  refine Finset.sum_nbij' gridNeg gridNeg hmem hmem (fun α _ => gridNeg_gridNeg α)
    (fun α _ => gridNeg_gridNeg α) (fun α _ => ?_)
  rw [← planeRotation_gridNeg, gridNeg_gridNeg]

/-- `S(y) = N⁻¹ ∑_{α ≠ 0} ½ (K_s(y - O_θ y) + K_s(y - O_{-θ} y))`, everywhere. -/
theorem selfForce_eq_pair (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (N : ℕ) (side : Fin q → ℕ) (y : Pos d) :
    selfForce s q hq N side y = (N : ℝ)⁻¹ • ∑ α ∈ nzIdx side, (1 / 2 : ℝ) •
      (rieszForce s (y - planeRotation q hq (gridAngle α) y) +
        rieszForce s (y - planeRotation q hq (-gridAngle α) y)) := by
  have h := sum_rieszForce_neg q hq s side y
  simp only [selfForce]
  congr 1
  rw [← smul_sum, sum_add_distrib, ← h, ← two_smul ℝ, smul_smul]
  norm_num
  rfl

/-! ### 3. Uniform bounds for the smooth model -/

/-- Uniform bound for partial iterated derivatives of a smooth function of `(p, y)` on a compact set. -/
theorem exists_bound_iteratedFDeriv_partial {P E G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : P × E → G) (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) {S : Set P} {K : Set E}
    (hS : IsCompact S) (hK : IsCompact K) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, ∀ y ∈ K, ‖iteratedFDeriv ℝ k (fun y => F (p, y)) y‖ ≤ C := by
  have hk : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have key : ∀ p y, ‖iteratedFDeriv ℝ k (fun y => F (p, y)) y‖ ≤ ‖iteratedFDeriv ℝ k F (p, y)‖ := by
    intro p y
    have hF' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : P × E => F (z + (p, 0))) :=
      hF.comp (contDiff_id.add contDiff_const)
    have e : (fun y => F (p, y)) = (fun z : P × E => F (z + (p, 0))) ∘ ContinuousLinearMap.inr ℝ P E := by
      funext y; simp
    rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hF' y hk, iteratedFDeriv_comp_add_right]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have h1 : ∏ _i : Fin k, ‖ContinuousLinearMap.inr ℝ P E‖ ≤ 1 := by
      rw [Finset.prod_const]
      exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ P E)
    have h2 : (ContinuousLinearMap.inr ℝ P E y + (p, 0)) = (p, y) := by simp
    rw [h2]
    calc ‖iteratedFDeriv ℝ k F (p, y)‖ * ∏ _i : Fin k, ‖ContinuousLinearMap.inr ℝ P E‖
        ≤ ‖iteratedFDeriv ℝ k F (p, y)‖ * 1 := by gcongr
      _ = _ := mul_one _
  have hc : Continuous fun z : P × E => ‖iteratedFDeriv ℝ k F z‖ :=
    (hF.continuous_iteratedFDeriv hk).norm
  obtain ⟨C, hC⟩ := (hS.prod hK).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun p hp y hy => (key p y).trans ?_⟩
  have := hC (p, y) ⟨hp, hy⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
  exact this.trans (le_max_left _ _)

/-- A smooth function `≥ c/2 > 0` equal to the identity on `[c, ∞)`. -/
@[expose] noncomputable def floorFn (c : ℝ) (t : ℝ) : ℝ :=
  c / 2 + Real.smoothTransition ((t - c / 2) / (c / 2)) * (t - c / 2)

theorem floorFn_pos {c : ℝ} (hc : 0 < c) (t : ℝ) : 0 < floorFn c t := by
  unfold floorFn
  by_cases ht : t ≤ c / 2
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
    linarith
  · have := Real.smoothTransition.nonneg ((t - c / 2) / (c / 2))
    have : 0 ≤ Real.smoothTransition ((t - c / 2) / (c / 2)) * (t - c / 2) :=
      mul_nonneg this (by linarith)
    linarith

theorem floorFn_eq {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : c ≤ t) : floorFn c t = t := by
  unfold floorFn
  rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)]
  ring

theorem contDiff_floorFn (c : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (floorFn c) := by
  unfold floorFn
  exact contDiff_const.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)).mul (contDiff_id.sub contDiff_const))

/-- The globally smooth model `G̃(p, y) = floor(2 Q_p(y))^{-(s+2)/2} P_p y`. -/
@[expose] noncomputable def pairGt (q : ℕ) (hq : 2 * q ≤ d) (s c : ℝ) (z : (Fin q → ℝ) × Pos d) : Pos d :=
  floorFn c (2 * quadP q hq z.1 z.2) ^ (-(s + 2) / 2) • planeDiag q hq z.1 z.2

theorem contDiff_pairGt (q : ℕ) (hq : 2 * q ≤ d) (s : ℝ) {c : ℝ} (hc : 0 < c) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pairGt q hq s c) := by
  have hco : ∀ i : Fin d, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : (Fin q → ℝ) × Pos d => z.2.ofLp i) :=
    fun i => (EuclideanSpace.proj i : Pos d →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hpj : ∀ j : Fin q, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : (Fin q → ℝ) × Pos d => z.1 j) :=
    fun j => (ContinuousLinearMap.proj j : (Fin q → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_fst
  have hQ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : (Fin q → ℝ) × Pos d => 2 * quadP q hq z.1 z.2) := by
    unfold quadP rsq
    refine contDiff_const.mul (ContDiff.sum fun j _ => (hpj j).mul ?_)
    exact ((hco _).pow 2).add ((hco _).pow 2)
  have hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : (Fin q → ℝ) × Pos d => floorFn c (2 * quadP q hq z.1 z.2) ^ (-(s + 2) / 2)) :=
    ((contDiff_floorFn c).comp hQ).rpow_const_of_ne (fun z => (floorFn_pos hc _).ne')
  have hD : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : (Fin q → ℝ) × Pos d => planeDiag q hq z.1 z.2) := by
    refine contDiff_piLp' 2 fun i => ?_
    simp only [planeDiag, PiLp.toLp_apply]
    split_ifs with h
    · exact (hpj _).mul (hco i)
    · exact contDiff_const
  exact hF.smul hD

/-! ### 4. Lower bound for `w = ∑_j (1 - cos θ_j)` on grid angles -/

theorem cos_gridAngle_eq {q : ℕ} {side : Fin q → ℕ} (α : GridIdx side) (ℓ : Fin q) :
    Real.cos (gridAngle α ℓ) = Real.cos (2 * Real.pi * (shortRep (α ℓ) : ℝ) / side ℓ) := by
  have hlt := (α ℓ).isLt
  have hn : (side ℓ : ℝ) ≠ 0 := by exact_mod_cast (show side ℓ ≠ 0 by omega)
  simp only [gridAngle, shortRep]
  split_ifs with h
  · simp
  · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    rw [show 2 * Real.pi * (((α ℓ : ℕ) : ℝ) - (side ℓ : ℝ)) / (side ℓ : ℝ) =
        2 * Real.pi * ((α ℓ : ℕ) : ℝ) / (side ℓ : ℝ) - 2 * Real.pi by field_simp]
    rw [Real.cos_sub_two_pi]

theorem abs_shortRep_angle_le {q : ℕ} {side : Fin q → ℕ} (α : GridIdx side) (ℓ : Fin q) :
    |2 * Real.pi * (shortRep (α ℓ) : ℝ) / side ℓ| ≤ Real.pi := by
  have hlt := (α ℓ).isLt
  have hn : (0 : ℝ) < side ℓ := by exact_mod_cast (show 0 < side ℓ by omega)
  have hpi := Real.pi_pos
  have h2 : 2 * |(shortRep (α ℓ) : ℝ)| ≤ side ℓ := by
    simp only [shortRep]
    split_ifs with h
    · rw [Int.cast_natCast, abs_of_nonneg (by positivity)]; exact_mod_cast h
    · have hlt' : ((α ℓ).val : ℝ) < side ℓ := by exact_mod_cast hlt
      push_cast
      rw [abs_of_neg (by linarith)]
      have : (side ℓ : ℝ) < 2 * ((α ℓ).val : ℝ) := by exact_mod_cast (show side ℓ < 2 * (α ℓ).val by omega)
      linarith
  rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_of_pos hn,
    div_le_iff₀ hn]
  nlinarith

theorem w_ge (q : ℕ) (hq1 : 1 ≤ q) {side : Fin q → ℕ} {M : ℕ} (hM : ∀ ℓ, side ℓ ≤ M)
    (α : GridIdx side) :
    8 * ((supAbs (repVec α) : ℕ) : ℝ) ^ 2 / (M : ℝ) ^ 2 ≤ ∑ j, (1 - Real.cos (gridAngle α j)) := by
  have : Nonempty (Fin q) := ⟨⟨0, hq1⟩⟩
  obtain ⟨ℓ, -, hℓ⟩ := Finset.exists_mem_eq_sup (univ : Finset (Fin q)) univ_nonempty
    (fun ℓ => (repVec α ℓ).natAbs)
  have hlt := (α ℓ).isLt
  have hn : (0 : ℝ) < side ℓ := by exact_mod_cast (show 0 < side ℓ by omega)
  have hnM : (side ℓ : ℝ) ≤ M := by exact_mod_cast hM ℓ
  have hnn : ∀ j ∈ univ, 0 ≤ 1 - Real.cos (gridAngle α j) := fun j _ => by
    linarith [Real.cos_le_one (gridAngle α j)]
  refine le_trans ?_ (Finset.single_le_sum hnn (mem_univ ℓ))
  rw [cos_gridAngle_eq]
  refine le_trans ?_ (one_sub_cos_ge (abs_shortRep_angle_le α ℓ))
  have hk : ((supAbs (repVec α) : ℕ) : ℝ) ^ 2 = (shortRep (α ℓ) : ℝ) ^ 2 := by
    have e : supAbs (repVec α) = (shortRep (α ℓ)).natAbs := hℓ
    rw [e, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [hk]
  have hpi := Real.pi_pos
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le hn hnM
  rw [div_pow, mul_pow, div_le_iff₀ (by positivity)]
  have e2 : 2 / Real.pi ^ 2 * ((2 * Real.pi) ^ 2 * (shortRep (α ℓ) : ℝ) ^ 2 / (side ℓ : ℝ) ^ 2) *
      (M : ℝ) ^ 2 = 8 * (shortRep (α ℓ) : ℝ) ^ 2 * ((M : ℝ) ^ 2 / (side ℓ : ℝ) ^ 2) := by
    field_simp; ring
  rw [e2]
  have h1 : 1 ≤ (M : ℝ) ^ 2 / (side ℓ : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity), one_mul]; gcongr
  have h0 : 0 ≤ 8 * (shortRep (α ℓ) : ℝ) ^ 2 := by positivity
  nlinarith

theorem one_le_supAbs {q : ℕ} {side : Fin q → ℕ} {α : GridIdx side} (hα : α ∈ nzIdx side) :
    1 ≤ supAbs (repVec α) := by
  simp only [nzIdx, mem_filter, mem_univ, true_and] at hα
  obtain ⟨ℓ, hℓ⟩ := hα
  have hlt := (α ℓ).isLt
  have h1 : 1 ≤ (repVec α ℓ).natAbs := by
    simp only [repVec, shortRep]
    split_ifs <;> omega
  exact h1.trans (Finset.le_sup (f := fun ℓ => (repVec α ℓ).natAbs) (mem_univ ℓ))

/-- `w^{-s/2} ≤ 8^{-s/2} M^s |α|^{-s}` on the nonzero grid indices. -/
theorem w_rpow_le (q : ℕ) (hq1 : 1 ≤ q) {s : ℝ} (hs0 : 0 ≤ s) {side : Fin q → ℕ} {M : ℕ}
    (hM : ∀ ℓ, side ℓ ≤ M) (hpos : ∀ ℓ, 0 < side ℓ) {α : GridIdx side} (hα : α ∈ nzIdx side) :
    (∑ j, (1 - Real.cos (gridAngle α j))) ^ (-s / 2) ≤
      (8 : ℝ) ^ (-s / 2) * (M : ℝ) ^ s * ((supAbs (repVec α) : ℕ) : ℝ) ^ (-s) := by
  have hK : (1 : ℝ) ≤ ((supAbs (repVec α) : ℕ) : ℝ) := by exact_mod_cast one_le_supAbs hα
  set K : ℝ := ((supAbs (repVec α) : ℕ) : ℝ)
  have hM0 : (0 : ℝ) < M := by
    have := hM ⟨0, hq1⟩; have := hpos ⟨0, hq1⟩
    exact_mod_cast (show 0 < M by omega)
  have hlow := w_ge q hq1 hM α
  have hb : 0 < 8 * K ^ 2 / (M : ℝ) ^ 2 := by positivity
  refine (Real.rpow_le_rpow_of_nonpos hb hlow (by linarith)).trans (le_of_eq ?_)
  rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) (by positivity)]
  have eK : (K ^ 2) ^ (-s / 2) = K ^ (-s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
  have eM : ((M : ℝ) ^ 2) ^ (-s / 2) = ((M : ℝ) ^ s)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le, ← Real.rpow_neg hM0.le]; congr 1; push_cast; ring
  rw [eK, eM, div_inv_eq_mul]; ring

/-! ### 5. eq:self -/

/-- **eq:self (l.3916-3951).** On a compact set with all radii `≥ δ`, for grids with sides `≤ M`:
`‖D^k S‖ ≤ C N⁻¹ (1 + log M) M^{s + max(q-s,0)}`, uniformly in `N`, the side vector and `M`. -/
theorem selfForce_iteratedFDeriv_le (q : ℕ) (hq : 2 * q ≤ d) (hq1 : 1 ≤ q) (s : ℝ) (hs0 : 0 ≤ s)
    (K : Set (Pos d)) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (side : Fin q → ℕ) (M : ℕ), (∀ ℓ, 0 < side ℓ) → (∀ ℓ, side ℓ ≤ M) →
      ∀ x ∈ K, (∀ l, δ ≤ planeRadius q hq l x) →
        ‖iteratedFDeriv ℝ k (selfForce s q hq N side) x‖ ≤
          C * (N : ℝ)⁻¹ * (1 + Real.log M) * (M : ℝ) ^ (s + max ((q : ℝ) - s) 0) := by
  set c : ℝ := δ ^ 2 with hc_def
  have hc : 0 < c := by positivity
  obtain ⟨C₀, hC₀, hbd⟩ := exists_bound_iteratedFDeriv_partial (pairGt q hq s c)
    (contDiff_pairGt q hq s hc) (isCompact_univ_pi fun _ : Fin q => isCompact_Icc (a := (0 : ℝ)) (b := 1))
    hK k
  set L : ℝ := 2 * q * 3 ^ (q - 1)
  refine ⟨C₀ * (8 : ℝ) ^ (-s / 2) * L, by positivity, fun N side M hpos hM x hx hxδ => ?_⟩
  have hM0 : (0 : ℝ) < M := by
    have := hM ⟨0, hq1⟩; have := hpos ⟨0, hq1⟩
    exact_mod_cast (show 0 < M by omega)
  -- notation for the summands
  set w : GridIdx side → ℝ := fun α => ∑ j, (1 - Real.cos (gridAngle α j)) with hw_def
  set p : GridIdx side → Fin q → ℝ := fun α j => (1 - Real.cos (gridAngle α j)) / w α with hp_def
  have hwpos : ∀ α ∈ nzIdx side, 0 < w α := by
    intro α hα
    have := w_ge q hq1 hM α
    have hK1 : (1 : ℝ) ≤ ((supAbs (repVec α) : ℕ) : ℝ) := by exact_mod_cast one_le_supAbs hα
    exact lt_of_lt_of_le (by positivity) this
  have hp01 : ∀ α ∈ nzIdx side, p α ∈ Set.pi Set.univ fun _ : Fin q => Set.Icc (0 : ℝ) 1 := by
    intro α hα j _
    have hw := hwpos α hα
    have hnn : ∀ l ∈ univ, 0 ≤ 1 - Real.cos (gridAngle α l) := fun l _ => by
      linarith [Real.cos_le_one (gridAngle α l)]
    refine ⟨div_nonneg (hnn j (mem_univ j)) hw.le, ?_⟩
    rw [div_le_one hw]
    exact Finset.single_le_sum hnn (mem_univ j)
  have hpsum : ∀ α ∈ nzIdx side, ∑ j, p α j = 1 := by
    intro α hα
    simp only [hp_def, ← Finset.sum_div]
    exact div_self (hwpos α hα).ne'
  -- the open neighbourhood where all radii exceed δ/√2
  set U : Set (Pos d) := {y | ∀ j, c / 2 < rsq q hq j y} with hU
  have hUo : IsOpen U := by
    have : U = ⋂ j : Fin q, {y | c / 2 < rsq q hq j y} := by ext y; simp [hU]
    rw [this]
    refine isOpen_iInter_of_finite fun j => isOpen_lt continuous_const ?_
    unfold rsq
    exact ((EuclideanSpace.proj _ : Pos d →L[ℝ] ℝ).continuous.pow 2).add
      ((EuclideanSpace.proj _ : Pos d →L[ℝ] ℝ).continuous.pow 2)
  have hxU : x ∈ U := by
    intro j
    rw [rsq_eq_planeRadius_sq]
    have := hxδ j
    have : c ≤ planeRadius q hq j x ^ 2 := by rw [hc_def]; gcongr
    linarith
  -- on U the self-force is the finite sum of smooth models
  have hQ : ∀ α ∈ nzIdx side, ∀ y ∈ U, c / 2 ≤ quadP q hq (p α) y := by
    intro α hα y hy
    have hp := hp01 α hα
    calc c / 2 = ∑ j, p α j * (c / 2) := by rw [← Finset.sum_mul, hpsum α hα, one_mul]
      _ ≤ ∑ j, p α j * rsq q hq j y :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hy j).le (hp j (Set.mem_univ j)).1
  have heq : selfForce s q hq N side =ᶠ[𝓝 x]
      fun y => (N : ℝ)⁻¹ • ∑ α ∈ nzIdx side, (w α ^ (-s / 2)) • pairGt q hq s c (p α, y) := by
    filter_upwards [hUo.mem_nhds hxU] with y hy
    rw [selfForce_eq_pair]
    congr 1
    refine sum_congr rfl fun α hα => ?_
    have hQα := hQ α hα y hy
    have hpair := rieszForce_pair q hq s (gridAngle α) y (hwpos α hα) (by
      have : 0 < quadP q hq (p α) y := lt_of_lt_of_le (by positivity) hQα
      exact this)
    rw [hpair, smul_smul]
    have hG : pairGt q hq s c (p α, y) = pairG q hq s (p α) y := by
      simp only [pairGt, pairG]
      rw [floorFn_eq hc (by linarith)]
    rw [hG]
    congr 1
    ring
  rw [heq.iteratedFDeriv ℝ k |>.eq_of_nhds]
  have hsm : ∀ α, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => pairGt q hq s c (p α, y)) :=
    fun α => (contDiff_pairGt q hq s hc).comp (contDiff_prodMk_right _)
  have hk : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hsum_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y => ∑ α ∈ nzIdx side, (w α ^ (-s / 2)) • pairGt q hq s c (p α, y)) :=
    ContDiff.sum fun α _ => (hsm α).const_smul (w α ^ (-s / 2))
  rw [iteratedFDeriv_const_smul_apply' ((hsum_cd.of_le hk).contDiffAt)]
  rw [iteratedFDeriv_fun_sum_apply (fun α _ => (((hsm α).const_smul (w α ^ (-s / 2))).of_le hk).contDiffAt)]
  have hterm : ∀ α ∈ nzIdx side,
      ‖iteratedFDeriv ℝ k (fun y => (w α ^ (-s / 2)) • pairGt q hq s c (p α, y)) x‖ ≤
        C₀ * (8 : ℝ) ^ (-s / 2) * (M : ℝ) ^ s * ((supAbs (repVec α) : ℕ) : ℝ) ^ (-s) := by
    intro α hα
    rw [iteratedFDeriv_const_smul_apply' (((hsm α).of_le hk).contDiffAt), norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hwpos α hα).le _)]
    have h1 := hbd (p α) (hp01 α hα) x hx
    have h2 := w_rpow_le q hq1 hs0 hM hpos hα
    calc w α ^ (-s / 2) * ‖iteratedFDeriv ℝ k (fun y => pairGt q hq s c (p α, y)) x‖
        ≤ ((8 : ℝ) ^ (-s / 2) * (M : ℝ) ^ s * ((supAbs (repVec α) : ℕ) : ℝ) ^ (-s)) * C₀ :=
          mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hgrid := grid_sum_le hq1 hM s
  rw [norm_smul, norm_inv, Real.norm_natCast]
  have hN : 0 ≤ (N : ℝ)⁻¹ := by positivity
  calc (N : ℝ)⁻¹ * ‖∑ α ∈ nzIdx side,
        iteratedFDeriv ℝ k (fun y => (w α ^ (-s / 2)) • pairGt q hq s c (p α, y)) x‖
      ≤ (N : ℝ)⁻¹ * ∑ α ∈ nzIdx side,
          C₀ * (8 : ℝ) ^ (-s / 2) * (M : ℝ) ^ s * ((supAbs (repVec α) : ℕ) : ℝ) ^ (-s) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum hterm)) hN
    _ = (N : ℝ)⁻¹ * (C₀ * (8 : ℝ) ^ (-s / 2) * (M : ℝ) ^ s) *
          ∑ α ∈ nzIdx side, ((supAbs (repVec α) : ℕ) : ℝ) ^ (-s) := by
        rw [← mul_sum]; ring
    _ ≤ (N : ℝ)⁻¹ * (C₀ * (8 : ℝ) ^ (-s / 2) * (M : ℝ) ^ s) *
          (L * (1 + Real.log M) * (M : ℝ) ^ max ((q : ℝ) - s) 0) := by
        gcongr
        exact hgrid
    _ = C₀ * (8 : ℝ) ^ (-s / 2) * L * (N : ℝ)⁻¹ * (1 + Real.log M) *
          (M : ℝ) ^ (s + max ((q : ℝ) - s) 0) := by
        rw [Real.rpow_add hM0]; ring

end KineticRiesz.Impl.LaneA.ThClass
