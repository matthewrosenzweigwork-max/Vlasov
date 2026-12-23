module

public import KineticRiesz.Impl.LaneG.FailFlowCut
public import KineticRiesz.Impl.LaneG.FailEntTide
public import KineticRiesz.LaneG.PerturbMotion

/-!
# th:failure (iv), node Fiv5b-3b: the first-variation comparison (E1), source l.6567-6581

For the exact motion `x` and the isolated-groups motion `g` (same initial data), first variations
`ξ = ∂x`, `ζ = ∂g` in one parameter direction solve the variational equations
`ξ' = D(odeField)(x) ξ`, `ζ' = D(intField)(g) ζ` with `ξ(0) = ζ(0)`. The error `∂e = ξ − ζ` obeys, in each group,
`(∂e)'' = c·Σ_int DK(x_jj')(∂e_j − ∂e_j') + c·Σ_int (DK(x_jj') − DK(g_jj'))(ζ_j − ζ_j') + c·Σ_ext DK(x_jj')(ξ_j − ξ_j')`.
The first term is the barrier coefficient `Mint 0 lam m N ρ · ‖∂e_i‖` (PRD-54 C1, the same `ρ` as the
OrbitPkg whose `hMt` is reused), the second is the source constant `A₁` (C2: the consumer bounds it with
`M t² ≤ C`, `|e| ≤ C N²⁰ t²`), the third is the external row bound `L · max_k ‖ξ_k‖` (C3: `L` is a constant).
The comparison is G's staged `second_order_family` (PRD-27, applied under PRD-54), forward on `[0,T]` (C4).

UNCONDITIONAL on numerical inputs (pattern of `PerturbMotion.motion_bound`/`motion_lip`). Author F.
Consumers: Fiv5b-3c (E2 uses the E1 output in its source constant), Fiv5d, Fiv5g.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open Set KineticRiesz KineticRiesz.Impl.LaneG.Perturb
open scoped RealInnerProductSpace

variable {d : ℕ}

/-- Derivative of a pair-sum field `Z ↦ (j ↦ ((Z j).2, c • ∑_{j' ∈ S j} K((Z j).1 - (Z j').1)))`. -/
theorem fderiv_sumField_apply {N : ℕ} (c : ℝ) {K : Pos d → Pos d} (S : Fin N → Finset (Fin N))
    {X : Config d N} (hK : ∀ j, ∀ j' ∈ S j, DifferentiableAt ℝ K ((X j).1 - (X j').1))
    (U : Config d N) (j : Fin N) :
    fderiv ℝ (fun Z : Config d N => fun j => ((Z j).2, c • ∑ j' ∈ S j, K ((Z j).1 - (Z j').1))) X U j =
      ((U j).2, c • ∑ j' ∈ S j, fderiv ℝ K ((X j).1 - (X j').1) ((U j).1 - (U j').1)) := by
  set π₁ : Phase d →L[ℝ] Pos d := ContinuousLinearMap.fst ℝ (Pos d) (Pos d)
  set π₂ : Phase d →L[ℝ] Pos d := ContinuousLinearMap.snd ℝ (Pos d) (Pos d)
  set P : Fin N → Config d N →L[ℝ] Phase d := fun j => ContinuousLinearMap.proj j
  set Δ : Fin N → Fin N → Config d N →L[ℝ] Pos d := fun j j' => π₁.comp (P j) - π₁.comp (P j')
  have hΔ : ∀ j j' (Z : Config d N), Δ j j' Z = (Z j).1 - (Z j').1 := fun _ _ _ => rfl
  have hcomp : ∀ j, HasFDerivAt (fun Z : Config d N => ((Z j).2, c • ∑ j' ∈ S j, K ((Z j).1 - (Z j').1)))
      ((π₂.comp (P j)).prod (c • ∑ j' ∈ S j, (fderiv ℝ K ((X j).1 - (X j').1)).comp (Δ j j'))) X := by
    intro j
    refine HasFDerivAt.prodMk (π₂.comp (P j)).hasFDerivAt ?_
    refine HasFDerivAt.const_smul ?_ c
    refine HasFDerivAt.fun_sum fun j' hj' => ?_
    have h1 := (hK j j' hj').hasFDerivAt.comp X (Δ j j').hasFDerivAt
    simpa only [Function.comp_def, hΔ] using h1
  have hall := hasFDerivAt_pi.2 hcomp
  rw [hall.fderiv]
  simp [Δ, π₁, π₂, P]

theorem odeField_eq_sumField {N : ℕ} (s lam : ℝ) :
    odeField (d := d) (N := N) s lam = fun Z j =>
      ((Z j).2, (lam / N) • ∑ j' ∈ Finset.univ.filter (· ≠ j), rieszForce s ((Z j).1 - (Z j').1)) := rfl

theorem intField_eq_sumField {m n : ℕ} (s lam : ℝ) :
    intField (d := d) (m := m) (n := n) s lam = fun Z j =>
      ((Z j).2, (lam / (m * n : ℕ)) • ∑ j' ∈ Finset.univ.filter (fun j' => j' ≠ j ∧ grpOf j' = grpOf j),
        rieszForce s ((Z j).1 - (Z j').1)) := rfl

/-- First variation of the N-body field at a collision-free configuration. -/
theorem fderiv_odeField_apply {N : ℕ} (s lam : ℝ) {X : Config d N} (hX : NoCollision X)
    (U : Config d N) (j : Fin N) :
    fderiv ℝ (odeField s lam) X U j = ((U j).2, (lam / N) • ∑ j' ∈ Finset.univ.filter (· ≠ j),
      fderiv ℝ (rieszForce s) ((X j).1 - (X j').1) ((U j).1 - (U j').1)) := by
  rw [odeField_eq_sumField]
  refine fderiv_sumField_apply _ _ (fun j j' hj' => ?_) U j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
  exact (Failure.contDiffAt_rieszForce_top s (sub_ne_zero.2 (hX j j' (Ne.symm hj'))) (n := 1)).differentiableAt
    one_ne_zero

/-- First variation of the isolated-groups field at a configuration without internal collisions. -/
theorem fderiv_intField_apply {m n : ℕ} (s lam : ℝ) {G : Config d (m * n)} (hG : IntNoColl G)
    (V : Config d (m * n)) (j : Fin (m * n)) :
    fderiv ℝ (intField s lam) G V j = ((V j).2, (lam / (m * n : ℕ)) •
      ∑ j' ∈ Finset.univ.filter (fun j' => j' ≠ j ∧ grpOf j' = grpOf j),
        fderiv ℝ (rieszForce s) ((G j).1 - (G j').1) ((V j).1 - (V j').1)) := by
  rw [intField_eq_sumField]
  refine fderiv_sumField_apply _ _ (fun j j' hj' => ?_) V j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
  exact (Failure.contDiffAt_rieszForce_top s (sub_ne_zero.2 (hG j j' hj'.1 hj'.2)) (n := 1)).differentiableAt
    one_ne_zero

/-- `‖DK₀(y)ξ‖ ≤ 3 ‖y‖⁻² ‖ξ‖` (explicit constant, matching the `(s + 3)` of `Mint` at `s = 0`). -/
theorem norm_fderiv_kZero_apply_le {y : Pos d} (hy : y ≠ 0) (ξ : Pos d) :
    ‖fderiv ℝ (rieszForce (d := d) 0) y ξ‖ ≤ 3 * (‖y‖ ^ 2)⁻¹ * ‖ξ‖ := by
  have hfun : rieszForce (d := d) 0 = kZero := funext rieszForce_zero_eq
  obtain ⟨L, hL, hLξ⟩ := hasFDerivAt_kZero hy
  rw [hfun, hL.fderiv, hLξ]
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  unfold dkZero
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, abs_div,
    abs_mul, abs_two, abs_of_pos (by positivity : (0 : ℝ) < (‖y‖ ^ 2) ^ 2)]
  have hcs : |⟪y, ξ⟫| ≤ ‖y‖ * ‖ξ‖ := abs_real_inner_le_norm y ξ
  have h2 : 2 * |⟪y, ξ⟫| / (‖y‖ ^ 2) ^ 2 * ‖y‖ ≤ 2 * (‖y‖ ^ 2)⁻¹ * ‖ξ‖ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : 2 * (‖y‖ ^ 2)⁻¹ * ‖ξ‖ * (‖y‖ ^ 2) ^ 2 = 2 * ‖ξ‖ * ‖y‖ ^ 2 := by field_simp
    rw [this]
    nlinarith [norm_nonneg ξ]
  linarith

/-- `Mint` at `s = 0`. -/
theorem Mint_zero_eq (lam : ℝ) (m N : ℕ) {r : ℝ} (hr : 0 < r) :
    Mint 0 lam m N r = lam / N * m * 6 * ((r / 2) ^ 2)⁻¹ := by
  unfold Mint
  rw [show -((0 : ℝ) + 2) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
  ring

theorem sum_ne_split {m n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin (m * n) → M) (j : Fin (m * n)) :
    ∑ j' ∈ Finset.univ.filter (· ≠ j), f j' =
      ∑ j' ∈ Finset.univ.filter (fun j' => j' ≠ j ∧ grpOf j' = grpOf j), f j' +
        ∑ j' ∈ Finset.univ.filter (fun j' => grpOf j' ≠ grpOf j), f j' := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (· ≠ j))
    (fun j' => grpOf j' = grpOf j), Finset.filter_filter, Finset.filter_filter]
  congr 1
  refine Finset.sum_congr (Finset.filter_congr fun j' _ => ?_) fun _ _ => rfl
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h; exact ⟨fun hj => h (by rw [hj]), h⟩

/-- Internal part of the first variation of the force on particle `j`. -/
@[expose] def intVar {m n : ℕ} (s : ℝ) (X U : Config d (m * n)) (j : Fin (m * n)) : Pos d :=
  ∑ j' ∈ Finset.univ.filter (fun j' => j' ≠ j ∧ grpOf j' = grpOf j),
    fderiv ℝ (rieszForce s) ((X j).1 - (X j').1) ((U j).1 - (U j').1)

/-- External part of the first variation of the force on particle `j`. -/
@[expose] def extVar {m n : ℕ} (s : ℝ) (X U : Config d (m * n)) (j : Fin (m * n)) : Pos d :=
  ∑ j' ∈ Finset.univ.filter (fun j' => grpOf j' ≠ grpOf j),
    fderiv ℝ (rieszForce s) ((X j).1 - (X j').1) ((U j).1 - (U j').1)

theorem fderiv_odeField_eq_var {m n : ℕ} (s lam : ℝ) {X : Config d (m * n)} (hX : NoCollision X)
    (U : Config d (m * n)) (j : Fin (m * n)) :
    fderiv ℝ (odeField s lam) X U j =
      ((U j).2, (lam / (m * n : ℕ)) • (intVar s X U j + extVar s X U j)) := by
  rw [fderiv_odeField_apply s lam hX U j, sum_ne_split]
  rfl

theorem fderiv_intField_eq_var {m n : ℕ} (s lam : ℝ) {G : Config d (m * n)} (hG : IntNoColl G)
    (V : Config d (m * n)) (j : Fin (m * n)) :
    fderiv ℝ (intField s lam) G V j = ((V j).2, (lam / (m * n : ℕ)) • intVar s G V j) :=
  fderiv_intField_apply s lam hG V j

/-- The internal linear term: `c ‖Σ_int DK₀(x_jj')(u_j − u_j')‖ ≤ Mint · max_a ‖u_a‖` when the members of the
group stay `ρ/2` apart. -/
theorem norm_intVar_le {m n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (X U : Config d (m * n)) (j : Fin (m * n))
    {r E : ℝ} (hr : 0 < r) (hE0 : 0 ≤ E)
    (hX : ∀ j', j' ≠ j → grpOf j' = grpOf j → r / 2 ≤ ‖(X j).1 - (X j').1‖)
    (hU : ∀ j', j' ≠ j → grpOf j' = grpOf j → ‖(U j).1 - (U j').1‖ ≤ 2 * E) :
    ‖(lam / (m * n : ℕ)) • intVar 0 X U j‖ ≤ Mint 0 lam m (m * n) r * E := by
  have hc : 0 ≤ lam / (m * n : ℕ) := by positivity
  have hr2 : 0 < r / 2 := by linarith
  have hterm : ∀ j' ∈ Finset.univ.filter (fun j' => j' ≠ j ∧ grpOf j' = grpOf j),
      ‖fderiv ℝ (rieszForce (d := d) 0) ((X j).1 - (X j').1) ((U j).1 - (U j').1)‖ ≤
        3 * ((r / 2) ^ 2)⁻¹ * (2 * E) := by
    intro j' hj'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
    have hy := hX j' hj'.1 hj'.2
    have hy0 : (X j).1 - (X j').1 ≠ 0 := norm_pos_iff.1 (hr2.trans_le hy)
    refine (norm_fderiv_kZero_apply_le hy0 _).trans ?_
    have h1 : (‖(X j).1 - (X j').1‖ ^ 2)⁻¹ ≤ ((r / 2) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ hr2.le hy 2)
    have h2 := hU j' hj'.1 hj'.2
    have : 0 ≤ (‖(X j).1 - (X j').1‖ ^ 2)⁻¹ := by positivity
    calc 3 * (‖(X j).1 - (X j').1‖ ^ 2)⁻¹ * ‖(U j).1 - (U j').1‖
        ≤ 3 * ((r / 2) ^ 2)⁻¹ * ‖(U j).1 - (U j').1‖ := by gcongr
      _ ≤ 3 * ((r / 2) ^ 2)⁻¹ * (2 * E) := by gcongr
  have hE : 0 ≤ 3 * ((r / 2) ^ 2)⁻¹ * (2 * E) := by positivity
  rw [norm_smul, Real.norm_of_nonneg hc, intVar, Mint_zero_eq lam m (m * n) hr]
  calc lam / (m * n : ℕ) * ‖∑ j' ∈ Finset.univ.filter (fun j' => j' ≠ j ∧ grpOf j' = grpOf j),
        fderiv ℝ (rieszForce (d := d) 0) ((X j).1 - (X j').1) ((U j).1 - (U j').1)‖
      ≤ lam / (m * n : ℕ) * ∑ j' ∈ Finset.univ.filter (fun j' => j' ≠ j ∧ grpOf j' = grpOf j),
          3 * ((r / 2) ^ 2)⁻¹ * (2 * E) := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ ≤ lam / (m * n : ℕ) * (m * (3 * ((r / 2) ^ 2)⁻¹ * (2 * E))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast card_grp_le j
    _ = lam / ((m * n : ℕ) : ℝ) * m * 6 * ((r / 2) ^ 2)⁻¹ * E := by ring

/-- `intVar X ξ − intVar G ζ = intVar X (ξ − ζ) + Σ_int (DK(X_jj') − DK(G_jj'))(ζ_j − ζ_j')` (source l.6546). -/
theorem intVar_sub_eq {m n : ℕ} (s : ℝ) (X G ξ ζ : Config d (m * n)) (j : Fin (m * n)) :
    intVar s X ξ j - intVar s G ζ j = intVar s X (ξ - ζ) j +
      ∑ j' ∈ Finset.univ.filter (fun j' => j' ≠ j ∧ grpOf j' = grpOf j),
        (fderiv ℝ (rieszForce s) ((X j).1 - (X j').1) - fderiv ℝ (rieszForce s) ((G j).1 - (G j').1))
          ((ζ j).1 - (ζ j').1) := by
  unfold intVar
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j' _ => ?_
  simp only [Pi.sub_apply, Prod.fst_sub, sub_apply, map_sub]
  abel

/-- **Fiv5b-3b (E1 comparison, l.6573-6581), group by group.** First variations `ξ` of the exact motion `x` and
`ζ` of the isolated motion `g`, with equal initial data. `A₁` bounds the internal cancellation term (consumer: C2),
`L` is the external row constant (C3), `Z₁` bounds the isolated position variations. Barrier coefficient
`Mint 0 lam m N (ρ i t)` with the consumer's OrbitPkg `ρ, τ₀, K` (C1). -/
theorem var1_bound {m n : ℕ} {lam T A₁ L Z₁ K ρmin : ℝ} (hlam : 0 < lam) (hA₁ : 0 ≤ A₁) (hL : 0 ≤ L)
    (hZ₁ : 0 ≤ Z₁) (hK : 0 ≤ K) {τ₀ : Fin n → ℝ} (hτ₀ : ∀ i, 0 < τ₀ i) (hρmin : 0 < ρmin)
    {x g ξ ζ : ℝ → Config d (m * n)} (hξ0 : ξ 0 = ζ 0)
    (hxNC : ∀ t ∈ Icc 0 T, NoCollision (x t)) (hgNC : ∀ t ∈ Icc 0 T, IntNoColl (g t))
    (hξ : ∀ t ∈ Icc 0 T, HasDerivWithinAt ξ (fderiv ℝ (odeField 0 lam) (x t) (ξ t)) (Icc 0 T) t)
    (hζ : ∀ t ∈ Icc 0 T, HasDerivWithinAt ζ (fderiv ℝ (intField 0 lam) (g t) (ζ t)) (Icc 0 T) t)
    {ρ : Fin n → ℝ → ℝ} (hρ : ∀ i, ∀ t ∈ Icc 0 T, ρmin ≤ ρ i t)
    (hsx : ∀ t ∈ Icc 0 T, ∀ j j', j' ≠ j → grpOf j' = grpOf j →
      ρ (grpOf j) t / 2 ≤ ‖(x t j).1 - (x t j').1‖)
    (hMt : ∀ i, ∀ t ∈ Icc 0 T, t ^ 2 * Mint 0 lam m (m * n) (ρ i t) ≤
      1 / 4 + K * t ^ 2 * τ₀ i ^ 2 / (τ₀ i ^ 2 + t ^ 2) ^ 2)
    (hLT : L * T ^ 2 * Real.exp (K / 2) ≤ 1 / 4)
    (hint : ∀ t ∈ Icc 0 T, ∀ j, ‖(lam / (m * n : ℕ)) •
      ∑ j' ∈ Finset.univ.filter (fun j' => j' ≠ j ∧ grpOf j' = grpOf j),
        (fderiv ℝ (rieszForce 0) ((x t j).1 - (x t j').1) - fderiv ℝ (rieszForce 0) ((g t j).1 - (g t j').1))
          ((ζ t j).1 - (ζ t j').1)‖ ≤ A₁)
    (hext : ∀ t ∈ Icc 0 T, ∀ j,
      ‖(lam / (m * n : ℕ)) • extVar 0 (x t) (ξ t) j‖ ≤ L * ⨆ k, ‖(ξ t k).1‖)
    (hζb : ∀ t ∈ Icc 0 T, ∀ k, ‖(ζ t k).1‖ ≤ Z₁) :
    ∀ t ∈ Icc 0 T, ∀ j, ‖(ξ t j).1 - (ζ t j).1‖ ≤ 2 * (A₁ + L * Z₁) * Real.exp (K / 2) * t ^ 2 ∧
      ‖(ξ t j).2 - (ζ t j).2‖ ≤ 2 * (A₁ + L * Z₁) * Real.exp (K / 2) * t := by
  set c : ℝ := lam / (m * n : ℕ) with hcdef
  have hc : 0 ≤ c := by positivity
  set F : Fin m × Fin n → Fin (m * n) := fun p => finProdFinEquiv p
  set e : Fin n → ℝ → (Fin m → Pos d) := fun i t a => (ξ t (F (a, i))).1 - (ζ t (F (a, i))).1
  set ε : Fin n → ℝ → (Fin m → Pos d) := fun i t a => (ξ t (F (a, i))).2 - (ζ t (F (a, i))).2
  set ε' : Fin n → ℝ → (Fin m → Pos d) := fun i t a =>
    c • (intVar 0 (x t) (ξ t) (F (a, i)) + extVar 0 (x t) (ξ t) (F (a, i))) -
      c • intVar 0 (g t) (ζ t) (F (a, i))
  have hD : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => ξ t - ζ t)
      (fderiv ℝ (odeField 0 lam) (x t) (ξ t) - fderiv ℝ (intField 0 lam) (g t) (ζ t)) (Icc 0 T) t :=
    fun t ht => (hξ t ht).sub (hζ t ht)
  have he : ∀ i, ∀ t ∈ Icc 0 T, HasDerivWithinAt (e i) (ε i t) (Icc 0 T) t := by
    intro i t ht
    have := (hasDerivWithinAt_grp (hD t ht) i).1
    convert this using 1
    funext a
    simp only [ε, F, Pi.sub_apply, Prod.fst_sub, fderiv_odeField_eq_var _ _ (hxNC t ht),
      fderiv_intField_eq_var _ _ (hgNC t ht)]
  have hε : ∀ i, ∀ t ∈ Icc 0 T, HasDerivWithinAt (ε i) (ε' i t) (Icc 0 T) t := by
    intro i t ht
    have := (hasDerivWithinAt_grp (hD t ht) i).2
    convert this using 1
    funext a
    simp only [ε', F, Pi.sub_apply, Prod.snd_sub, fderiv_odeField_eq_var _ _ (hxNC t ht),
      fderiv_intField_eq_var _ _ (hgNC t ht), c]
  have he0 : ∀ i, e i 0 = 0 := fun i => by funext a; simp [e, hξ0]
  have hε0 : ∀ i, ε i 0 = 0 := fun i => by funext a; simp [ε, hξ0]
  have hρpos : ∀ i, ∀ t ∈ Icc 0 T, 0 < ρ i t := fun i t ht => hρmin.trans_le (hρ i t ht)
  have hej : ∀ t j, ‖(ξ t j).1 - (ζ t j).1‖ ≤ ‖e (grpOf j) t‖ := fun t j => by
    have := norm_le_pi_norm (e (grpOf j) t) (finProdFinEquiv.symm j).1
    simpa only [e, F, finProd_grpOf] using this
  have hεj : ∀ t j, ‖(ξ t j).2 - (ζ t j).2‖ ≤ ‖ε (grpOf j) t‖ := fun t j => by
    have := norm_le_pi_norm (ε (grpOf j) t) (finProdFinEquiv.symm j).1
    simpa only [ε, F, finProd_grpOf] using this
  have main := second_order_family (M := fun i t => Mint 0 lam m (m * n) (ρ i t))
    (Mmax := Mint 0 lam m (m * n) ρmin) (A := A₁ + L * Z₁) (L := L) (η := 1) (by positivity) hK hL
    hτ₀ one_pos he hε he0 hε0
    (fun i t ht => Mint_nonneg hlam.le _ _ (hρpos i t ht).le le_rfl)
    (fun i t ht => Mint_anti hlam.le le_rfl _ _ hρmin (hρ i t ht)) hMt hLT ?_
  · intro t ht j
    exact ⟨(hej t j).trans (main _ t ht).1, (hεj t j).trans (main _ t ht).2⟩
  intro t ht _ i R hR
  have htI : t ∈ Icc 0 T := Ico_subset_Icc_self ht
  have hρt := hρpos i t htI
  have hea : ∀ a, ‖e i t a‖ ≤ ‖e i t‖ := fun a => norm_le_pi_norm (e i t) a
  have hMn := Mint_nonneg hlam.le m (m * n) hρt.le (le_refl (0 : ℝ))
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) (hR i)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
  have hgj : grpOf (F (a, i)) = i := grpOf_apply a i
  have hrep : ∀ j', grpOf j' = grpOf (F (a, i)) →
      (ξ t j').1 - (ζ t j').1 = e i t (finProdFinEquiv.symm j').1 := fun j' hj' => by
    rw [hgj] at hj'
    simp only [e, F]
    rw [← grpOf_eq_iff hj']
  have hlin : ‖c • intVar 0 (x t) (ξ t - ζ t) (F (a, i))‖ ≤ Mint 0 lam m (m * n) (ρ i t) * ‖e i t‖ := by
    refine norm_intVar_le hlam.le (x t) (ξ t - ζ t) (F (a, i)) hρt (norm_nonneg _)
      (fun j' hj hg => by have := hsx t htI _ j' hj hg; rwa [hgj] at this) ?_
    intro j' hj' hg'
    simp only [Pi.sub_apply, Prod.fst_sub]
    rw [hrep j' hg', show (ξ t (F (a, i))).1 - (ζ t (F (a, i))).1 = e i t a from rfl]
    have := norm_sub_le (e i t a) (e i t (finProdFinEquiv.symm j').1)
    linarith [hea a, hea (finProdFinEquiv.symm j').1]
  have hsup : (⨆ k, ‖(ξ t k).1‖) ≤ Z₁ + R := by
    refine Real.iSup_le (fun k => ?_) (by positivity)
    have : (ξ t k).1 = (ζ t k).1 + ((ξ t k).1 - (ζ t k).1) := by abel
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add (hζb t htI k) ((hej t k).trans (hR _)))
  have hsplit : ε' i t a = c • intVar 0 (x t) (ξ t - ζ t) (F (a, i)) +
      c • ∑ j' ∈ Finset.univ.filter (fun j' => j' ≠ F (a, i) ∧ grpOf j' = grpOf (F (a, i))),
        (fderiv ℝ (rieszForce 0) ((x t (F (a, i))).1 - (x t j').1) -
          fderiv ℝ (rieszForce 0) ((g t (F (a, i))).1 - (g t j').1))
          ((ζ t (F (a, i))).1 - (ζ t j').1) + c • extVar 0 (x t) (ξ t) (F (a, i)) := by
    have h := congrArg (c • ·) (intVar_sub_eq 0 (x t) (g t) (ξ t) (ζ t) (F (a, i)))
    simp only [smul_add, smul_sub] at h
    simp only [ε', smul_add]
    rw [← h]
    abel
  rw [hsplit]
  calc _ ≤ ‖c • intVar 0 (x t) (ξ t - ζ t) (F (a, i))‖ +
        ‖c • ∑ j' ∈ Finset.univ.filter (fun j' => j' ≠ F (a, i) ∧ grpOf j' = grpOf (F (a, i))),
          (fderiv ℝ (rieszForce 0) ((x t (F (a, i))).1 - (x t j').1) -
            fderiv ℝ (rieszForce 0) ((g t (F (a, i))).1 - (g t j').1))
            ((ζ t (F (a, i))).1 - (ζ t j').1)‖ + ‖c • extVar 0 (x t) (ξ t) (F (a, i))‖ :=
        norm_add₃_le
    _ ≤ Mint 0 lam m (m * n) (ρ i t) * ‖e i t‖ + A₁ + L * (Z₁ + R) :=
        add_le_add (add_le_add hlin (hint t htI _))
          ((hext t htI _).trans (mul_le_mul_of_nonneg_left hsup hL))
    _ = A₁ + L * Z₁ + Mint 0 lam m (m * n) (ρ i t) * ‖e i t‖ + L * R := by ring

end KineticRiesz.Impl.LaneG.FailEnt
