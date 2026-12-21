module

public import KineticRiesz.LaneG.PerturbIface
public import KineticRiesz.LaneG.PerturbForce
public import KineticRiesz.LaneG.PerturbBarrier
public import KineticRiesz.Frozen.Shared.odeField
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# lem:perturb provider, piece P5: the error equation and eq:motion for one sample

Consumer: `lem_perturb` (l.6238-6312). For a solution `x` of eq:ode and a reference `ĝ` solving the
group-internal equations (e.g. `grpConfig C P w`), the errors `e = x - ĝ` obey
`e'' = (λ/N)(int(x) - int(ĝ)) + (λ/N) ext(x)`; the comparison P4 gives eq:motion and the Lipschitz
bound. Time reversal gives `t ≤ 0`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Perturb

open Set Filter Topology

theorem grpOf_apply {m n : ℕ} (a : Fin m) (i : Fin n) :
    grpOf (finProdFinEquiv (a, i) : Fin (m * n)) = i := by
  simp [grpOf]

/-- Internal force on particle `j`: the members of its own group. -/
@[expose] def intForce {d m n : ℕ} (s : ℝ) (X : Config d (m * n)) (j : Fin (m * n)) : Pos d :=
  ∑ j' ∈ Finset.univ.filter (fun j' => j' ≠ j ∧ grpOf j' = grpOf j),
    rieszForce s ((X j).1 - (X j').1)

/-- The field of the isolated groups (all groups decoupled). -/
@[expose] def intField {d m n : ℕ} (s lam : ℝ) (Z : Config d (m * n)) : Config d (m * n) :=
  fun j => ((Z j).2, (lam / (m * n : ℕ)) • intForce s Z j)

theorem odeField_fst {d N : ℕ} (s lam : ℝ) (X : Config d N) (j : Fin N) :
    (odeField s lam X j).1 = (X j).2 := by
  simp [odeField, pairField]

theorem odeField_snd {d m n : ℕ} (s lam : ℝ) (X : Config d (m * n)) (j : Fin (m * n)) :
    (odeField s lam X j).2 = (lam / (m * n : ℕ)) • (intForce s X j + extForce s X j) := by
  simp only [odeField, pairField, intForce, extForce]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (· ≠ j))
    (fun j' => grpOf j' = grpOf j), Finset.filter_filter, Finset.filter_filter]
  congr 1
  refine Finset.sum_congr (Finset.filter_congr fun j' _ => ?_) fun _ _ => rfl
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h; exact ⟨fun hj => h (by rw [hj]), h⟩

theorem card_grp_le {m n : ℕ} (j : Fin (m * n)) :
    (Finset.univ.filter (fun j' => j' ≠ j ∧ grpOf j' = grpOf j)).card ≤ m := by
  calc _ ≤ (Finset.univ : Finset (Fin m)).card :=
        Finset.card_le_card_of_injOn (fun j' => (finProdFinEquiv.symm j').1)
          (fun _ _ => by simp) (by
            intro a ha b hb hab
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at ha hb
            apply finProdFinEquiv.symm.injective
            exact Prod.ext hab (by simpa [grpOf] using ha.2.trans hb.2.symm))
    _ = m := by simp

theorem rieszForce_sub_le_min {d : ℕ} {s : ℝ} (hs : 0 ≤ s) {x y : Pos d} {r : ℝ} (hr : 0 < r)
    (hx : r ≤ ‖x‖) (hy : r ≤ ‖y‖) :
    ‖rieszForce s x - rieszForce s y‖ ≤ (s + 3) * ‖x - y‖ * r ^ (-(s + 2)) := by
  have hx0 : x ≠ 0 := norm_pos_iff.1 (hr.trans_le hx)
  have hy0 : y ≠ 0 := norm_pos_iff.1 (hr.trans_le hy)
  rcases le_total ‖x‖ ‖y‖ with h | h
  · rw [norm_sub_rev, norm_sub_rev x y]
    refine (rieszForce_sub_le_of_le hs hx0 h).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (z := -(s + 2)) hr hx (by linarith)) (by positivity)
  · refine (rieszForce_sub_le_of_le hs hy0 h).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (z := -(s + 2)) hr hy (by linarith)) (by positivity)

theorem intForce_sub_le {d m n : ℕ} {s : ℝ} (hs : 0 ≤ s) (X Y : Config d (m * n)) (j : Fin (m * n))
    {r E : ℝ} (hr : 0 < r) (hE : 0 ≤ E)
    (hX : ∀ j', j' ≠ j → grpOf j' = grpOf j → r ≤ ‖(X j).1 - (X j').1‖)
    (hY : ∀ j', j' ≠ j → grpOf j' = grpOf j → r ≤ ‖(Y j).1 - (Y j').1‖)
    (hXY : ∀ j', j' ≠ j → grpOf j' = grpOf j →
      ‖((X j).1 - (X j').1) - ((Y j).1 - (Y j').1)‖ ≤ 2 * E) :
    ‖intForce s X j - intForce s Y j‖ ≤ m * ((s + 3) * (2 * E) * r ^ (-(s + 2))) := by
  unfold intForce
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : 0 ≤ (s + 3) * (2 * E) * r ^ (-(s + 2)) := by
    have := Real.rpow_nonneg hr.le (-(s + 2)); positivity
  calc _ ≤ ∑ j' ∈ Finset.univ.filter (fun j' => j' ≠ j ∧ grpOf j' = grpOf j),
        (s + 3) * (2 * E) * r ^ (-(s + 2)) := by
        refine Finset.sum_le_sum fun j' hj' => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
        refine (rieszForce_sub_le_min hs hr (hX j' hj'.1 hj'.2) (hY j' hj'.1 hj'.2)).trans ?_
        have := Real.rpow_nonneg hr.le (-(s + 2))
        gcongr
        exact hXY j' hj'.1 hj'.2
    _ ≤ m * ((s + 3) * (2 * E) * r ^ (-(s + 2))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast card_grp_le j

/-- Coefficient `M(t)` of the internal linearization for minimal internal distance `ρ`. -/
@[expose] def Mint (s lam : ℝ) (m N : ℕ) (ρ : ℝ) : ℝ :=
  lam / N * m * (2 * (s + 3)) * (ρ / 2) ^ (-(s + 2))

theorem Mint_nonneg {s lam : ℝ} (hlam : 0 ≤ lam) (m N : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hs : 0 ≤ s) :
    0 ≤ Mint s lam m N ρ := by
  unfold Mint
  have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ ρ / 2) (-(s + 2))
  positivity

theorem Mint_anti {s lam : ℝ} (hlam : 0 ≤ lam) (hs : 0 ≤ s) (m N : ℕ) {ρ₁ ρ₂ : ℝ} (h1 : 0 < ρ₁)
    (h12 : ρ₁ ≤ ρ₂) : Mint s lam m N ρ₂ ≤ Mint s lam m N ρ₁ := by
  unfold Mint
  have : (ρ₂ / 2) ^ (-(s + 2)) ≤ (ρ₁ / 2) ^ (-(s + 2)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  gcongr

theorem hasDerivWithinAt_pos {d N : ℕ} {f : ℝ → Config d N} {f' : Config d N} {S : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt f f' S t) :
    HasDerivWithinAt (fun t => fun j => (f t j).1) (fun j => (f' j).1) S t := by
  rw [hasDerivWithinAt_pi] at h ⊢
  exact fun j => (h j).fst

theorem hasDerivWithinAt_vel {d N : ℕ} {f : ℝ → Config d N} {f' : Config d N} {S : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt f f' S t) :
    HasDerivWithinAt (fun t => fun j => (f t j).2) (fun j => (f' j).2) S t := by
  rw [hasDerivWithinAt_pi] at h ⊢
  exact fun j => (h j).snd

theorem finProd_grpOf {m n : ℕ} (j : Fin (m * n)) :
    finProdFinEquiv ((finProdFinEquiv.symm j).1, grpOf j) = j := by
  simp only [grpOf, Prod.mk.eta, Equiv.apply_symm_apply]

theorem grpOf_eq_iff {m n : ℕ} {j' : Fin (m * n)} {i : Fin n} (h : grpOf j' = i) :
    j' = finProdFinEquiv ((finProdFinEquiv.symm j').1, i) := by
  rw [← h, finProd_grpOf]

theorem hasDerivWithinAt_grp {d m n : ℕ} {f : ℝ → Config d (m * n)} {f' : Config d (m * n)}
    {S : Set ℝ} {t : ℝ} (h : HasDerivWithinAt f f' S t) (i : Fin n) :
    HasDerivWithinAt (fun t => fun a : Fin m => (f t (finProdFinEquiv (a, i))).1)
        (fun a => (f' (finProdFinEquiv (a, i))).1) S t ∧
      HasDerivWithinAt (fun t => fun a : Fin m => (f t (finProdFinEquiv (a, i))).2)
        (fun a => (f' (finProdFinEquiv (a, i))).2) S t := by
  rw [hasDerivWithinAt_pi] at h
  exact ⟨hasDerivWithinAt_pi.2 fun a => (h _).fst, hasDerivWithinAt_pi.2 fun a => (h _).snd⟩

/-- **P5a (eq:motion on `[0,T]`), group by group.** Errors of any solution against an internal
reference; `ρ i` bounds the internal distances of group `i`, `τ₀ i` is its time scale. -/
theorem motion_bound {d m n : ℕ} {s lam T A K η ρmin Rext : ℝ} (hs : 0 ≤ s) (hlam : 0 < lam)
    (hA : 0 ≤ A) (hK : 0 ≤ K) {τ₀ : Fin n → ℝ} (hτ₀ : ∀ i, 0 < τ₀ i) (hη : 0 < η)
    (hρmin : 0 < ρmin)
    {x g : ℝ → Config d (m * n)} (hx0 : x 0 = g 0)
    (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (odeField s lam (x t)) (Icc 0 T) t)
    (hg : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (intField s lam (g t)) (Icc 0 T) t)
    {ρ : Fin n → ℝ → ℝ} (hρ : ∀ i, ∀ t ∈ Icc 0 T, ρmin ≤ ρ i t)
    (hρint : ∀ t ∈ Icc 0 T, ∀ j j', j' ≠ j → grpOf j' = grpOf j →
      ρ (grpOf j) t ≤ ‖(g t j).1 - (g t j').1‖)
    (hMt : ∀ i, ∀ t ∈ Icc 0 T, t ^ 2 * Mint s lam m (m * n) (ρ i t) ≤
      1 / 4 + K * t ^ 2 * τ₀ i ^ 2 / (τ₀ i ^ 2 + t ^ 2) ^ 2)
    (hsmall : ∀ i, ∀ t ∈ Icc 0 T, 2 * A * Real.exp (K / 2) * t ^ 2 + η ≤ ρ i t / 4)
    (hsmallR : ∀ t ∈ Icc 0 T, 2 * A * Real.exp (K / 2) * t ^ 2 + η ≤ Rext)
    (hext : ∀ t ∈ Icc 0 T, (∀ j, ‖(x t j).1 - (g t j).1‖ ≤ Rext) →
      ∀ j, ‖(lam / (m * n : ℕ)) • extForce s (x t) j‖ ≤ A) :
    ∀ t ∈ Icc 0 T, ∀ j, ‖(x t j).1 - (g t j).1‖ ≤ 2 * A * Real.exp (K / 2) * t ^ 2 ∧
      ‖(x t j).2 - (g t j).2‖ ≤ 2 * A * Real.exp (K / 2) * t := by
  set c : ℝ := lam / (m * n : ℕ)
  have hc : 0 ≤ c := by positivity
  set F : Fin m × Fin n → Fin (m * n) := fun p => finProdFinEquiv p
  set e : Fin n → ℝ → (Fin m → Pos d) := fun i t a => (x t (F (a, i))).1 - (g t (F (a, i))).1
  set ε : Fin n → ℝ → (Fin m → Pos d) := fun i t a => (x t (F (a, i))).2 - (g t (F (a, i))).2
  set ε' : Fin n → ℝ → (Fin m → Pos d) := fun i t a =>
    c • (intForce s (x t) (F (a, i)) - intForce s (g t) (F (a, i))) + c • extForce s (x t) (F (a, i))
  have hD : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => x t - g t)
      (odeField s lam (x t) - intField s lam (g t)) (Icc 0 T) t := fun t ht => (hx t ht).sub (hg t ht)
  have he : ∀ i, ∀ t ∈ Icc 0 T, HasDerivWithinAt (e i) (ε i t) (Icc 0 T) t := by
    intro i t ht
    have := (hasDerivWithinAt_grp (hD t ht) i).1
    convert this using 1
    funext a
    simp [ε, F, odeField_fst, intField]
  have hε : ∀ i, ∀ t ∈ Icc 0 T, HasDerivWithinAt (ε i) (ε' i t) (Icc 0 T) t := by
    intro i t ht
    have := (hasDerivWithinAt_grp (hD t ht) i).2
    convert this using 1
    funext a
    simp only [ε', F, Pi.sub_apply, Prod.snd_sub, odeField_snd, intField, c]
    rw [smul_add, smul_sub]; abel
  have he0 : ∀ i, e i 0 = 0 := fun i => by funext a; simp [e, F, hx0]
  have hε0 : ∀ i, ε i 0 = 0 := fun i => by funext a; simp [ε, F, hx0]
  have hρpos : ∀ i, ∀ t ∈ Icc 0 T, 0 < ρ i t := fun i t ht => hρmin.trans_le (hρ i t ht)
  have hej : ∀ t j, ‖(x t j).1 - (g t j).1‖ ≤ ‖e (grpOf j) t‖ := fun t j => by
    have := norm_le_pi_norm (e (grpOf j) t) (finProdFinEquiv.symm j).1
    simpa only [e, F, finProd_grpOf] using this
  have hεj : ∀ t j, ‖(x t j).2 - (g t j).2‖ ≤ ‖ε (grpOf j) t‖ := fun t j => by
    have := norm_le_pi_norm (ε (grpOf j) t) (finProdFinEquiv.symm j).1
    simpa only [ε, F, finProd_grpOf] using this
  have main := second_order_family (M := fun i t => Mint s lam m (m * n) (ρ i t))
    (Mmax := Mint s lam m (m * n) ρmin) (L := 0) hA hK le_rfl hτ₀ hη he hε he0 hε0
    (fun i t ht => Mint_nonneg hlam.le _ _ (hρpos i t ht).le hs)
    (fun i t ht => Mint_anti hlam.le hs _ _ hρmin (hρ i t ht)) hMt (by simp) ?_
  · intro t ht j
    exact ⟨(hej t j).trans (main _ t ht).1, (hεj t j).trans (main _ t ht).2⟩
  intro t ht hle i R _
  have htI : t ∈ Icc 0 T := Ico_subset_Icc_self ht
  have hEρ : ‖e i t‖ ≤ ρ i t / 4 := (hle i).trans (hsmall i t htI)
  have hρt := hρpos i t htI
  have hea : ∀ a, ‖e i t a‖ ≤ ‖e i t‖ := fun a => norm_le_pi_norm (e i t) a
  have hMn := Mint_nonneg hlam.le m (m * n) hρt.le hs
  rw [zero_mul, add_zero]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
  have hextj := hext t htI (fun j => (hej t j).trans ((hle _).trans (hsmallR t htI))) (F (a, i))
  have hgj : grpOf (F (a, i)) = i := grpOf_apply a i
  have hint : ‖intForce s (x t) (F (a, i)) - intForce s (g t) (F (a, i))‖ ≤
      m * ((s + 3) * (2 * ‖e i t‖) * (ρ i t / 2) ^ (-(s + 2))) := by
    have hdiff : ∀ j', j' ≠ F (a, i) → grpOf j' = grpOf (F (a, i)) →
        ‖e i t a - e i t (finProdFinEquiv.symm j').1‖ ≤ 2 * ‖e i t‖ := fun j' _ _ => by
      have := norm_sub_le (e i t a) (e i t (finProdFinEquiv.symm j').1)
      linarith [hea a, hea (finProdFinEquiv.symm j').1]
    have hrep : ∀ j', grpOf j' = grpOf (F (a, i)) →
        (x t j').1 - (g t j').1 = e i t (finProdFinEquiv.symm j').1 := fun j' hj' => by
      rw [hgj] at hj'
      simp only [e, F]
      rw [← grpOf_eq_iff hj']
    refine intForce_sub_le hs (x t) (g t) _ (by linarith) (norm_nonneg _) ?_ ?_ ?_
    · intro j' hj' hg'
      have h1 := hρint t htI _ j' hj' hg'
      rw [hgj] at h1
      have h2 := hdiff j' hj' hg'
      have : (x t (F (a, i))).1 - (x t j').1 =
          ((g t (F (a, i))).1 - (g t j').1) + (e i t a - e i t (finProdFinEquiv.symm j').1) := by
        rw [← hrep j' hg']; simp only [e]; abel
      rw [this]
      have := norm_sub_norm_le ((g t (F (a, i))).1 - (g t j').1)
        (-(e i t a - e i t (finProdFinEquiv.symm j').1))
      rw [sub_neg_eq_add, norm_neg] at this
      linarith
    · intro j' hj' hg'
      have := hρint t htI _ j' hj' hg'; rw [hgj] at this; linarith
    · intro j' hj' hg'
      have : (x t (F (a, i))).1 - (x t j').1 - ((g t (F (a, i))).1 - (g t j').1) =
          e i t a - e i t (finProdFinEquiv.symm j').1 := by
        rw [← hrep j' hg']; simp only [e]; abel
      rw [this]; exact hdiff j' hj' hg'
  calc ‖ε' i t a‖ ≤ ‖c • (intForce s (x t) (F (a, i)) - intForce s (g t) (F (a, i)))‖ +
        ‖c • extForce s (x t) (F (a, i))‖ := norm_add_le _ _
    _ ≤ Mint s lam m (m * n) (ρ i t) * ‖e i t‖ + A := by
        refine add_le_add ?_ hextj
        rw [norm_smul, Real.norm_of_nonneg hc]
        calc c * ‖intForce s (x t) (F (a, i)) - intForce s (g t) (F (a, i))‖
            ≤ c * (m * ((s + 3) * (2 * ‖e i t‖) * (ρ i t / 2) ^ (-(s + 2)))) := by gcongr
          _ = Mint s lam m (m * n) (ρ i t) * ‖e i t‖ := by simp only [Mint, c]; push_cast; ring
    _ = A + Mint s lam m (m * n) (ρ i t) * ‖e i t‖ := by ring

/-- Internal separation of a solution whose error is below `ρ/4` in each group. -/
theorem sep_of_err {d m n : ℕ} {x g : Config d (m * n)} {ρ : Fin n → ℝ} {E : ℝ}
    (hE : ∀ i, E ≤ ρ i / 4) (herr : ∀ j, ‖(x j).1 - (g j).1‖ ≤ E)
    (hρint : ∀ j j', j' ≠ j → grpOf j' = grpOf j → ρ (grpOf j) ≤ ‖(g j).1 - (g j').1‖) :
    ∀ j j', j' ≠ j → grpOf j' = grpOf j → ρ (grpOf j) / 2 ≤ ‖(x j).1 - (x j').1‖ := by
  intro j j' hj hg
  have h1 := hρint j j' hj hg
  have hE' := hE (grpOf j)
  have : (x j).1 - (x j').1 = ((g j).1 - (g j').1) + (((x j).1 - (g j).1) - ((x j').1 - (g j').1)) := by
    abel
  rw [this]
  have h3 := norm_sub_le ((x j).1 - (g j).1) ((x j').1 - (g j').1)
  have := norm_sub_norm_le ((g j).1 - (g j').1)
    (-(((x j).1 - (g j).1) - ((x j').1 - (g j').1)))
  rw [sub_neg_eq_add, norm_neg] at this
  linarith [herr j, herr j']

/-- **P5b (Lipschitz step, l.6300-6312), group by group.** Two solutions against references with
the same internal relative positions; `D₁` bounds the reference position differences. -/
theorem motion_lip {d m n : ℕ} {s lam T K Lc D₁ ρmin : ℝ} (hs : 0 ≤ s) (hlam : 0 < lam)
    (hK : 0 ≤ K) {τ₀ : Fin n → ℝ} (hτ₀ : ∀ i, 0 < τ₀ i) (hLc : 0 ≤ Lc) (hD₁ : 0 ≤ D₁)
    {x x' g g' : ℝ → Config d (m * n)} (hx0 : x 0 = g 0) (hx0' : x' 0 = g' 0)
    (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (odeField s lam (x t)) (Icc 0 T) t)
    (hx' : ∀ t ∈ Icc 0 T, HasDerivWithinAt x' (odeField s lam (x' t)) (Icc 0 T) t)
    (hg : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (intField s lam (g t)) (Icc 0 T) t)
    (hg' : ∀ t ∈ Icc 0 T, HasDerivWithinAt g' (intField s lam (g' t)) (Icc 0 T) t)
    (hsame : ∀ t ∈ Icc 0 T, ∀ j j', grpOf j' = grpOf j →
      (g t j).1 - (g t j').1 = (g' t j).1 - (g' t j').1)
    (hgD : ∀ t ∈ Icc 0 T, ∀ k, ‖(g t k).1 - (g' t k).1‖ ≤ D₁)
    {ρ : Fin n → ℝ → ℝ} (hρmin : 0 < ρmin) (hρ : ∀ i, ∀ t ∈ Icc 0 T, ρmin ≤ ρ i t)
    (hsx : ∀ t ∈ Icc 0 T, ∀ j j', j' ≠ j → grpOf j' = grpOf j →
      ρ (grpOf j) t / 2 ≤ ‖(x t j).1 - (x t j').1‖)
    (hsx' : ∀ t ∈ Icc 0 T, ∀ j j', j' ≠ j → grpOf j' = grpOf j →
      ρ (grpOf j) t / 2 ≤ ‖(x' t j).1 - (x' t j').1‖)
    (hMt : ∀ i, ∀ t ∈ Icc 0 T, t ^ 2 * Mint s lam m (m * n) (ρ i t) ≤
      1 / 4 + K * t ^ 2 * τ₀ i ^ 2 / (τ₀ i ^ 2 + t ^ 2) ^ 2)
    (hLT : Lc * T ^ 2 * Real.exp (K / 2) ≤ 1 / 4)
    (hext : ∀ t ∈ Icc 0 T, ∀ j, ‖(lam / (m * n : ℕ)) • (extForce s (x t) j - extForce s (x' t) j)‖ ≤
      Lc * ⨆ k, ‖(x t k).1 - (x' t k).1‖) :
    ∀ t ∈ Icc 0 T, ∀ j,
      ‖((x t j).1 - (g t j).1) - ((x' t j).1 - (g' t j).1)‖ ≤
        2 * (Lc * D₁) * Real.exp (K / 2) * t ^ 2 ∧
      ‖((x t j).2 - (g t j).2) - ((x' t j).2 - (g' t j).2)‖ ≤
        2 * (Lc * D₁) * Real.exp (K / 2) * t := by
  set c : ℝ := lam / (m * n : ℕ)
  have hc : 0 ≤ c := by positivity
  set F : Fin m × Fin n → Fin (m * n) := fun p => finProdFinEquiv p
  set Δ : ℝ → Fin (m * n) → Pos d := fun t j => ((x t j).1 - (g t j).1) - ((x' t j).1 - (g' t j).1)
  set e : Fin n → ℝ → (Fin m → Pos d) := fun i t a => Δ t (F (a, i))
  set ε : Fin n → ℝ → (Fin m → Pos d) := fun i t a =>
    ((x t (F (a, i))).2 - (g t (F (a, i))).2) - ((x' t (F (a, i))).2 - (g' t (F (a, i))).2)
  set ε' : Fin n → ℝ → (Fin m → Pos d) := fun i t a =>
    c • (intForce s (x t) (F (a, i)) - intForce s (x' t) (F (a, i))) +
      c • (extForce s (x t) (F (a, i)) - extForce s (x' t) (F (a, i)))
  have hD : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => (x t - g t) - (x' t - g' t))
      ((odeField s lam (x t) - intField s lam (g t)) - (odeField s lam (x' t) - intField s lam (g' t)))
      (Icc 0 T) t := fun t ht => ((hx t ht).sub (hg t ht)).sub ((hx' t ht).sub (hg' t ht))
  have hint_eq : ∀ t ∈ Icc 0 T, ∀ j, intForce s (g t) j = intForce s (g' t) j := by
    intro t ht j
    unfold intForce
    exact Finset.sum_congr rfl fun j' hj' => by
      rw [hsame t ht j j' (Finset.mem_filter.1 hj').2.2]
  have he : ∀ i, ∀ t ∈ Icc 0 T, HasDerivWithinAt (e i) (ε i t) (Icc 0 T) t := by
    intro i t ht
    have := (hasDerivWithinAt_grp (hD t ht) i).1
    convert this using 1
    funext a
    simp [ε, F, odeField_fst, intField]
  have hε : ∀ i, ∀ t ∈ Icc 0 T, HasDerivWithinAt (ε i) (ε' i t) (Icc 0 T) t := by
    intro i t ht
    have := (hasDerivWithinAt_grp (hD t ht) i).2
    convert this using 1
    funext a
    simp only [ε', F, Pi.sub_apply, Prod.snd_sub, odeField_snd, intField, c, hint_eq t ht]
    simp only [smul_add, smul_sub]; abel
  have he0 : ∀ i, e i 0 = 0 := fun i => by funext a; simp [e, F, Δ, hx0, hx0']
  have hε0 : ∀ i, ε i 0 = 0 := fun i => by funext a; simp [ε, F, hx0, hx0']
  have hρpos : ∀ i, ∀ t ∈ Icc 0 T, 0 < ρ i t := fun i t ht => hρmin.trans_le (hρ i t ht)
  have hej : ∀ t j, ‖Δ t j‖ ≤ ‖e (grpOf j) t‖ := fun t j => by
    have := norm_le_pi_norm (e (grpOf j) t) (finProdFinEquiv.symm j).1
    simpa only [e, F, finProd_grpOf] using this
  have hεj : ∀ t j, ‖((x t j).2 - (g t j).2) - ((x' t j).2 - (g' t j).2)‖ ≤ ‖ε (grpOf j) t‖ :=
    fun t j => by
      have := norm_le_pi_norm (ε (grpOf j) t) (finProdFinEquiv.symm j).1
      simpa only [ε, F, finProd_grpOf] using this
  have main := second_order_family (M := fun i t => Mint s lam m (m * n) (ρ i t))
    (Mmax := Mint s lam m (m * n) ρmin) (A := Lc * D₁) (L := Lc) (η := 1) (by positivity) hK hLc
    hτ₀ one_pos he hε he0 hε0
    (fun i t ht => Mint_nonneg hlam.le _ _ (hρpos i t ht).le hs)
    (fun i t ht => Mint_anti hlam.le hs _ _ hρmin (hρ i t ht)) hMt hLT ?_
  · intro t ht j
    exact ⟨(hej t j).trans (main _ t ht).1, (hεj t j).trans (main _ t ht).2⟩
  intro t ht _ i R hR
  have htI : t ∈ Icc 0 T := Ico_subset_Icc_self ht
  have hρt := hρpos i t htI
  have hea : ∀ a, ‖e i t a‖ ≤ ‖e i t‖ := fun a => norm_le_pi_norm (e i t) a
  have hMn := Mint_nonneg hlam.le m (m * n) hρt.le hs
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) (hR i)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
  have hgj : grpOf (F (a, i)) = i := grpOf_apply a i
  have hint : ‖intForce s (x t) (F (a, i)) - intForce s (x' t) (F (a, i))‖ ≤
      m * ((s + 3) * (2 * ‖e i t‖) * (ρ i t / 2) ^ (-(s + 2))) := by
    have hrep : ∀ j', grpOf j' = grpOf (F (a, i)) → Δ t j' = e i t (finProdFinEquiv.symm j').1 :=
      fun j' hj' => by
        rw [hgj] at hj'
        simp only [e, F]
        rw [← grpOf_eq_iff hj']
    refine intForce_sub_le hs (x t) (x' t) _ (by linarith) (norm_nonneg _)
      (fun j' hj hg => by have := hsx t htI _ j' hj hg; rwa [hgj] at this)
      (fun j' hj hg => by have := hsx' t htI _ j' hj hg; rwa [hgj] at this) ?_
    intro j' hj' hg'
    have hs1 := hsame t htI (F (a, i)) j' hg'
    have : (x t (F (a, i))).1 - (x t j').1 - ((x' t (F (a, i))).1 - (x' t j').1) =
        Δ t (F (a, i)) - Δ t j' := by
      calc _ = (Δ t (F (a, i)) - Δ t j') +
            (((g t (F (a, i))).1 - (g t j').1) - ((g' t (F (a, i))).1 - (g' t j').1)) := by
            simp only [Δ]; abel
        _ = Δ t (F (a, i)) - Δ t j' := by rw [hs1, sub_self, add_zero]
    rw [this, hrep j' hg']
    have := norm_sub_le (e i t a) (e i t (finProdFinEquiv.symm j').1)
    simp only [e] at this hea ⊢
    linarith [hea a, hea (finProdFinEquiv.symm j').1]
  have hsup : (⨆ k, ‖(x t k).1 - (x' t k).1‖) ≤ D₁ + R := by
    refine Real.iSup_le (fun k => ?_) (by positivity)
    have : (x t k).1 - (x' t k).1 = ((g t k).1 - (g' t k).1) + Δ t k := by simp only [Δ]; abel
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add (hgD t htI k) ((hej t k).trans (hR _)))
  calc ‖ε' i t a‖ ≤ ‖c • (intForce s (x t) (F (a, i)) - intForce s (x' t) (F (a, i)))‖ +
        ‖c • (extForce s (x t) (F (a, i)) - extForce s (x' t) (F (a, i)))‖ := norm_add_le _ _
    _ ≤ Mint s lam m (m * n) (ρ i t) * ‖e i t‖ + Lc * (D₁ + R) := by
        refine add_le_add ?_ ((hext t htI _).trans (mul_le_mul_of_nonneg_left hsup hLc))
        rw [norm_smul, Real.norm_of_nonneg hc]
        calc c * ‖intForce s (x t) (F (a, i)) - intForce s (x' t) (F (a, i))‖
            ≤ c * (m * ((s + 3) * (2 * ‖e i t‖) * (ρ i t / 2) ^ (-(s + 2)))) := by gcongr
          _ = Mint s lam m (m * n) (ρ i t) * ‖e i t‖ := by simp only [Mint, c]; push_cast; ring
    _ = Lc * D₁ + Mint s lam m (m * n) (ρ i t) * ‖e i t‖ + Lc * R := by ring

/-! ### Time reversal -/

/-- Velocity reversal. -/
@[expose] def revC {d N : ℕ} (Z : Config d N) : Config d N := fun j => ((Z j).1, -(Z j).2)

/-- `revC` as a continuous linear map. -/
@[expose] def revCLM (d N : ℕ) : Config d N →L[ℝ] Config d N :=
  ContinuousLinearMap.pi fun j =>
    ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).prod (-(ContinuousLinearMap.snd ℝ (Pos d) (Pos d)))).comp
      (ContinuousLinearMap.proj j)

theorem revCLM_apply {d N : ℕ} (Z : Config d N) : revCLM d N Z = revC Z := rfl

theorem odeField_revC {d N : ℕ} (s lam : ℝ) (Z : Config d N) :
    odeField s lam (revC Z) = revC (-(odeField s lam Z)) := by
  funext j; simp [odeField, pairField, revC]

theorem intField_revC {d m n : ℕ} (s lam : ℝ) (Z : Config d (m * n)) :
    intField s lam (revC Z) = revC (-(intField s lam Z)) := by
  funext j; simp [intField, intForce, revC]

/-- A solution on `[a, b]` (`0 ≤ b`) of a reversible field gives, reversed, a solution on `[0, -a]`. -/
theorem hasDerivWithinAt_rev {d N : ℕ} {F : Config d N → Config d N}
    (hF : ∀ Z, F (revC Z) = revC (-(F Z))) {a b : ℝ} (hb : 0 ≤ b) {x : ℝ → Config d N}
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (F (x t)) (Icc a b) t) :
    ∀ t ∈ Icc 0 (-a), HasDerivWithinAt (fun t => revC (x (-t))) (F (revC (x (-t)))) (Icc 0 (-a)) t := by
  intro t ht
  have hmaps : MapsTo (fun t : ℝ => -t) (Icc 0 (-a)) (Icc a b) :=
    fun u hu => ⟨by simp only; linarith [hu.2], by simp only; linarith [hu.1]⟩
  have hmt : -t ∈ Icc a b := hmaps ht
  have hneg : HasDerivWithinAt (fun t : ℝ => -t) (-1) (Icc 0 (-a)) t :=
    (hasDerivAt_neg t).hasDerivWithinAt
  have h1 : HasDerivWithinAt (fun t => x (-t)) ((-1 : ℝ) • F (x (-t))) (Icc 0 (-a)) t :=
    (hx (-t) hmt).scomp t hneg hmaps
  have h2 := (revCLM d N).hasFDerivAt.comp_hasDerivWithinAt t h1
  rw [hF]
  rw [revCLM_apply, neg_one_smul] at h2
  exact h2

end KineticRiesz.Impl.LaneG.Perturb
