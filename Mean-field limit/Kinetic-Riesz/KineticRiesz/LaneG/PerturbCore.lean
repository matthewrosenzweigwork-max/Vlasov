module

public import KineticRiesz.LaneG.PerturbMotion
public import KineticRiesz.LaneG.GroupOrbit
public import KineticRiesz.ODE.Continuation
public import KineticRiesz.Frozen.LaneG.GrpConfig
public import KineticRiesz.Frozen.LaneG.IsCFSolutionIcc

/-!
# lem:perturb provider, piece P5c: the deterministic core for one `n`

Consumer: `lem_perturb` (assembly). For one sample of centers and internal motions, with the
external bounds (P2) and the internal-orbit facts (P3) as explicit numerical inputs at this `n`:
eq:motion on `[a,b] ∋ 0` for every collision-free solution (both time directions), the Lipschitz
bound, existence on `[-T,T]` (continuation) and uniqueness.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Perturb

open Set Filter Topology KineticRiesz.LaneG

/-! ### The isolated-groups reference `grpConfig` -/

theorem sum_grp_eq {M : Type*} [AddCommMonoid M] {m n : ℕ} (f : Fin (m * n) → M) (a : Fin m)
    (i : Fin n) :
    ∑ j' ∈ Finset.univ.filter (fun j' : Fin (m * n) => j' ≠ finProdFinEquiv (a, i) ∧
        grpOf j' = grpOf (finProdFinEquiv (a, i) : Fin (m * n))), f j' =
      ∑ b ∈ Finset.univ.filter (· ≠ a), f (finProdFinEquiv (b, i)) := by
  symm
  refine Finset.sum_nbij' (fun b => finProdFinEquiv (b, i)) (fun j' => (finProdFinEquiv.symm j').1)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    refine ⟨fun h => hb ?_, by rw [grpOf_apply, grpOf_apply]⟩
    have := congrArg (fun j => (finProdFinEquiv.symm j).1) h
    simpa using this
  · intro j' hj'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, grpOf_apply] at hj' ⊢
    intro h
    apply hj'.1
    rw [← finProdFinEquiv.apply_symm_apply j', ← h]
    congr 1
    exact Prod.ext rfl hj'.2
  · intro b _; simp
  · intro j' hj'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, grpOf_apply] at hj'
    conv_rhs => rw [← finProdFinEquiv.apply_symm_apply j']
    congr 1
    exact Prod.ext rfl hj'.2.symm

theorem grpConfig_fst {d m n : ℕ} (C P : Fin n → Pos d) (w : Fin n → ℝ → Config d m) (t : ℝ)
    (a : Fin m) (i : Fin n) :
    (grpConfig C P w t (finProdFinEquiv (a, i))).1 = C i + t • P i + (w i t a).1 := by
  simp [grpConfig]

theorem grpConfig_snd {d m n : ℕ} (C P : Fin n → Pos d) (w : Fin n → ℝ → Config d m) (t : ℝ)
    (a : Fin m) (i : Fin n) :
    (grpConfig C P w t (finProdFinEquiv (a, i))).2 = P i + (w i t a).2 := by
  simp [grpConfig]

/-- The isolated motions solve the decoupled equations (l.6205-6206). -/
theorem grpConfig_hasDerivAt {d m n : ℕ} {s lam : ℝ} {C P : Fin n → Pos d}
    {w : Fin n → ℝ → Config d m} (hw : ∀ i, IsGroupOrbit s (lam / (m * n : ℕ)) (w i)) (t : ℝ) :
    HasDerivAt (grpConfig C P w) (intField s lam (grpConfig C P w t)) t := by
  rw [hasDerivAt_pi]
  intro j
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective j
  have hwi := (hasDerivAt_pi.1 ((hw i).2 t)) a
  have h1 : HasDerivAt (fun t : ℝ => C i + t • P i + (w i t a).1) (P i + (w i t a).2) t := by
    have := ((hasDerivAt_id t).smul_const (P i)).const_add (C i)
    simp only [id, one_smul] at this
    exact this.add hwi.fst
  have h2 : HasDerivAt (fun t : ℝ => P i + (w i t a).2)
      ((lam / (m * n : ℕ)) • ∑ b ∈ Finset.univ.filter (· ≠ a),
        rieszForce s ((w i t a).1 - (w i t b).1)) t := by
    have h2' : HasDerivAt (fun t => (w i t a).2)
        ((pairField (lam / (m * n : ℕ)) (rieszForce s) (w i t) a).2) t := hwi.snd
    exact h2'.const_add (P i)
  have h3 := h1.prodMk h2
  have hfun : (fun t => grpConfig C P w t (finProdFinEquiv (a, i))) =
      fun t => (C i + t • P i + (w i t a).1, P i + (w i t a).2) := by
    funext t; simp [grpConfig]
  rw [hfun]
  convert h3 using 1
  simp only [intField, intForce, grpConfig_snd]
  congr 2
  rw [sum_grp_eq]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [grpConfig_fst, grpConfig_fst]
  congr 1
  abel

/-! ### Separation and the a priori set -/

theorem extForce_revC {d m n : ℕ} (s : ℝ) (Z : Config d (m * n)) (j : Fin (m * n)) :
    extForce s (revC Z) j = extForce s Z j := by
  simp [extForce, revC]

/-- Distinct particles are `min r (2B)` apart, if each is within `B` of its center, centers of
distinct groups are `4B` apart and internal distances are at least `r`. -/
theorem sep_all {d m n : ℕ} {Z : Config d (m * n)} {Cc : Fin n → Pos d} {B r : ℝ}
    (hZ : ∀ j, ‖(Z j).1 - Cc (grpOf j)‖ ≤ B)
    (hint : ∀ j j', j' ≠ j → grpOf j' = grpOf j → r ≤ ‖(Z j).1 - (Z j').1‖)
    (hC : ∀ j j' : Fin (m * n), grpOf j ≠ grpOf j' → 4 * B ≤ ‖Cc (grpOf j) - Cc (grpOf j')‖) :
    ∀ j j', j ≠ j' → min r (2 * B) ≤ ‖(Z j).1 - (Z j').1‖ := by
  intro j j' hjj
  by_cases hg : grpOf j' = grpOf j
  · exact (min_le_left _ _).trans (hint j j' (Ne.symm hjj) hg)
  · refine (min_le_right _ _).trans ?_
    have h1 := hC j j' (Ne.symm hg)
    have : Cc (grpOf j) - Cc (grpOf j') = ((Z j).1 - (Z j').1) - ((Z j).1 - Cc (grpOf j)) +
        ((Z j').1 - Cc (grpOf j')) := by abel
    have h2 := norm_add_le (((Z j).1 - (Z j').1) - ((Z j).1 - Cc (grpOf j))) ((Z j').1 - Cc (grpOf j'))
    have h3 := norm_sub_le ((Z j).1 - (Z j').1) ((Z j).1 - Cc (grpOf j))
    rw [← this] at h2
    linarith [hZ j, hZ j']

/-! ### Half-interval versions -/

section Half

variable {d m n : ℕ} {s lam A K B ρmin b : ℝ}

/-- eq:motion on `[0, b]`. -/
theorem core_half (hs : 0 ≤ s) (hlam : 0 < lam) (hA : 0 ≤ A) (hK : 0 ≤ K) {τ₀ : Fin n → ℝ}
    (hτ₀ : ∀ i, 0 < τ₀ i) (hB : 0 < B)
    (hρmin : 0 < ρmin) {Cc : Fin n → Pos d} {g x : ℝ → Config d (m * n)} {ρ : Fin n → ℝ → ℝ}
    (hg : ∀ t ∈ Icc 0 b, HasDerivWithinAt g (intField s lam (g t)) (Icc 0 b) t)
    (hx0 : x 0 = g 0) (hx : ∀ t ∈ Icc 0 b, HasDerivWithinAt x (odeField s lam (x t)) (Icc 0 b) t)
    (hρ : ∀ i, ∀ t ∈ Icc 0 b, ρmin ≤ ρ i t)
    (hρint : ∀ t ∈ Icc 0 b, ∀ j j', j' ≠ j → grpOf j' = grpOf j →
      ρ (grpOf j) t ≤ ‖(g t j).1 - (g t j').1‖)
    (hMt : ∀ i, ∀ t ∈ Icc 0 b, t ^ 2 * Mint s lam m (m * n) (ρ i t) ≤
      1 / 4 + K * t ^ 2 * τ₀ i ^ 2 / (τ₀ i ^ 2 + t ^ 2) ^ 2)
    (hsm : ∀ i, ∀ t ∈ Icc 0 b, 2 * A * Real.exp (K / 2) * t ^ 2 ≤ ρ i t / 8)
    (hsmB : ∀ t ∈ Icc 0 b, 2 * A * Real.exp (K / 2) * t ^ 2 ≤ B / 4)
    (hdisp : ∀ t ∈ Icc 0 b, ∀ j, ‖(g t j).1 - Cc (grpOf j)‖ ≤ B / 2)
    (hext : ∀ X : Config d (m * n), (∀ j, ‖(X j).1 - Cc (grpOf j)‖ ≤ B) →
      ∀ j, ‖(lam / (m * n : ℕ)) • extForce s X j‖ ≤ A) :
    ∀ t ∈ Icc 0 b, ∀ j, ‖(x t j).1 - (g t j).1‖ ≤ 2 * A * Real.exp (K / 2) * t ^ 2 ∧
      ‖(x t j).2 - (g t j).2‖ ≤ 2 * A * Real.exp (K / 2) * t := by
  have hη : 0 < min ρmin B / 8 := by have := lt_min hρmin hB; positivity
  refine motion_bound (η := min ρmin B / 8) (Rext := B / 2) (ρmin := ρmin) hs hlam hA hK hτ₀ hη
    hρmin hx0 hx hg hρ hρint hMt ?_ ?_ ?_
  · intro i t ht
    have := hsm i t ht; have := hρ i t ht; have := min_le_left ρmin B; linarith
  · intro t ht
    have := hsmB t ht; have := min_le_right ρmin B; linarith
  · intro t ht hle j
    refine hext (x t) (fun j => ?_) j
    have : (x t j).1 - Cc (grpOf j) = ((x t j).1 - (g t j).1) + ((g t j).1 - Cc (grpOf j)) := by abel
    rw [this]
    exact (norm_add_le _ _).trans (by linarith [hle j, hdisp t ht j])

end Half

/-! ### Both time directions -/

section Full

variable {d m n : ℕ} {s lam T A K B ρmin : ℝ}

/-- Hypotheses on one reference on `[-T, T]` (P3 and P2a inputs at fixed `n`). -/
structure CoreHyp (s lam T A K B ρmin : ℝ) (τ₀ : Fin n → ℝ) (Cc : Fin n → Pos d)
    (g : ℝ → Config d (m * n)) (ρ : Fin n → ℝ → ℝ) : Prop where
  hτ₀ : ∀ i, 0 < τ₀ i
  hg : ∀ t, HasDerivAt g (intField s lam (g t)) t
  hρ : ∀ i, ∀ t ∈ Icc (-T) T, ρmin ≤ ρ i t
  hρint : ∀ t ∈ Icc (-T) T, ∀ j j', j' ≠ j → grpOf j' = grpOf j →
    ρ (grpOf j) t ≤ ‖(g t j).1 - (g t j').1‖
  hMt : ∀ i, ∀ t ∈ Icc (-T) T, t ^ 2 * Mint s lam m (m * n) (ρ i t) ≤
    1 / 4 + K * t ^ 2 * τ₀ i ^ 2 / (τ₀ i ^ 2 + t ^ 2) ^ 2
  hsm : ∀ i, ∀ t ∈ Icc (-T) T, 2 * A * Real.exp (K / 2) * t ^ 2 ≤ ρ i t / 8
  hsmB : 2 * A * Real.exp (K / 2) * T ^ 2 ≤ B / 4
  hdisp : ∀ t ∈ Icc (-T) T, ∀ j, ‖(g t j).1 - Cc (grpOf j)‖ ≤ B / 2
  hext : ∀ X : Config d (m * n), (∀ j, ‖(X j).1 - Cc (grpOf j)‖ ≤ B) →
    ∀ j, ‖(lam / (m * n : ℕ)) • extForce s X j‖ ≤ A

theorem sq_le_of_mem {T t : ℝ} (ht : t ∈ Icc (-T) T) : t ^ 2 ≤ T ^ 2 := by
  have h1 := ht.1; have h2 := ht.2; nlinarith

/-- **eq:motion** for every collision-free solution on `[a, b] ∋ 0` inside `[-T, T]`. -/
theorem core_motion (hs : 0 ≤ s) (hlam : 0 < lam) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hB : 0 < B) (hρmin : 0 < ρmin) {Cc : Fin n → Pos d} {g : ℝ → Config d (m * n)} {ρ : Fin n → ℝ → ℝ} {τ₀ : Fin n → ℝ}
    (H : CoreHyp s lam T A K B ρmin τ₀ Cc g ρ) {a b : ℝ} (ha : -T ≤ a) (ha0 : a ≤ 0) (hb0 : 0 ≤ b)
    (hb : b ≤ T) {x : ℝ → Config d (m * n)} (hx0 : x 0 = g 0)
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (odeField s lam (x t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, ∀ j, ‖(x t j).1 - (g t j).1‖ ≤ 2 * A * Real.exp (K / 2) * t ^ 2 ∧
      ‖(x t j).2 - (g t j).2‖ ≤ 2 * A * Real.exp (K / 2) * |t| := by
  have memF : ∀ t ∈ Icc (0 : ℝ) b, t ∈ Icc (-T) T := fun t ht => ⟨by linarith [ht.1], ht.2.trans hb⟩
  have memB : ∀ t ∈ Icc (0 : ℝ) (-a), -t ∈ Icc (-T) T :=
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsmB' : ∀ t ∈ Icc (-T) T, 2 * A * Real.exp (K / 2) * t ^ 2 ≤ B / 4 := fun t ht =>
    le_trans (mul_le_mul_of_nonneg_left (sq_le_of_mem ht) (by positivity)) H.hsmB
  have fwd := core_half (b := b) (Cc := Cc) (g := g) (x := x) (ρ := ρ) hs hlam hA hK H.hτ₀ hB hρmin
    (fun t _ => (H.hg t).hasDerivWithinAt) hx0
    (fun t ht => (hx t ⟨ha0.trans ht.1, ht.2⟩).mono (Icc_subset_Icc ha0 le_rfl))
    (fun i t ht => H.hρ i t (memF t ht)) (fun t ht => H.hρint t (memF t ht))
    (fun i t ht => H.hMt i t (memF t ht)) (fun i t ht => H.hsm i t (memF t ht))
    (fun t ht => hsmB' t (memF t ht)) (fun t ht => H.hdisp t (memF t ht)) H.hext
  have hgr := hasDerivWithinAt_rev (intField_revC (m := m) (n := n) s lam) hb0
    (a := a) (b := b) (x := g) (fun t _ => (H.hg t).hasDerivWithinAt)
  have hxr := hasDerivWithinAt_rev (odeField_revC (N := m * n) s lam) hb0 hx
  have bwd := core_half (b := -a) (Cc := Cc) (g := fun t => revC (g (-t)))
    (x := fun t => revC (x (-t))) (ρ := fun i t => ρ i (-t)) hs hlam hA hK H.hτ₀ hB hρmin hgr
    (by simp [hx0]) hxr (fun i t ht => H.hρ i (-t) (memB t ht))
    (fun t ht => by simpa [revC] using H.hρint (-t) (memB t ht))
    (fun i t ht => by simpa [neg_sq] using H.hMt i (-t) (memB t ht))
    (fun i t ht => by simpa [neg_sq] using H.hsm i (-t) (memB t ht))
    (fun t ht => by simpa [neg_sq] using hsmB' (-t) (memB t ht))
    (fun t ht => by simpa [revC] using H.hdisp (-t) (memB t ht))
    (fun X hX j => by
      have := H.hext (revC X) (by simpa [revC] using hX) j
      rwa [extForce_revC] at this)
  intro t ht j
  rcases le_total 0 t with h0 | h0
  · obtain ⟨h1, h2⟩ := fwd t ⟨h0, ht.2⟩ j
    exact ⟨h1, by rwa [abs_of_nonneg h0]⟩
  · obtain ⟨h1, h2⟩ := bwd (-t) ⟨by linarith, by linarith [ht.1]⟩ j
    simp only [neg_neg, revC, neg_sq] at h1 h2
    refine ⟨h1, ?_⟩
    rw [abs_of_nonpos h0]
    rwa [← neg_sub', norm_neg] at h2

theorem core_within (hA : 0 ≤ A) {Cc : Fin n → Pos d} {g x : ℝ → Config d (m * n)} {ρ : Fin n → ℝ → ℝ} {τ₀ : Fin n → ℝ}
    (H : CoreHyp s lam T A K B ρmin τ₀ Cc g ρ) {t : ℝ} (ht : t ∈ Icc (-T) T)
    (hb : ∀ j, ‖(x t j).1 - (g t j).1‖ ≤ 2 * A * Real.exp (K / 2) * t ^ 2) :
    ∀ j, ‖(x t j).1 - Cc (grpOf j)‖ ≤ B := by
  intro j
  have h1 : 2 * A * Real.exp (K / 2) * t ^ 2 ≤ B / 4 :=
    le_trans (mul_le_mul_of_nonneg_left (sq_le_of_mem ht) (by positivity)) H.hsmB
  have : (x t j).1 - Cc (grpOf j) = ((x t j).1 - (g t j).1) + ((g t j).1 - Cc (grpOf j)) := by abel
  rw [this]
  have := H.hdisp t ht j
  have hB : 0 ≤ B := by linarith [norm_nonneg ((g t j).1 - Cc (grpOf j))]
  exact (norm_add_le _ _).trans (by linarith [hb j])

theorem core_sep (hA : 0 ≤ A) {Cc : Fin n → Pos d} {g x : ℝ → Config d (m * n)} {ρ : Fin n → ℝ → ℝ} {τ₀ : Fin n → ℝ}
    (H : CoreHyp s lam T A K B ρmin τ₀ Cc g ρ) {t : ℝ} (ht : t ∈ Icc (-T) T)
    (hb : ∀ j, ‖(x t j).1 - (g t j).1‖ ≤ 2 * A * Real.exp (K / 2) * t ^ 2) :
    ∀ j j', j' ≠ j → grpOf j' = grpOf j → ρ (grpOf j) t / 2 ≤ ‖(x t j).1 - (x t j').1‖ := by
  have hE : ∀ i, 2 * A * Real.exp (K / 2) * t ^ 2 ≤ ρ i t / 4 := by
    intro i
    have := H.hsm i t ht
    have : 0 ≤ 2 * A * Real.exp (K / 2) * t ^ 2 := by positivity
    linarith
  exact sep_of_err (ρ := fun i => ρ i t) hE hb (H.hρint t ht)

theorem lt_aux {Lc K b T : ℝ} (hLc : 0 ≤ Lc) (hb0 : 0 ≤ b) (hb : b ≤ T)
    (h : Lc * T ^ 2 * Real.exp (K / 2) ≤ 1 / 4) : Lc * b ^ 2 * Real.exp (K / 2) ≤ 1 / 4 :=
  le_trans (by gcongr) h

theorem neg_sub_neg_sub_neg {d : ℕ} (u v w z : Pos d) :
    (-u - -v) - (-w - -z) = -((u - v) - (w - z)) := by abel

/-- **Lipschitz bound** (l.6300-6312) on `[a, b] ∋ 0`, two samples with the same internal motions. -/
theorem core_lip (hs : 0 ≤ s) (hlam : 0 < lam) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hB : 0 < B) (hρmin : 0 < ρmin) {Cc Cc' : Fin n → Pos d} {g g' : ℝ → Config d (m * n)}
    {ρ : Fin n → ℝ → ℝ} {τ₀ : Fin n → ℝ} (H : CoreHyp s lam T A K B ρmin τ₀ Cc g ρ) (H' : CoreHyp s lam T A K B ρmin τ₀ Cc' g' ρ)
    {Lc D₁ : ℝ} (hLc : 0 ≤ Lc) (hD₁ : 0 ≤ D₁)
    (hLT : Lc * T ^ 2 * Real.exp (K / 2) ≤ 1 / 4)
    (hsame : ∀ t ∈ Icc (-T) T, ∀ j j', grpOf j' = grpOf j →
      (g t j).1 - (g t j').1 = (g' t j).1 - (g' t j').1)
    (hgD : ∀ t ∈ Icc (-T) T, ∀ k, ‖(g t k).1 - (g' t k).1‖ ≤ D₁)
    (hextL : ∀ X X' : Config d (m * n), (∀ j, ‖(X j).1 - Cc (grpOf j)‖ ≤ B) →
      (∀ j, ‖(X' j).1 - Cc' (grpOf j)‖ ≤ B) →
      ∀ j, ‖(lam / (m * n : ℕ)) • (extForce s X j - extForce s X' j)‖ ≤
        Lc * ⨆ k, ‖(X k).1 - (X' k).1‖)
    {a b : ℝ} (ha : -T ≤ a) (ha0 : a ≤ 0) (hb0 : 0 ≤ b) (hb : b ≤ T) {x x' : ℝ → Config d (m * n)}
    (hx0 : x 0 = g 0) (hx0' : x' 0 = g' 0)
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (odeField s lam (x t)) (Icc a b) t)
    (hx' : ∀ t ∈ Icc a b, HasDerivWithinAt x' (odeField s lam (x' t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, ∀ j,
      ‖((x t j).1 - (g t j).1) - ((x' t j).1 - (g' t j).1)‖ ≤
        2 * (Lc * D₁) * Real.exp (K / 2) * t ^ 2 ∧
      ‖((x t j).2 - (g t j).2) - ((x' t j).2 - (g' t j).2)‖ ≤
        2 * (Lc * D₁) * Real.exp (K / 2) * |t| := by
  have mem : ∀ t ∈ Icc a b, t ∈ Icc (-T) T := fun t ht => ⟨ha.trans ht.1, ht.2.trans hb⟩
  have bx := core_motion hs hlam hA hK hB hρmin H ha ha0 hb0 hb hx0 hx
  have bx' := core_motion hs hlam hA hK hB hρmin H' ha ha0 hb0 hb hx0' hx'
  have wx : ∀ t ∈ Icc a b, ∀ j, ‖(x t j).1 - Cc (grpOf j)‖ ≤ B := fun t ht =>
    core_within hA H (mem t ht) (fun j => (bx t ht j).1)
  have wx' : ∀ t ∈ Icc a b, ∀ j, ‖(x' t j).1 - Cc' (grpOf j)‖ ≤ B := fun t ht =>
    core_within hA H' (mem t ht) (fun j => (bx' t ht j).1)
  have sx := fun t (ht : t ∈ Icc a b) => core_sep hA H (mem t ht) (fun j => (bx t ht j).1)
  have sx' := fun t (ht : t ∈ Icc a b) => core_sep hA H' (mem t ht) (fun j => (bx' t ht j).1)
  have memF : ∀ t ∈ Icc (0 : ℝ) b, t ∈ Icc a b := fun t ht => ⟨ha0.trans ht.1, ht.2⟩
  have memB : ∀ t ∈ Icc (0 : ℝ) (-a), -t ∈ Icc a b :=
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have fwd := motion_lip (T := b) (ρ := ρ) (ρmin := ρmin) hs hlam hK H.hτ₀ hLc hD₁ hx0 hx0'
    (fun t ht => (hx t (memF t ht)).mono (Icc_subset_Icc ha0 le_rfl))
    (fun t ht => (hx' t (memF t ht)).mono (Icc_subset_Icc ha0 le_rfl))
    (fun t _ => (H.hg t).hasDerivWithinAt) (fun t _ => (H'.hg t).hasDerivWithinAt)
    (fun t ht => hsame t (mem t (memF t ht))) (fun t ht => hgD t (mem t (memF t ht))) hρmin
    (fun i t ht => H.hρ i t (mem t (memF t ht))) (fun t ht => sx t (memF t ht))
    (fun t ht => sx' t (memF t ht)) (fun i t ht => H.hMt i t (mem t (memF t ht)))
    (lt_aux hLc hb0 hb hLT)
    (fun t ht j => hextL (x t) (x' t) (wx t (memF t ht)) (wx' t (memF t ht)) j)
  have hgr := hasDerivWithinAt_rev (intField_revC (m := m) (n := n) s lam) hb0
    (a := a) (b := b) (x := g) (fun t _ => (H.hg t).hasDerivWithinAt)
  have hgr' := hasDerivWithinAt_rev (intField_revC (m := m) (n := n) s lam) hb0
    (a := a) (b := b) (x := g') (fun t _ => (H'.hg t).hasDerivWithinAt)
  have hxr := hasDerivWithinAt_rev (odeField_revC (N := m * n) s lam) hb0 hx
  have hxr' := hasDerivWithinAt_rev (odeField_revC (N := m * n) s lam) hb0 hx'
  have bwd := motion_lip (T := -a) (ρ := fun i t => ρ i (-t)) (ρmin := ρmin)
    (x := fun t => revC (x (-t))) (x' := fun t => revC (x' (-t)))
    (g := fun t => revC (g (-t))) (g' := fun t => revC (g' (-t))) hs hlam hK H.hτ₀ hLc hD₁
    (by simp [hx0]) (by simp [hx0']) hxr hxr' hgr hgr'
    (fun t ht j j' hjj => by simpa [revC] using hsame (-t) (mem _ (memB t ht)) j j' hjj)
    (fun t ht k => by simpa [revC] using hgD (-t) (mem _ (memB t ht)) k) hρmin
    (fun i t ht => H.hρ i (-t) (mem _ (memB t ht)))
    (fun t ht j j' h1 h2 => by simpa [revC] using sx (-t) (memB t ht) j j' h1 h2)
    (fun t ht j j' h1 h2 => by simpa [revC] using sx' (-t) (memB t ht) j j' h1 h2)
    (fun i t ht => by simpa [neg_sq] using H.hMt i (-t) (mem _ (memB t ht)))
    (lt_aux hLc (by linarith) (by linarith) hLT)
    (fun t ht j => by
      have := hextL (x (-t)) (x' (-t)) (wx (-t) (memB t ht)) (wx' (-t) (memB t ht)) j
      simpa [revC, extForce_revC] using this)
  intro t ht j
  rcases le_total 0 t with h0 | h0
  · obtain ⟨h1, h2⟩ := fwd t ⟨h0, ht.2⟩ j
    exact ⟨h1, by rwa [abs_of_nonneg h0]⟩
  · obtain ⟨h1, h2⟩ := bwd (-t) ⟨by linarith, by linarith [ht.1]⟩ j
    simp only [neg_neg, revC, neg_sq] at h1 h2
    refine ⟨h1, ?_⟩
    rw [abs_of_nonpos h0]
    rwa [neg_sub_neg_sub_neg, norm_neg] at h2

/-- **Uniqueness** on `[-T, T]` (from the Lipschitz bound with equal samples). -/
theorem core_unique (hs : 0 ≤ s) (hlam : 0 < lam) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hB : 0 < B) (hρmin : 0 < ρmin) {Cc : Fin n → Pos d} {g : ℝ → Config d (m * n)}
    {ρ : Fin n → ℝ → ℝ} {τ₀ : Fin n → ℝ} (H : CoreHyp s lam T A K B ρmin τ₀ Cc g ρ) {Lc : ℝ} (hLc : 0 ≤ Lc)
    (hLT : Lc * T ^ 2 * Real.exp (K / 2) ≤ 1 / 4)
    (hextL : ∀ X X' : Config d (m * n), (∀ j, ‖(X j).1 - Cc (grpOf j)‖ ≤ B) →
      (∀ j, ‖(X' j).1 - Cc (grpOf j)‖ ≤ B) →
      ∀ j, ‖(lam / (m * n : ℕ)) • (extForce s X j - extForce s X' j)‖ ≤
        Lc * ⨆ k, ‖(X k).1 - (X' k).1‖)
    (hT : 0 ≤ T) {x x' : ℝ → Config d (m * n)}
    (hx : IsCFSolutionIcc (odeField s lam) (-T) T (g 0) x)
    (hx' : IsCFSolutionIcc (odeField s lam) (-T) T (g 0) x') :
    ∀ t ∈ Icc (-T) T, x' t = x t := by
  have L := core_lip hs hlam hA hK hB hρmin H H hLc le_rfl hLT (fun _ _ _ _ _ => rfl)
    (fun t _ k => by simp) hextL le_rfl (by linarith) hT le_rfl hx.1 hx'.1 hx.2.2 hx'.2.2
  intro t ht
  funext j
  obtain ⟨h1, h2⟩ := L t ht j
  simp only [mul_zero, zero_mul] at h1 h2
  have e1 := norm_le_zero_iff.1 h1
  have e2 := norm_le_zero_iff.1 h2
  rw [sub_sub_sub_cancel_right, sub_eq_zero] at e1 e2
  exact Prod.ext e1.symm e2.symm

/-- **Existence** on `[-T, T]` by continuation (a priori set from eq:motion). -/
theorem core_exists (hs : 0 ≤ s) (hlam : 0 < lam) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hB : 0 < B) (hρmin : 0 < ρmin) {Cc : Fin n → Pos d} {g : ℝ → Config d (m * n)}
    {ρ : Fin n → ℝ → ℝ} {τ₀ : Fin n → ℝ} (H : CoreHyp s lam T A K B ρmin τ₀ Cc g ρ) (hT : 0 ≤ T)
    (hsepC : ∀ j j' : Fin (m * n), grpOf j ≠ grpOf j' → 4 * B ≤ ‖Cc (grpOf j) - Cc (grpOf j')‖) :
    ∃ x, IsCFSolutionIcc (odeField s lam) (-T) T (g 0) x := by
  set U : Set (Config d (m * n)) := {Z | NoCollision Z}
  have hU : IsOpen U := isOpen_noCollision _ _
  have hf : ContDiffOn ℝ 1 (odeField (d := d) (N := m * n) s lam) U :=
    contDiffOn_pairField_riesz _ s
  set δ := min (ρmin / 2) (2 * B)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hgc : ContinuousOn g (Icc (-T) T) := fun t _ => (H.hg t).continuousAt.continuousWithinAt
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  set E := 2 * A * Real.exp (K / 2) * T ^ 2 + 2 * A * Real.exp (K / 2) * T
  set Kc : Set (Config d (m * n)) := Metric.closedBall 0 (R₀ + E) ∩
    {Z | ∀ i j, i ≠ j → δ ≤ ‖(Z i).1 - (Z j).1‖}
  have hKc : IsCompact Kc := (isCompact_closedBall 0 _).inter_right (isClosed_noCollision_ge δ)
  have hKU : Kc ⊆ U := fun Z hZ i j hij h => by
    have := hZ.2 i j hij
    rw [h, sub_self, norm_zero] at this
    linarith
  have hmemK : ∀ (γ : ℝ → Config d (m * n)) (t : ℝ), t ∈ Icc (-T) T →
      (∀ j, ‖(γ t j).1 - (g t j).1‖ ≤ 2 * A * Real.exp (K / 2) * t ^ 2) →
      (∀ j, ‖(γ t j).2 - (g t j).2‖ ≤ 2 * A * Real.exp (K / 2) * |t|) → γ t ∈ Kc := by
    intro γ t ht h1 h2
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hdiff : ‖γ t - g t‖ ≤ E := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
        rw [Pi.sub_apply, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
        have ht2 := sq_le_of_mem ht
        have hta : |t| ≤ T := abs_le.2 ⟨ht.1, ht.2⟩
        have e1 : 2 * A * Real.exp (K / 2) * t ^ 2 ≤ 2 * A * Real.exp (K / 2) * T ^ 2 :=
          mul_le_mul_of_nonneg_left ht2 (by positivity)
        have e2 : 2 * A * Real.exp (K / 2) * |t| ≤ 2 * A * Real.exp (K / 2) * T :=
          mul_le_mul_of_nonneg_left hta (by positivity)
        have e3 : 0 ≤ 2 * A * Real.exp (K / 2) * T := by positivity
        have e4 : 0 ≤ 2 * A * Real.exp (K / 2) * T ^ 2 := by positivity
        exact max_le (by linarith [h1 j]) (by linarith [h2 j])
      have := norm_add_le (g t) (γ t - g t)
      rw [add_sub_cancel] at this
      linarith [hR₀ t ht]
    · intro i j hij
      have hs1 := sep_all (r := ρmin / 2) (core_within hA H ht h1)
        (fun j j' h1' h2' => le_trans (by linarith [H.hρ (grpOf j) t ht]) (core_sep hA H ht h1 j j' h1' h2'))
        hsepC i j hij
      exact le_trans (min_le_min le_rfl le_rfl) hs1
  have h0mem : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT⟩
  have hg0U : g 0 ∈ U := hKU (hmemK g 0 h0mem (fun j => by simp) (fun j => by simp))
  obtain ⟨ε, hε, hloc⟩ := ODECont.exists_uniform_local hU hf (isCompact_singleton (x := g 0))
    (singleton_subset_iff.2 hg0U)
  obtain ⟨α, hα0, hα⟩ := hloc (g 0) rfl 0
  have hc₀ : 0 ≤ min ε T := le_min hε.le hT
  have hsol : ODECont.IsSolOn (odeField s lam) U α (-min ε T) (min ε T) :=
    ODECont.IsSolOn.mono (a := 0 - ε) (b := 0 + ε) hα (by linarith [min_le_left ε T])
      (by linarith [min_le_left ε T])
  have hbd : ∀ (γ : ℝ → Config d (m * n)) (a b : ℝ), -T ≤ a → a ≤ 0 → 0 ≤ b → b ≤ T →
      γ 0 = g 0 → ODECont.IsSolOn (odeField s lam) U γ a b → ∀ t ∈ Icc a b, γ t ∈ Kc := by
    intro γ a b ha ha0 hb0 hb hγ0 hγ t ht
    have bd := core_motion hs hlam hA hK hB hρmin H ha ha0 hb0 hb hγ0 (fun t ht => (hγ t ht).2)
    exact hmemK γ t ⟨ha.trans ht.1, ht.2.trans hb⟩ (fun j => (bd t ht j).1) (fun j => (bd t ht j).2)
  obtain ⟨γ, hγ, hγe⟩ := ODECont.exists_extend_Icc hU hf hKc hKU hbd hc₀ (min_le_right _ _) hsol hα0
  refine ⟨γ, ?_, fun t ht => (hγ t ht).1, fun t ht => (hγ t ht).2⟩
  rw [hγe ⟨by linarith, hc₀⟩, hα0]

end Full

end KineticRiesz.Impl.LaneG.Perturb
