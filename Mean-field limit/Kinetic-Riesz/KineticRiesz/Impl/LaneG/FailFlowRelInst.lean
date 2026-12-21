module

public import KineticRiesz.Impl.LaneG.FailFlowE1Inst

/-!
# th:failure (iv), node Fiv5d-3: the one-pair relative comparison (lane F)

Source l.6655-6660: "take a half difference across pair `i` and use the second derivative row bound, `|Y| ≤ Ch` …
The undifferentiated relative error consequently satisfies `|e(t)| ≤ C N³⁰ h t²` by the integral estimate in the
proof of Lemma lem:perturb. Integrating the acceleration once gives `|e'(t)| ≤ C N³⁰ h t`."

For a pair group `i` (`m = 2`) with members `j₀ = (0, i)`, `j₁ = (1, i)`, the relative error is
`e = (x_{j₀} − x_{j₁}) − (g_{j₀} − g_{j₁})` (exact minus isolated relative position). Its acceleration is
`2c (K(x_rel) − K(g_rel)) + c Σ_{j' ∉ i} (K(x_{j₀} − x_{j'}) − K(x_{j₁} − x_{j'}))` (`K` odd, `c = λ/N`):
* the internal part is at most `Mint(ρ) |e|` (the same barrier coefficient as `var1_bound`);
* the external (tidal) part is at most `3 λ r⁻² Y` when every cross-group distance is `≥ r` and `|x_rel| ≤ Y`.
So `second_order_family` with `ι := Unit`, `L := 0`, `A := 3 λ r⁻² Y` gives `|e| ≤ 2A e^{K/2} t²`,
`|e'| ≤ 2A e^{K/2} t`. At the source inputs (`r = N⁻¹⁰`, `Y = C h`) this is `|e| ≤ C N²⁰ h t²` (better than the
source's `N³⁰`). UNCONDITIONAL. Author F; reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open Set KineticRiesz KineticRiesz.Impl.LaneG.Perturb

variable {d : ℕ}

/-- The internal force on a member of a two-particle group is the force of the other member. -/
theorem intForce_two {n : ℕ} (s : ℝ) (X : Config d (2 * n)) {a b : Fin 2} (hab : a ≠ b) (i : Fin n) :
    intForce s X (finProdFinEquiv (a, i)) =
      rieszForce s ((X (finProdFinEquiv (a, i))).1 - (X (finProdFinEquiv (b, i))).1) := by
  unfold intForce
  rw [Finset.sum_eq_single (finProdFinEquiv (b, i))]
  · intro j' hj' hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, grpOf_apply] at hj'
    exfalso
    obtain ⟨h1, h2⟩ := hj'
    have hj := grpOf_eq_iff h2
    set a' := (finProdFinEquiv.symm j').1
    have ha : a' ≠ a := fun h => h1 (by rw [hj, h])
    have hb : a' ≠ b := fun h => hne (by rw [hj, h])
    have : a' = a ∨ a' = b := by
      rcases Fin.exists_fin_two.mp ⟨a', rfl⟩ with h | h <;>
      rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with h' | h' <;>
      rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with h'' | h'' <;> simp_all
    tauto
  · intro h
    exfalso
    apply h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, grpOf_apply, and_true]
    intro he
    exact hab (by simpa using (finProdFinEquiv.injective he).symm)

/-- The external force on the two members of a group is a sum over the same index set. -/
theorem extForce_eq_grp {m n : ℕ} (s : ℝ) (X : Config d (m * n)) (a : Fin m) (i : Fin n) :
    extForce s X (finProdFinEquiv (a, i)) =
      ∑ j' ∈ Finset.univ.filter (fun j' => grpOf j' ≠ i),
        rieszForce s ((X (finProdFinEquiv (a, i))).1 - (X j').1) := by
  simp only [extForce, grpOf_apply]

/-- **Tidal part.** With all cross-group distances `≥ r` for both members and `|x_rel| ≤ Y`,
`c ‖Σ_{j' ∉ i} (K(x_{j₀} − x_{j'}) − K(x_{j₁} − x_{j'}))‖ ≤ 3 λ r⁻² Y`. -/
theorem tidal_diff_le {m n : ℕ} {lam r Y : ℝ} (hlam : 0 ≤ lam) (hr : 0 < r) (X : Config d (m * n))
    (a b : Fin m) (i : Fin n)
    (hsep : ∀ c : Fin m, ∀ j', grpOf j' ≠ i → r ≤ ‖(X (finProdFinEquiv (c, i))).1 - (X j').1‖)
    (hY : ‖(X (finProdFinEquiv (a, i))).1 - (X (finProdFinEquiv (b, i))).1‖ ≤ Y) :
    ‖(lam / (m * n : ℕ)) • (extForce 0 X (finProdFinEquiv (a, i)) - extForce 0 X (finProdFinEquiv (b, i)))‖ ≤
      3 * lam * (r ^ 2)⁻¹ * Y := by
  rw [extForce_eq_grp, extForce_eq_grp, ← Finset.sum_sub_distrib]
  have hcN : 0 ≤ lam / (m * n : ℕ) := by positivity
  have hY0 : 0 ≤ Y := (norm_nonneg _).trans hY
  have hrr : (r : ℝ) ^ (-((0 : ℝ) + 2)) = (r ^ 2)⁻¹ := by
    rw [show (-((0 : ℝ) + 2)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast]
  have hterm : ∀ j' ∈ Finset.univ.filter (fun j' => grpOf j' ≠ i),
      ‖rieszForce (d := d) 0 ((X (finProdFinEquiv (a, i))).1 - (X j').1) -
        rieszForce 0 ((X (finProdFinEquiv (b, i))).1 - (X j').1)‖ ≤ 3 * (r ^ 2)⁻¹ * Y := by
    intro j' hj'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
    refine (rieszForce_sub_le_min le_rfl hr (hsep a j' hj') (hsep b j' hj')).trans ?_
    rw [hrr]
    have : (X (finProdFinEquiv (a, i))).1 - (X j').1 - ((X (finProdFinEquiv (b, i))).1 - (X j').1) =
        (X (finProdFinEquiv (a, i))).1 - (X (finProdFinEquiv (b, i))).1 := by abel
    rw [this]
    have : 0 ≤ (r ^ 2)⁻¹ := by positivity
    calc (0 + 3) * ‖(X (finProdFinEquiv (a, i))).1 - (X (finProdFinEquiv (b, i))).1‖ * (r ^ 2)⁻¹
        ≤ (0 + 3) * Y * (r ^ 2)⁻¹ := by gcongr
      _ = 3 * (r ^ 2)⁻¹ * Y := by ring
  have hmn : (0 : ℝ) < (m * n : ℕ) := by
    have := (finProdFinEquiv (a, i)).pos; exact_mod_cast this
  rw [norm_smul, Real.norm_of_nonneg hcN]
  calc lam / (m * n : ℕ) * ‖∑ j' ∈ Finset.univ.filter (fun j' => grpOf j' ≠ i),
        (rieszForce (d := d) 0 ((X (finProdFinEquiv (a, i))).1 - (X j').1) -
          rieszForce 0 ((X (finProdFinEquiv (b, i))).1 - (X j').1))‖
      ≤ lam / (m * n : ℕ) * ∑ j' ∈ Finset.univ.filter (fun j' => grpOf j' ≠ i), 3 * (r ^ 2)⁻¹ * Y := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ ≤ lam / (m * n : ℕ) * ((m * n : ℕ) * (3 * (r ^ 2)⁻¹ * Y)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    _ = 3 * lam * (r ^ 2)⁻¹ * Y := by field_simp

/-- **Internal part.** `‖2c (K(g + e) − K(g))‖ ≤ Mint(ρ) ‖e‖` for `|g| ≥ ρ`, `|e| ≤ ρ/2` (`m = 2`). -/
theorem pair_int_diff_le {n : ℕ} {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 < ρ) {g e : Pos d}
    (hg : ρ ≤ ‖g‖) (he : ‖e‖ ≤ ρ / 2) :
    ‖(2 * (lam / (2 * n : ℕ))) • (rieszForce 0 (g + e) - rieszForce 0 g)‖ ≤
      Mint 0 lam 2 (2 * n) ρ * ‖e‖ := by
  have hge : ρ / 2 ≤ ‖g + e‖ := by
    have := norm_sub_norm_le g (-e)
    rw [sub_neg_eq_add, norm_neg] at this
    linarith
  have hcN : 0 ≤ lam / (2 * n : ℕ) := by positivity
  have hX : 0 ≤ (ρ / 2) ^ (-((0 : ℝ) + 2)) := Real.rpow_nonneg (by linarith) _
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have key := rieszForce_sub_le_min (d := d) le_rfl (by linarith : 0 < ρ / 2) hge (by linarith : ρ / 2 ≤ ‖g‖)
  rw [add_sub_cancel_left] at key
  unfold Mint
  calc 2 * (lam / (2 * n : ℕ)) * ‖rieszForce (d := d) 0 (g + e) - rieszForce 0 g‖
      ≤ 2 * (lam / (2 * n : ℕ)) * ((0 + 3) * ‖e‖ * (ρ / 2) ^ (-((0 : ℝ) + 2))) := by gcongr
    _ ≤ lam / ((2 * n : ℕ) : ℝ) * ((2 : ℕ) : ℝ) * (2 * (0 + 3)) * (ρ / 2) ^ (-((0 : ℝ) + 2)) * ‖e‖ := by
        have h0 : 0 ≤ 2 * (lam / ((2 * n : ℕ) : ℝ)) * ((0 + 3) * ‖e‖ * (ρ / 2) ^ (-((0 : ℝ) + 2))) := by
          positivity
        have h1 : lam / ((2 * n : ℕ) : ℝ) * ((2 : ℕ) : ℝ) * (2 * (0 + 3)) * (ρ / 2) ^ (-((0 : ℝ) + 2)) * ‖e‖ =
            2 * (2 * (lam / ((2 * n : ℕ) : ℝ)) * ((0 + 3) * ‖e‖ * (ρ / 2) ^ (-((0 : ℝ) + 2)))) := by
          push_cast; ring
        rw [h1]; linarith

/-- **Fiv5d-3 (one-pair relative comparison, l.6655-6660).** For a pair group `i` of the exact motion `x`
(`x' = odeField`) and the isolated motion `g` (`g' = intField`) with equal relative phase at `0`, eq:motion
`|x_j − g_j| ≤ a t²` with `4 a t² ≤ ρ ≤ |g_rel|`, cross-group distances `≥ r` for both members, `|x_rel| ≤ Y`,
and the barrier for `Mint(ρ)`: the relative error `e` satisfies `|e| ≤ 2A e^{K/2} t²`, `|e'| ≤ 2A e^{K/2} t`
with `A = 3 λ r⁻² Y`. UNCONDITIONAL. -/
theorem pair_rel_bound {n : ℕ} {lam T a r Y K τ ρmin : ℝ} (hlam : 0 < lam) (hr : 0 < r) (hK : 0 ≤ K)
    (hτ : 0 < τ) (hρmin : 0 < ρmin) {x g : ℝ → Config d (2 * n)} (i : Fin n) {ρ : ℝ → ℝ}
    (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (odeField 0 lam (x t)) (Icc 0 T) t)
    (hg : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (intField 0 lam (g t)) (Icc 0 T) t)
    (h0p : (x 0 (finProdFinEquiv (0, i))).1 - (x 0 (finProdFinEquiv (1, i))).1 =
      (g 0 (finProdFinEquiv (0, i))).1 - (g 0 (finProdFinEquiv (1, i))).1)
    (h0v : (x 0 (finProdFinEquiv (0, i))).2 - (x 0 (finProdFinEquiv (1, i))).2 =
      (g 0 (finProdFinEquiv (0, i))).2 - (g 0 (finProdFinEquiv (1, i))).2)
    (hρ : ∀ t ∈ Icc 0 T, ρmin ≤ ρ t)
    (hρg : ∀ t ∈ Icc 0 T, ρ t ≤ ‖(g t (finProdFinEquiv (0, i))).1 - (g t (finProdFinEquiv (1, i))).1‖)
    (hxg : ∀ t ∈ Icc 0 T, ∀ j, ‖(x t j).1 - (g t j).1‖ ≤ a * t ^ 2)
    (hsmall : ∀ t ∈ Icc 0 T, 4 * (a * t ^ 2) ≤ ρ t)
    (hsep : ∀ t ∈ Icc 0 T, ∀ c : Fin 2, ∀ j', grpOf j' ≠ i →
      r ≤ ‖(x t (finProdFinEquiv (c, i))).1 - (x t j').1‖)
    (hY : ∀ t ∈ Icc 0 T, ‖(x t (finProdFinEquiv (0, i))).1 - (x t (finProdFinEquiv (1, i))).1‖ ≤ Y)
    (hMt : ∀ t ∈ Icc 0 T, t ^ 2 * Mint 0 lam 2 (2 * n) (ρ t) ≤
      1 / 4 + K * t ^ 2 * τ ^ 2 / (τ ^ 2 + t ^ 2) ^ 2) :
    ∀ t ∈ Icc 0 T,
      ‖((x t (finProdFinEquiv (0, i))).1 - (x t (finProdFinEquiv (1, i))).1) -
          ((g t (finProdFinEquiv (0, i))).1 - (g t (finProdFinEquiv (1, i))).1)‖ ≤
        2 * (3 * lam * (r ^ 2)⁻¹ * Y) * Real.exp (K / 2) * t ^ 2 ∧
      ‖((x t (finProdFinEquiv (0, i))).2 - (x t (finProdFinEquiv (1, i))).2) -
          ((g t (finProdFinEquiv (0, i))).2 - (g t (finProdFinEquiv (1, i))).2)‖ ≤
        2 * (3 * lam * (r ^ 2)⁻¹ * Y) * Real.exp (K / 2) * t := by
  set j₀ : Fin (2 * n) := finProdFinEquiv (0, i)
  set j₁ : Fin (2 * n) := finProdFinEquiv (1, i)
  set c : ℝ := lam / (2 * n : ℕ) with hc
  have hc0 : 0 ≤ c := by positivity
  have hY0 : ∀ t ∈ Icc 0 T, 0 ≤ Y := fun t ht => (norm_nonneg _).trans (hY t ht)
  set e : Unit → ℝ → Pos d := fun _ t => ((x t j₀).1 - (x t j₁).1) - ((g t j₀).1 - (g t j₁).1)
  set ε : Unit → ℝ → Pos d := fun _ t => ((x t j₀).2 - (x t j₁).2) - ((g t j₀).2 - (g t j₁).2)
  set ε' : Unit → ℝ → Pos d := fun _ t =>
    ((odeField 0 lam (x t) j₀).2 - (odeField 0 lam (x t) j₁).2) -
      ((intField 0 lam (g t) j₀).2 - (intField 0 lam (g t) j₁).2)
  have hcomp : ∀ (f : ℝ → Config d (2 * n)) (F : ℝ → Config d (2 * n)) (t : ℝ) (j : Fin (2 * n)),
      HasDerivWithinAt f (F t) (Icc 0 T) t →
      HasDerivWithinAt (fun t => (f t j).1) (F t j).1 (Icc 0 T) t ∧
        HasDerivWithinAt (fun t => (f t j).2) (F t j).2 (Icc 0 T) t := by
    intro f F t j h
    rw [hasDerivWithinAt_pi] at h
    exact ⟨(h j).fst, (h j).snd⟩
  have he : ∀ u, ∀ t ∈ Icc 0 T, HasDerivWithinAt (e u) (ε u t) (Icc 0 T) t := by
    intro u t ht
    have h1 := (hcomp x (fun t => odeField 0 lam (x t)) t j₀ (hx t ht)).1
    have h2 := (hcomp x (fun t => odeField 0 lam (x t)) t j₁ (hx t ht)).1
    have h3 := (hcomp g (fun t => intField 0 lam (g t)) t j₀ (hg t ht)).1
    have h4 := (hcomp g (fun t => intField 0 lam (g t)) t j₁ (hg t ht)).1
    have := (h1.sub h2).sub (h3.sub h4)
    rw [odeField_fst, odeField_fst] at this
    exact this
  have hε : ∀ u, ∀ t ∈ Icc 0 T, HasDerivWithinAt (ε u) (ε' u t) (Icc 0 T) t := by
    intro u t ht
    have h1 := (hcomp x (fun t => odeField 0 lam (x t)) t j₀ (hx t ht)).2
    have h2 := (hcomp x (fun t => odeField 0 lam (x t)) t j₁ (hx t ht)).2
    have h3 := (hcomp g (fun t => intField 0 lam (g t)) t j₀ (hg t ht)).2
    have h4 := (hcomp g (fun t => intField 0 lam (g t)) t j₁ (hg t ht)).2
    exact (h1.sub h2).sub (h3.sub h4)
  have he0 : ∀ u, e u 0 = 0 := fun u => by simp only [e]; rw [h0p, sub_self]
  have hε0 : ∀ u, ε u 0 = 0 := fun u => by simp only [ε]; rw [h0v, sub_self]
  have hρ0 : ∀ t ∈ Icc 0 T, 0 < ρ t := fun t ht => hρmin.trans_le (hρ t ht)
  rcases le_or_gt 0 T with hT | hT
  swap
  · intro t ht
    exact absurd (ht.1.trans ht.2) (not_le.2 hT)
  have hA : 0 ≤ 3 * lam * (r ^ 2)⁻¹ * Y := by
    have := hY0 0 ⟨le_rfl, hT⟩
    positivity
  have hKneg : ∀ v : Pos d, rieszForce 0 (-v) = -rieszForce 0 v := fun v => by
    simp only [rieszForce_zero_eq, kZero, norm_neg, smul_neg]
  have hboot : ∀ t ∈ Ico 0 T, (∀ k, ‖e k t‖ ≤ 2 * (3 * lam * (r ^ 2)⁻¹ * Y) * Real.exp (K / 2) * t ^ 2 + 1) →
      ∀ u (R : ℝ), (∀ k, ‖e k t‖ ≤ R) →
        ‖ε' u t‖ ≤ 3 * lam * (r ^ 2)⁻¹ * Y + Mint 0 lam 2 (2 * n) (ρ t) * ‖e u t‖ + 0 * R := by
    intro t ht _ u R _
    have htI : t ∈ Icc 0 T := Ico_subset_Icc_self ht
    set xr : Pos d := (x t j₀).1 - (x t j₁).1
    set gr : Pos d := (g t j₀).1 - (g t j₁).1
    have hx1 : (x t j₁).1 - (x t j₀).1 = -xr := by simp [xr]
    have hg1 : (g t j₁).1 - (g t j₀).1 = -gr := by simp [gr]
    have hxr : xr = gr + e u t := by simp only [e, xr, gr]; abel
    have hεeq : ε' u t = (2 * c) • (rieszForce 0 (gr + e u t) - rieszForce 0 gr) +
        c • (extForce 0 (x t) j₀ - extForce 0 (x t) j₁) := by
      simp only [ε', odeField_snd, intField]
      rw [intForce_two 0 (x t) (show (0 : Fin 2) ≠ 1 by decide) i,
        intForce_two 0 (x t) (show (1 : Fin 2) ≠ 0 by decide) i,
        intForce_two 0 (g t) (show (0 : Fin 2) ≠ 1 by decide) i,
        intForce_two 0 (g t) (show (1 : Fin 2) ≠ 0 by decide) i]
      change c • (rieszForce 0 xr + extForce 0 (x t) j₀) -
          c • (rieszForce 0 ((x t j₁).1 - (x t j₀).1) + extForce 0 (x t) j₁) -
          (c • rieszForce 0 gr - c • rieszForce 0 ((g t j₁).1 - (g t j₀).1)) = _
      rw [hx1, hg1, hKneg, hKneg, ← hxr]
      module
    have he2 : ‖e u t‖ ≤ ρ t / 2 := by
      have h1 := norm_relErr_le (hxg t htI) j₀ j₁
      have h2 := hsmall t htI
      simp only [e]
      linarith
    have hint := pair_int_diff_le (n := n) hlam.le (hρ0 t htI) (hρg t htI) he2
    have hext := tidal_diff_le (lam := lam) hlam.le hr (x t) 0 1 i (hsep t htI) (hY t htI)
    rw [hεeq]
    refine (norm_add_le _ _).trans ?_
    have hc' : c = lam / ((2 * n : ℕ) : ℝ) := rfl
    rw [hc']
    linarith
  have key := second_order_family (ι := Unit) (e := e) (ε := ε) (ε' := ε') (T := T)
    (A := 3 * lam * (r ^ 2)⁻¹ * Y) (L := 0) (K := K) (Mmax := Mint 0 lam 2 (2 * n) ρmin) (η := 1)
    (M := fun _ t => Mint 0 lam 2 (2 * n) (ρ t)) (τ := fun _ => τ) hA hK le_rfl (fun _ => hτ) one_pos
    he hε he0 hε0 (fun _ t ht => Mint_nonneg hlam.le 2 (2 * n) (hρ0 t ht).le le_rfl)
    (fun _ t ht => Mint_anti hlam.le le_rfl 2 (2 * n) hρmin (hρ t ht)) (fun _ => hMt)
    (by rw [zero_mul, zero_mul]; norm_num) hboot
  intro t ht
  exact key () t ht

end KineticRiesz.Impl.LaneG.FailEnt
