module

public import KineticRiesz.Impl.LaneG.FailFiv5VarE1

/-!
# L5 (CHART_LOWER_SPLIT v1, ChartRelVarP), file 1: the differentiated one-pair relative comparison (lane U)

Source l.6655-6660 differentiated (5d-3 `pair_rel_bound` for the variations). For a pair group `i` with members
`j₀ = (0, i)`, `j₁ = (1, i)`, exact variation `ξ` (`ξ' = D odeField(x) ξ`) and isolated variation `ζ`
(`ζ' = D intField(g) ζ`), the relative error `∂e = ξ_rel − ζ_rel` satisfies
`∂e'' = 2c DK(x_rel) ∂e + relSrc` with `relSrc = 2c (DK(x_rel) − DK(g_rel)) ζ_rel + c (extVar_{j₀} − extVar_{j₁})`
(`K` odd, so `DK` is even). `second_order_family` (`ι = Unit`, `L = 0`, `M = Mint(ρ)`) gives
`|∂e| ≤ 2A e^{K/2} t²`, `|∂e'| ≤ 2A e^{K/2} |t|` for any bound `A` of `relSrc`; two-sided by velocity reversal.
Author U.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneU.RelVar

open Set KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Perturb KineticRiesz.Impl.LaneG.FailEnt

variable {d : ℕ}

/-- `DK₀` is even: `DK₀(-y) = DK₀(y)` (`K₀` odd). -/
theorem fderiv_kZero_neg {y : Pos d} (hy : y ≠ 0) :
    fderiv ℝ (rieszForce (d := d) 0) (-y) = fderiv ℝ (rieszForce (d := d) 0) y := by
  have hKneg : ∀ v : Pos d, rieszForce 0 (-v) = -rieszForce 0 v := fun v => by
    simp only [rieszForce_zero_eq, kZero, norm_neg, smul_neg]
  have hfun : rieszForce (d := d) 0 = fun v => -rieszForce 0 (-v) := by
    funext v; rw [hKneg, neg_neg]
  have hd : HasFDerivAt (rieszForce (d := d) 0) (fderiv ℝ (rieszForce 0) y) y :=
    ((KineticRiesz.Impl.LaneG.Failure.contDiffAt_rieszForce_top 0 hy (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
  have hd' : HasFDerivAt (rieszForce (d := d) 0) (fderiv ℝ (rieszForce 0) y) (-(-y)) := by
    rwa [neg_neg]
  have h2 : HasFDerivAt (fun v : Pos d => -rieszForce 0 (-v))
      (-((fderiv ℝ (rieszForce 0) y).comp (-ContinuousLinearMap.id ℝ (Pos d)))) (-y) :=
    (hd'.comp (-y) (hasFDerivAt_id (-y)).neg).neg
  rw [← hfun] at h2
  rw [h2.fderiv]
  ext v
  simp

/-- The internal first variation on a member of a two-particle group. -/
theorem intVar_two {n : ℕ} (s : ℝ) (X U : Config d (2 * n)) {a b : Fin 2} (hab : a ≠ b) (i : Fin n) :
    intVar s X U (finProdFinEquiv (a, i)) =
      fderiv ℝ (rieszForce s) ((X (finProdFinEquiv (a, i))).1 - (X (finProdFinEquiv (b, i))).1)
        ((U (finProdFinEquiv (a, i))).1 - (U (finProdFinEquiv (b, i))).1) := by
  unfold intVar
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

/-- The source of the relative variation equation of pair `i`. -/
def relSrc {n : ℕ} (lam : ℝ) (X G U V : Config d (2 * n)) (i : Fin n) : Pos d :=
  (2 * (lam / ((2 * n : ℕ) : ℝ))) •
      (fderiv ℝ (rieszForce 0) ((X (finProdFinEquiv (0, i))).1 - (X (finProdFinEquiv (1, i))).1) -
        fderiv ℝ (rieszForce 0) ((G (finProdFinEquiv (0, i))).1 - (G (finProdFinEquiv (1, i))).1))
      ((V (finProdFinEquiv (0, i))).1 - (V (finProdFinEquiv (1, i))).1) +
    (lam / ((2 * n : ℕ) : ℝ)) • (extVar 0 X U (finProdFinEquiv (0, i)) - extVar 0 X U (finProdFinEquiv (1, i)))

/-- The relative velocity equation: `ε'_rel = 2c DK(x_rel) ∂e + relSrc`. -/
theorem relAccel_eq {n : ℕ} (lam : ℝ) {X G : Config d (2 * n)} (hX : NoCollision X) (hG : IntNoColl G)
    (U V : Config d (2 * n)) (i : Fin n) :
    ((fderiv ℝ (odeField 0 lam) X U (finProdFinEquiv (0, i))).2 -
        (fderiv ℝ (odeField 0 lam) X U (finProdFinEquiv (1, i))).2) -
      ((fderiv ℝ (intField 0 lam) G V (finProdFinEquiv (0, i))).2 -
        (fderiv ℝ (intField 0 lam) G V (finProdFinEquiv (1, i))).2) =
    (2 * (lam / ((2 * n : ℕ) : ℝ))) •
        fderiv ℝ (rieszForce 0) ((X (finProdFinEquiv (0, i))).1 - (X (finProdFinEquiv (1, i))).1)
          (((U (finProdFinEquiv (0, i))).1 - (U (finProdFinEquiv (1, i))).1) -
            ((V (finProdFinEquiv (0, i))).1 - (V (finProdFinEquiv (1, i))).1)) +
      relSrc lam X G U V i := by
  set j₀ : Fin (2 * n) := finProdFinEquiv (0, i)
  set j₁ : Fin (2 * n) := finProdFinEquiv (1, i)
  have hx : (X j₀).1 - (X j₁).1 ≠ 0 :=
    sub_ne_zero.2 (hX j₀ j₁ (fun h => by simpa using (finProdFinEquiv.injective h)))
  have hg : (G j₀).1 - (G j₁).1 ≠ 0 :=
    sub_ne_zero.2 (hG j₀ j₁ (fun h => by simpa using (finProdFinEquiv.injective h))
      (by simp only [j₀, j₁, grpOf_apply]))
  rw [fderiv_odeField_eq_var 0 lam hX, fderiv_odeField_eq_var 0 lam hX, fderiv_intField_eq_var 0 lam hG,
    fderiv_intField_eq_var 0 lam hG]
  simp only
  rw [intVar_two 0 X U (show (0 : Fin 2) ≠ 1 by decide) i, intVar_two 0 X U (show (1 : Fin 2) ≠ 0 by decide) i,
    intVar_two 0 G V (show (0 : Fin 2) ≠ 1 by decide) i, intVar_two 0 G V (show (1 : Fin 2) ≠ 0 by decide) i]
  have e1 : (X j₁).1 - (X j₀).1 = -((X j₀).1 - (X j₁).1) := by abel
  have e2 : (G j₁).1 - (G j₀).1 = -((G j₀).1 - (G j₁).1) := by abel
  have e3 : (U j₁).1 - (U j₀).1 = -((U j₀).1 - (U j₁).1) := by abel
  have e4 : (V j₁).1 - (V j₀).1 = -((V j₀).1 - (V j₁).1) := by abel
  rw [e1, e2, e3, e4, fderiv_kZero_neg hx, fderiv_kZero_neg hg]
  unfold relSrc
  simp only [map_neg, map_sub, sub_apply]
  module

/-- `‖2c DK₀(y) u‖ ≤ Mint(ρ) ‖u‖` for `ρ/2 ≤ ‖y‖` (pair group, `m = 2`). -/
theorem norm_pairCoeff_le {n : ℕ} {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 < ρ) {y : Pos d} (hy : ρ / 2 ≤ ‖y‖)
    (u : Pos d) :
    ‖(2 * (lam / ((2 * n : ℕ) : ℝ))) • fderiv ℝ (rieszForce 0) y u‖ ≤ Mint 0 lam 2 (2 * n) ρ * ‖u‖ := by
  have hρ2 : 0 < ρ / 2 := by linarith
  have hy0 : y ≠ 0 := norm_pos_iff.1 (hρ2.trans_le hy)
  have hc : 0 ≤ lam / ((2 * n : ℕ) : ℝ) := by positivity
  rw [norm_smul, Real.norm_of_nonneg (by positivity), Mint_zero_eq lam 2 (2 * n) hρ]
  have h1 := norm_fderiv_kZero_apply_le hy0 u
  have h2 : (‖y‖ ^ 2)⁻¹ ≤ ((ρ / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hρ2.le hy 2)
  have hu := norm_nonneg u
  calc 2 * (lam / ((2 * n : ℕ) : ℝ)) * ‖fderiv ℝ (rieszForce 0) y u‖
      ≤ 2 * (lam / ((2 * n : ℕ) : ℝ)) * (3 * ((ρ / 2) ^ 2)⁻¹ * ‖u‖) := by
        gcongr
        refine h1.trans ?_
        gcongr
    _ ≤ lam / ((2 * n : ℕ) : ℝ) * ((2 : ℕ) : ℝ) * 6 * ((ρ / 2) ^ 2)⁻¹ * ‖u‖ := by
        have h0 : 0 ≤ lam / ((2 * n : ℕ) : ℝ) * ((ρ / 2) ^ 2)⁻¹ * ‖u‖ := by positivity
        push_cast at h0 ⊢
        nlinarith

/-- **Relative variation comparison, forward on `[0, T]`.** -/
theorem relvar_forward {n : ℕ} {lam T A K ρmin τ : ℝ} (hlam : 0 < lam) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hτ : 0 < τ) (hρmin : 0 < ρmin) {x g ξ ζ : ℝ → Config d (2 * n)} (i : Fin n)
    (hxNC : ∀ t ∈ Icc 0 T, NoCollision (x t)) (hgNC : ∀ t ∈ Icc 0 T, IntNoColl (g t))
    (hξ : ∀ t ∈ Icc 0 T, HasDerivWithinAt ξ (fderiv ℝ (odeField 0 lam) (x t) (ξ t)) (Icc 0 T) t)
    (hζ : ∀ t ∈ Icc 0 T, HasDerivWithinAt ζ (fderiv ℝ (intField 0 lam) (g t) (ζ t)) (Icc 0 T) t)
    (hξ0 : ξ 0 = ζ 0) {ρ : ℝ → ℝ} (hρ : ∀ t ∈ Icc 0 T, ρmin ≤ ρ t)
    (hρx : ∀ t ∈ Icc 0 T,
      ρ t / 2 ≤ ‖(x t (finProdFinEquiv (0, i))).1 - (x t (finProdFinEquiv (1, i))).1‖)
    (hMt : ∀ t ∈ Icc 0 T, t ^ 2 * Mint 0 lam 2 (2 * n) (ρ t) ≤
      1 / 4 + K * t ^ 2 * τ ^ 2 / (τ ^ 2 + t ^ 2) ^ 2)
    (hsrc : ∀ t ∈ Icc 0 T, ‖relSrc lam (x t) (g t) (ξ t) (ζ t) i‖ ≤ A) :
    ∀ t ∈ Icc 0 T,
      ‖((ξ t (finProdFinEquiv (0, i))).1 - (ξ t (finProdFinEquiv (1, i))).1) -
          ((ζ t (finProdFinEquiv (0, i))).1 - (ζ t (finProdFinEquiv (1, i))).1)‖ ≤
        2 * A * Real.exp (K / 2) * t ^ 2 ∧
      ‖((ξ t (finProdFinEquiv (0, i))).2 - (ξ t (finProdFinEquiv (1, i))).2) -
          ((ζ t (finProdFinEquiv (0, i))).2 - (ζ t (finProdFinEquiv (1, i))).2)‖ ≤
        2 * A * Real.exp (K / 2) * t := by
  set j₀ : Fin (2 * n) := finProdFinEquiv (0, i)
  set j₁ : Fin (2 * n) := finProdFinEquiv (1, i)
  set e : Unit → ℝ → Pos d := fun _ t => ((ξ t j₀).1 - (ξ t j₁).1) - ((ζ t j₀).1 - (ζ t j₁).1)
  set ε : Unit → ℝ → Pos d := fun _ t => ((ξ t j₀).2 - (ξ t j₁).2) - ((ζ t j₀).2 - (ζ t j₁).2)
  set ε' : Unit → ℝ → Pos d := fun _ t =>
    ((fderiv ℝ (odeField 0 lam) (x t) (ξ t) j₀).2 - (fderiv ℝ (odeField 0 lam) (x t) (ξ t) j₁).2) -
      ((fderiv ℝ (intField 0 lam) (g t) (ζ t) j₀).2 - (fderiv ℝ (intField 0 lam) (g t) (ζ t) j₁).2)
  have hcomp : ∀ (f : ℝ → Config d (2 * n)) (F : Config d (2 * n)) (t : ℝ) (j : Fin (2 * n)),
      HasDerivWithinAt f F (Icc 0 T) t →
      HasDerivWithinAt (fun t => (f t j).1) (F j).1 (Icc 0 T) t ∧
        HasDerivWithinAt (fun t => (f t j).2) (F j).2 (Icc 0 T) t := by
    intro f F t j h
    rw [hasDerivWithinAt_pi] at h
    exact ⟨(h j).fst, (h j).snd⟩
  have he : ∀ u, ∀ t ∈ Icc 0 T, HasDerivWithinAt (e u) (ε u t) (Icc 0 T) t := by
    intro u t ht
    have h1 := (hcomp ξ _ t j₀ (hξ t ht)).1
    have h2 := (hcomp ξ _ t j₁ (hξ t ht)).1
    have h3 := (hcomp ζ _ t j₀ (hζ t ht)).1
    have h4 := (hcomp ζ _ t j₁ (hζ t ht)).1
    have := (h1.sub h2).sub (h3.sub h4)
    rw [fderiv_odeField_eq_var 0 lam (hxNC t ht), fderiv_odeField_eq_var 0 lam (hxNC t ht),
      fderiv_intField_eq_var 0 lam (hgNC t ht), fderiv_intField_eq_var 0 lam (hgNC t ht)] at this
    exact this
  have hε : ∀ u, ∀ t ∈ Icc 0 T, HasDerivWithinAt (ε u) (ε' u t) (Icc 0 T) t := by
    intro u t ht
    have h1 := (hcomp ξ _ t j₀ (hξ t ht)).2
    have h2 := (hcomp ξ _ t j₁ (hξ t ht)).2
    have h3 := (hcomp ζ _ t j₀ (hζ t ht)).2
    have h4 := (hcomp ζ _ t j₁ (hζ t ht)).2
    exact (h1.sub h2).sub (h3.sub h4)
  have he0 : ∀ u, e u 0 = 0 := fun u => by simp only [e]; rw [hξ0, sub_self]
  have hε0 : ∀ u, ε u 0 = 0 := fun u => by simp only [ε]; rw [hξ0, sub_self]
  have hρ0 : ∀ t ∈ Icc 0 T, 0 < ρ t := fun t ht => hρmin.trans_le (hρ t ht)
  have hboot : ∀ t ∈ Ico 0 T, (∀ k, ‖e k t‖ ≤ 2 * A * Real.exp (K / 2) * t ^ 2 + 1) →
      ∀ u (R : ℝ), (∀ k, ‖e k t‖ ≤ R) →
        ‖ε' u t‖ ≤ A + Mint 0 lam 2 (2 * n) (ρ t) * ‖e u t‖ + 0 * R := by
    intro t ht _ u R _
    have htI : t ∈ Icc 0 T := Ico_subset_Icc_self ht
    have heq : ε' u t = (2 * (lam / ((2 * n : ℕ) : ℝ))) •
        fderiv ℝ (rieszForce 0) ((x t j₀).1 - (x t j₁).1) (e u t) +
        relSrc lam (x t) (g t) (ξ t) (ζ t) i :=
      relAccel_eq lam (hxNC t htI) (hgNC t htI) (ξ t) (ζ t) i
    rw [heq]
    have h1 := norm_pairCoeff_le (n := n) hlam.le (hρ0 t htI) (hρx t htI) (e u t)
    have h2 := hsrc t htI
    have h3 := norm_add_le ((2 * (lam / ((2 * n : ℕ) : ℝ))) •
        fderiv ℝ (rieszForce 0) ((x t j₀).1 - (x t j₁).1) (e u t)) (relSrc lam (x t) (g t) (ξ t) (ζ t) i)
    linarith
  have key := second_order_family (ι := Unit) (e := e) (ε := ε) (ε' := ε') (T := T) (A := A) (L := 0) (K := K)
    (Mmax := Mint 0 lam 2 (2 * n) ρmin) (η := 1) (M := fun _ t => Mint 0 lam 2 (2 * n) (ρ t))
    (τ := fun _ => τ) hA hK le_rfl (fun _ => hτ) one_pos he hε he0 hε0
    (fun _ t ht => Mint_nonneg hlam.le 2 (2 * n) (hρ0 t ht).le le_rfl)
    (fun _ t ht => Mint_anti hlam.le le_rfl 2 (2 * n) hρmin (hρ t ht)) (fun _ => hMt)
    (by rw [zero_mul, zero_mul]; norm_num) hboot
  intro t ht
  exact key () t ht

/-- The isolated first variation commutes with velocity reversal. -/
theorem fderiv_intField_revC {n : ℕ} (lam : ℝ) {G : Config d (2 * n)} (hG : IntNoColl G) (V : Config d (2 * n)) :
    fderiv ℝ (intField 0 lam) (revC G) (revC V) = revC (-(fderiv ℝ (intField 0 lam) G V)) := by
  funext j
  rw [fderiv_intField_apply 0 lam (G := revC G) hG]
  simp only [revC, Pi.neg_apply]
  rw [fderiv_intField_apply 0 lam hG]
  simp

/-- Reversal of the isolated variational equation. -/
theorem hasDerivWithinAt_rev_ivar {n : ℕ} (lam : ℝ) {h : ℝ} {g ζ : ℝ → Config d (2 * n)}
    (hgNC : ∀ t ∈ Icc (-h) h, IntNoColl (g t))
    (hζ : ∀ t ∈ Icc (-h) h, HasDerivWithinAt ζ (fderiv ℝ (intField 0 lam) (g t) (ζ t)) (Icc (-h) h) t) :
    ∀ t ∈ Icc 0 h, HasDerivWithinAt (fun t => revC (ζ (-t)))
      (fderiv ℝ (intField 0 lam) (revC (g (-t))) (revC (ζ (-t)))) (Icc 0 h) t := by
  intro t ht
  have hmaps : MapsTo (fun t : ℝ => -t) (Icc 0 h) (Icc (-h) h) :=
    fun u hu => ⟨by simp only; linarith [hu.1, hu.2], by simp only; linarith [hu.1, hu.2]⟩
  have hmt : -t ∈ Icc (-h) h := hmaps ht
  have hneg : HasDerivWithinAt (fun t : ℝ => -t) (-1) (Icc 0 h) t := (hasDerivAt_neg t).hasDerivWithinAt
  have h1 := (hζ (-t) hmt).scomp t hneg hmaps
  have h2 := (revCLM d (2 * n)).hasFDerivAt.comp_hasDerivWithinAt t h1
  rw [fderiv_intField_revC lam (hgNC (-t) hmt)]
  rw [revCLM_apply, neg_one_smul] at h2
  exact h2

/-- **Relative variation comparison on `[-h, h]`** (forward on `[0, h]`, velocity-reversed on `[-h, 0]`). -/
theorem relvar_twosided {n : ℕ} {lam h A K ρmin τ : ℝ} (hlam : 0 < lam) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hτ : 0 < τ) (hρmin : 0 < ρmin) {x g ξ ζ : ℝ → Config d (2 * n)} (i : Fin n)
    (hxNC : ∀ t ∈ Icc (-h) h, NoCollision (x t)) (hgNC : ∀ t ∈ Icc (-h) h, IntNoColl (g t))
    (hξ : ∀ t ∈ Icc (-h) h, HasDerivWithinAt ξ (fderiv ℝ (odeField 0 lam) (x t) (ξ t)) (Icc (-h) h) t)
    (hζ : ∀ t ∈ Icc (-h) h, HasDerivWithinAt ζ (fderiv ℝ (intField 0 lam) (g t) (ζ t)) (Icc (-h) h) t)
    (hξ0 : ξ 0 = ζ 0) {ρ : ℝ → ℝ} (hρ : ∀ t ∈ Icc (-h) h, ρmin ≤ ρ t)
    (hρx : ∀ t ∈ Icc (-h) h,
      ρ t / 2 ≤ ‖(x t (finProdFinEquiv (0, i))).1 - (x t (finProdFinEquiv (1, i))).1‖)
    (hMt : ∀ t ∈ Icc (-h) h, t ^ 2 * Mint 0 lam 2 (2 * n) (ρ t) ≤
      1 / 4 + K * t ^ 2 * τ ^ 2 / (τ ^ 2 + t ^ 2) ^ 2)
    (hsrc : ∀ t ∈ Icc (-h) h, ‖relSrc lam (x t) (g t) (ξ t) (ζ t) i‖ ≤ A) :
    ∀ t ∈ Icc (-h) h,
      ‖((ξ t (finProdFinEquiv (0, i))).1 - (ξ t (finProdFinEquiv (1, i))).1) -
          ((ζ t (finProdFinEquiv (0, i))).1 - (ζ t (finProdFinEquiv (1, i))).1)‖ ≤
        2 * A * Real.exp (K / 2) * t ^ 2 ∧
      ‖((ξ t (finProdFinEquiv (0, i))).2 - (ξ t (finProdFinEquiv (1, i))).2) -
          ((ζ t (finProdFinEquiv (0, i))).2 - (ζ t (finProdFinEquiv (1, i))).2)‖ ≤
        2 * A * Real.exp (K / 2) * |t| := by
  intro t ht
  have hpos : ∀ s ∈ Icc 0 h, s ∈ Icc (-h) h := fun s hs => ⟨by linarith [hs.1, hs.2], hs.2⟩
  have hneg : ∀ s ∈ Icc 0 h, -s ∈ Icc (-h) h := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1, hs.2]⟩
  by_cases h0 : 0 ≤ t
  · have hsub : Icc 0 h ⊆ Icc (-h) h := fun s hs => hpos s hs
    have hB := relvar_forward (T := h) hlam hA hK hτ hρmin i (fun s hs => hxNC s (hpos s hs))
      (fun s hs => hgNC s (hpos s hs)) (fun s hs => (hξ s (hpos s hs)).mono hsub)
      (fun s hs => (hζ s (hpos s hs)).mono hsub) hξ0 (fun s hs => hρ s (hpos s hs))
      (fun s hs => hρx s (hpos s hs)) (fun s hs => hMt s (hpos s hs)) (fun s hs => hsrc s (hpos s hs))
      t ⟨h0, ht.2⟩
    rw [abs_of_nonneg h0]
    exact hB
  · have hs : -t ∈ Icc 0 h := ⟨by linarith, by linarith [ht.1]⟩
    have hξ0' : (fun s => revC (ξ (-s))) 0 = (fun s => revC (ζ (-s))) 0 := by
      simp only [neg_zero, hξ0]
    have hB := relvar_forward (T := h) (x := fun s => revC (x (-s))) (g := fun s => revC (g (-s)))
      (ξ := fun s => revC (ξ (-s))) (ζ := fun s => revC (ζ (-s))) (ρ := fun s => ρ (-s))
      hlam hA hK hτ hρmin i
      (fun s hs => noCollision_revC (hxNC (-s) (hneg s hs)))
      (fun s hs => hgNC (-s) (hneg s hs))
      (hasDerivWithinAt_rev_var lam hxNC hξ) (hasDerivWithinAt_rev_ivar lam hgNC hζ) hξ0'
      (fun s hs => hρ (-s) (hneg s hs)) (fun s hs => hρx (-s) (hneg s hs))
      (fun s hs => by simpa only [neg_sq] using hMt (-s) (hneg s hs))
      (fun s hs => hsrc (-s) (hneg s hs)) (-t) hs
    simp only [neg_neg, revC, neg_sq] at hB
    rw [abs_of_neg (lt_of_not_ge h0)]
    obtain ⟨hB1, hB2⟩ := hB
    refine ⟨hB1, ?_⟩
    have : -(ξ t (finProdFinEquiv (0, i))).2 - -(ξ t (finProdFinEquiv (1, i))).2 -
        (-(ζ t (finProdFinEquiv (0, i))).2 - -(ζ t (finProdFinEquiv (1, i))).2) =
        -(((ξ t (finProdFinEquiv (0, i))).2 - (ξ t (finProdFinEquiv (1, i))).2) -
          ((ζ t (finProdFinEquiv (0, i))).2 - (ζ t (finProdFinEquiv (1, i))).2)) := by abel
    rw [this, norm_neg] at hB2
    exact hB2

end KineticRiesz.Impl.LaneU.RelVar
