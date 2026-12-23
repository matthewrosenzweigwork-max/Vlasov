module

public import KineticRiesz.Impl.LaneG.FailFlowE1

/-!
# th:failure (iv), node Fiv5b-3c: the second-variation comparison (E2), source l.6582-6590

Second variations `χ = ∂²x`, `ω = ∂²g` solve `χ' = D(odeField)(x) χ + S_x`, `ω' = D(intField)(g) ω + S_g`
(`FailFlowParam.hasDerivAt_param2_flow`: the sources are `D²F[∂x, ∂x]`), with `χ(0) = ω(0)`.
The position components of the sources agree (the position field is linear), and the velocity components differ
by the source's second-order terms `CM(N⁴|e| + N²|∂e| + |∂e|²/|y|)` plus the external quadratic term, all bounded by
the constant `A₂` with the E1 output (PRD-54 C2, C3: the quadratic part is in `A₂`, not in `L`).
The linear part is exactly as in E1 (`Mint` coefficient C1, external row constant `L` C3), comparison by the
staged `second_order_family`, forward on `[0,T]` (C4).

UNCONDITIONAL on numerical inputs. Author F. Consumers: Fiv5d, Fiv5g.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open Set KineticRiesz KineticRiesz.Impl.LaneG.Perturb

variable {d : ℕ}

/-- **Fiv5b-3c (E2 comparison, l.6582-6590), group by group.** Second variations `χ` of the exact motion `x`
and `ω` of the isolated motion `g`, equal initial data, with source terms `Sx`, `Sg`. `A₁` bounds the internal
cancellation term, `A₂` the difference of the velocity sources (consumer: C2/C3 with E1), `L` is the external
row constant, `Z₂` bounds the isolated position second variations. Barrier coefficient `Mint 0 lam m N (ρ i t)` (C1). -/
theorem var2_bound {m n : ℕ} {lam T A₁ A₂ L Z₂ K ρmin : ℝ} (hlam : 0 < lam) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hL : 0 ≤ L) (hZ₂ : 0 ≤ Z₂) (hK : 0 ≤ K) {τ₀ : Fin n → ℝ} (hτ₀ : ∀ i, 0 < τ₀ i) (hρmin : 0 < ρmin)
    {x g χ ω Sx Sg : ℝ → Config d (m * n)} (hχ0 : χ 0 = ω 0)
    (hxNC : ∀ t ∈ Icc 0 T, NoCollision (x t)) (hgNC : ∀ t ∈ Icc 0 T, IntNoColl (g t))
    (hχ : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt χ (fderiv ℝ (odeField 0 lam) (x t) (χ t) + Sx t) (Icc 0 T) t)
    (hω : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt ω (fderiv ℝ (intField 0 lam) (g t) (ω t) + Sg t) (Icc 0 T) t)
    (hSpos : ∀ t ∈ Icc 0 T, ∀ j, (Sx t j).1 = (Sg t j).1)
    (hSvel : ∀ t ∈ Icc 0 T, ∀ j, ‖(Sx t j).2 - (Sg t j).2‖ ≤ A₂)
    {ρ : Fin n → ℝ → ℝ} (hρ : ∀ i, ∀ t ∈ Icc 0 T, ρmin ≤ ρ i t)
    (hsx : ∀ t ∈ Icc 0 T, ∀ j j', j' ≠ j → grpOf j' = grpOf j →
      ρ (grpOf j) t / 2 ≤ ‖(x t j).1 - (x t j').1‖)
    (hMt : ∀ i, ∀ t ∈ Icc 0 T, t ^ 2 * Mint 0 lam m (m * n) (ρ i t) ≤
      1 / 4 + K * t ^ 2 * τ₀ i ^ 2 / (τ₀ i ^ 2 + t ^ 2) ^ 2)
    (hLT : L * T ^ 2 * Real.exp (K / 2) ≤ 1 / 4)
    (hint : ∀ t ∈ Icc 0 T, ∀ j, ‖(lam / (m * n : ℕ)) •
      ∑ j' ∈ Finset.univ.filter (fun j' => j' ≠ j ∧ grpOf j' = grpOf j),
        (fderiv ℝ (rieszForce 0) ((x t j).1 - (x t j').1) - fderiv ℝ (rieszForce 0) ((g t j).1 - (g t j').1))
          ((ω t j).1 - (ω t j').1)‖ ≤ A₁)
    (hext : ∀ t ∈ Icc 0 T, ∀ j,
      ‖(lam / (m * n : ℕ)) • extVar 0 (x t) (χ t) j‖ ≤ L * ⨆ k, ‖(χ t k).1‖)
    (hωb : ∀ t ∈ Icc 0 T, ∀ k, ‖(ω t k).1‖ ≤ Z₂) :
    ∀ t ∈ Icc 0 T, ∀ j,
      ‖(χ t j).1 - (ω t j).1‖ ≤ 2 * (A₁ + A₂ + L * Z₂) * Real.exp (K / 2) * t ^ 2 ∧
      ‖(χ t j).2 - (ω t j).2‖ ≤ 2 * (A₁ + A₂ + L * Z₂) * Real.exp (K / 2) * t := by
  set c : ℝ := lam / (m * n : ℕ) with hcdef
  have hc : 0 ≤ c := by positivity
  set F : Fin m × Fin n → Fin (m * n) := fun p => finProdFinEquiv p
  set e : Fin n → ℝ → (Fin m → Pos d) := fun i t a => (χ t (F (a, i))).1 - (ω t (F (a, i))).1
  set ε : Fin n → ℝ → (Fin m → Pos d) := fun i t a => (χ t (F (a, i))).2 - (ω t (F (a, i))).2
  set ε' : Fin n → ℝ → (Fin m → Pos d) := fun i t a =>
    (c • (intVar 0 (x t) (χ t) (F (a, i)) + extVar 0 (x t) (χ t) (F (a, i))) + (Sx t (F (a, i))).2) -
      (c • intVar 0 (g t) (ω t) (F (a, i)) + (Sg t (F (a, i))).2)
  have hD : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => χ t - ω t)
      ((fderiv ℝ (odeField 0 lam) (x t) (χ t) + Sx t) - (fderiv ℝ (intField 0 lam) (g t) (ω t) + Sg t))
      (Icc 0 T) t :=
    fun t ht => (hχ t ht).sub (hω t ht)
  have he : ∀ i, ∀ t ∈ Icc 0 T, HasDerivWithinAt (e i) (ε i t) (Icc 0 T) t := by
    intro i t ht
    have := (hasDerivWithinAt_grp (hD t ht) i).1
    convert this using 1
    funext a
    simp only [ε, F, Pi.sub_apply, Pi.add_apply, Prod.fst_sub, Prod.fst_add,
      fderiv_odeField_eq_var _ _ (hxNC t ht), fderiv_intField_eq_var _ _ (hgNC t ht),
      hSpos t ht]
    abel
  have hε : ∀ i, ∀ t ∈ Icc 0 T, HasDerivWithinAt (ε i) (ε' i t) (Icc 0 T) t := by
    intro i t ht
    have := (hasDerivWithinAt_grp (hD t ht) i).2
    convert this using 1
    funext a
    simp only [ε', F, Pi.sub_apply, Pi.add_apply, Prod.snd_sub, Prod.snd_add,
      fderiv_odeField_eq_var _ _ (hxNC t ht), fderiv_intField_eq_var _ _ (hgNC t ht), c]
  have he0 : ∀ i, e i 0 = 0 := fun i => by funext a; simp [e, hχ0]
  have hε0 : ∀ i, ε i 0 = 0 := fun i => by funext a; simp [ε, hχ0]
  have hρpos : ∀ i, ∀ t ∈ Icc 0 T, 0 < ρ i t := fun i t ht => hρmin.trans_le (hρ i t ht)
  have hej : ∀ t j, ‖(χ t j).1 - (ω t j).1‖ ≤ ‖e (grpOf j) t‖ := fun t j => by
    have := norm_le_pi_norm (e (grpOf j) t) (finProdFinEquiv.symm j).1
    simpa only [e, F, finProd_grpOf] using this
  have hεj : ∀ t j, ‖(χ t j).2 - (ω t j).2‖ ≤ ‖ε (grpOf j) t‖ := fun t j => by
    have := norm_le_pi_norm (ε (grpOf j) t) (finProdFinEquiv.symm j).1
    simpa only [ε, F, finProd_grpOf] using this
  have main := second_order_family (M := fun i t => Mint 0 lam m (m * n) (ρ i t))
    (Mmax := Mint 0 lam m (m * n) ρmin) (A := A₁ + A₂ + L * Z₂) (L := L) (η := 1) (by positivity) hK hL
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
      (χ t j').1 - (ω t j').1 = e i t (finProdFinEquiv.symm j').1 := fun j' hj' => by
    rw [hgj] at hj'
    simp only [e, F]
    rw [← grpOf_eq_iff hj']
  have hlin : ‖c • intVar 0 (x t) (χ t - ω t) (F (a, i))‖ ≤ Mint 0 lam m (m * n) (ρ i t) * ‖e i t‖ := by
    refine norm_intVar_le hlam.le (x t) (χ t - ω t) (F (a, i)) hρt (norm_nonneg _)
      (fun j' hj hg => by have := hsx t htI _ j' hj hg; rwa [hgj] at this) ?_
    intro j' hj' hg'
    simp only [Pi.sub_apply, Prod.fst_sub]
    rw [hrep j' hg', show (χ t (F (a, i))).1 - (ω t (F (a, i))).1 = e i t a from rfl]
    have := norm_sub_le (e i t a) (e i t (finProdFinEquiv.symm j').1)
    linarith [hea a, hea (finProdFinEquiv.symm j').1]
  have hsup : (⨆ k, ‖(χ t k).1‖) ≤ Z₂ + R := by
    refine Real.iSup_le (fun k => ?_) (by positivity)
    have : (χ t k).1 = (ω t k).1 + ((χ t k).1 - (ω t k).1) := by abel
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add (hωb t htI k) ((hej t k).trans (hR _)))
  have hsplit : ε' i t a = c • intVar 0 (x t) (χ t - ω t) (F (a, i)) +
      c • ∑ j' ∈ Finset.univ.filter (fun j' => j' ≠ F (a, i) ∧ grpOf j' = grpOf (F (a, i))),
        (fderiv ℝ (rieszForce 0) ((x t (F (a, i))).1 - (x t j').1) -
          fderiv ℝ (rieszForce 0) ((g t (F (a, i))).1 - (g t j').1))
          ((ω t (F (a, i))).1 - (ω t j').1) + c • extVar 0 (x t) (χ t) (F (a, i)) +
      ((Sx t (F (a, i))).2 - (Sg t (F (a, i))).2) := by
    have h := congrArg (c • ·) (intVar_sub_eq 0 (x t) (g t) (χ t) (ω t) (F (a, i)))
    simp only [smul_add, smul_sub] at h
    simp only [ε', smul_add]
    rw [← h]
    abel
  rw [hsplit]
  calc _ ≤ ‖c • intVar 0 (x t) (χ t - ω t) (F (a, i))‖ +
        ‖c • ∑ j' ∈ Finset.univ.filter (fun j' => j' ≠ F (a, i) ∧ grpOf j' = grpOf (F (a, i))),
          (fderiv ℝ (rieszForce 0) ((x t (F (a, i))).1 - (x t j').1) -
            fderiv ℝ (rieszForce 0) ((g t (F (a, i))).1 - (g t j').1))
            ((ω t (F (a, i))).1 - (ω t j').1)‖ + ‖c • extVar 0 (x t) (χ t) (F (a, i))‖ +
        ‖(Sx t (F (a, i))).2 - (Sg t (F (a, i))).2‖ :=
        (norm_add_le _ _).trans (add_le_add norm_add₃_le le_rfl)
    _ ≤ Mint 0 lam m (m * n) (ρ i t) * ‖e i t‖ + A₁ + L * (Z₂ + R) + A₂ :=
        add_le_add (add_le_add (add_le_add hlin (hint t htI _))
          ((hext t htI _).trans (mul_le_mul_of_nonneg_left hsup hL))) (hSvel t htI _)
    _ = A₁ + A₂ + L * Z₂ + Mint 0 lam m (m * n) (ρ i t) * ‖e i t‖ + L * R := by ring

end KineticRiesz.Impl.LaneG.FailEnt
