module

public import KineticRiesz.Impl.LaneD.FdBSplit
public import KineticRiesz.Impl.LaneD.LocalKappaFlow

/-!
# lem:local, node L6 (κ → 0), part F: difference of compositions and uniform kinetic bounds (lane F)

Source: proof of lem:local, l.9807-9811 (the densities converge together with their derivatives).
Route PRD-21 (RD-L6).

- `norm_iteratedFDeriv_comp_sub_le` (Faà di Bruno difference): suppose the derivatives of `g` through
  order `n + 1` are bounded by `Gb`, the derivatives of `Y` and `A` of orders `1..n` at `x` are
  bounded by `M`, and their derivatives of orders `0..n` at `x` differ by at most `η`. Then
  `‖D^n (g ∘ Y) x - D^n (g ∘ A) x‖ ≤ K(n, Gb, M) η`.
- `exists_uniform`: finitely many orders share one bound.
- `kinF_hasDerivBounds`: the kinetic field has derivative bounds `1 + κ₀ Cs j` for `|κ| ≤ κ₀`,
  uniform in `κ` (input to A's `gflow_bounds`).

Proof-internal helpers; no frozen statement.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneD.LocalKappa

open Set MeasureTheory Filter Topology
open KineticRiesz KineticRiesz.LaneA.LocalFlow

/-- Finitely many orders share one bound. -/
theorem exists_uniform {P : ℕ → ℝ → Prop} (hmono : ∀ i c c', c ≤ c' → P i c → P i c')
    (h : ∀ i, ∃ c, P i c) (n : ℕ) : ∃ c, ∀ i ≤ n, P i c := by
  induction n with
  | zero =>
    obtain ⟨c, hc⟩ := h 0
    exact ⟨c, fun i hi => by rwa [Nat.le_zero.1 hi]⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨c', hc'⟩ := h (n + 1)
    refine ⟨max c c', fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le hi with h' | h'
    · exact hmono _ _ _ (le_max_left _ _) (hc i (by omega))
    · subst h'
      exact hmono _ _ _ (le_max_right _ _) hc'

section FdB

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem norm_iteratedFDeriv_zero_sub (Y A : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 0 Y x - iteratedFDeriv ℝ 0 A x‖ = ‖Y x - A x‖ := by
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map]

/-- Faà di Bruno difference bound. -/
theorem norm_iteratedFDeriv_comp_sub_le {g : F → G} {Y A : E → F}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hY : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Y)
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A) (n : ℕ) {Gb M η : ℝ} (hM0 : 0 ≤ M)
    (hGb : ∀ l ≤ n + 1, ∀ y, ‖iteratedFDeriv ℝ l g y‖ ≤ Gb) (x : E)
    (hM : ∀ p, 1 ≤ p → p ≤ n →
      ‖iteratedFDeriv ℝ p Y x‖ ≤ M ∧ ‖iteratedFDeriv ℝ p A x‖ ≤ M)
    (hη : ∀ p ≤ n, ‖iteratedFDeriv ℝ p Y x - iteratedFDeriv ℝ p A x‖ ≤ η) :
    ‖iteratedFDeriv ℝ n (g ∘ Y) x - iteratedFDeriv ℝ n (g ∘ A) x‖ ≤
      Fintype.card (OrderedFinpartition n) *
        (Gb * n * (M + 1) ^ n * η + Gb * η * (M + 1) ^ n) := by
  have hGb0 : 0 ≤ Gb := (norm_nonneg _).trans (hGb 0 (Nat.zero_le _) (Y x))
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 (Nat.zero_le _))
  have hYA : ‖Y x - A x‖ ≤ η := by
    have h := hη 0 (Nat.zero_le _)
    rwa [norm_iteratedFDeriv_zero_sub] at h
  have hmv : ∀ l ≤ n, ‖iteratedFDeriv ℝ l g (Y x) - iteratedFDeriv ℝ l g (A x)‖ ≤ Gb * η := by
    intro l hl
    have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := iteratedFDeriv ℝ l g) (C := Gb)
      (fun y _ => (hg.differentiable_iteratedFDeriv
        (by exact_mod_cast WithTop.coe_lt_coe.2 (ENat.natCast_lt_top l)) y))
      (fun y _ => by rw [norm_fderiv_iteratedFDeriv]; exact hGb (l + 1) (by omega) y)
      (mem_univ (A x)) (mem_univ (Y x))
    exact h.trans (mul_le_mul_of_nonneg_left hYA hGb0)
  have hM1 : 1 ≤ M + 1 := by linarith
  rw [KineticRiesz.Impl.LaneD.FdBSplit.iteratedFDeriv_comp_eq_sum hg hY,
    KineticRiesz.Impl.LaneD.FdBSplit.iteratedFDeriv_comp_eq_sum hg hA, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ c : OrderedFinpartition n,
      ‖c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length g (Y x))
          (fun i => iteratedFDeriv ℝ (c.partSize i) Y x) -
        c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length g (A x))
          (fun i => iteratedFDeriv ℝ (c.partSize i) A x)‖ ≤
        Gb * n * (M + 1) ^ n * η + Gb * η * (M + 1) ^ n := by
    intro c
    refine (c.norm_compAlongOrderedFinpartition_sub_compAlongOrderedFinpartition_le _ _ _ _).trans ?_
    have hl : c.length ≤ n := c.length_le
    have hp : ∀ i, 1 ≤ c.partSize i ∧ c.partSize i ≤ n := fun i =>
      ⟨c.partSize_pos i, c.partSize_le i⟩
    have hg1 : ‖(fun i => iteratedFDeriv ℝ (c.partSize i) Y x)‖ ≤ M :=
      (pi_norm_le_iff_of_nonneg hM0).2 fun i => (hM _ (hp i).1 (hp i).2).1
    have hg2 : ‖(fun i => iteratedFDeriv ℝ (c.partSize i) A x)‖ ≤ M :=
      (pi_norm_le_iff_of_nonneg hM0).2 fun i => (hM _ (hp i).1 (hp i).2).2
    have hg12 : ‖(fun i => iteratedFDeriv ℝ (c.partSize i) Y x) -
        (fun i => iteratedFDeriv ℝ (c.partSize i) A x)‖ ≤ η :=
      (pi_norm_le_iff_of_nonneg hη0).2 fun i => by
        simpa only [Pi.sub_apply] using hη _ (hp i).2
    have hmax : max ‖(fun i => iteratedFDeriv ℝ (c.partSize i) Y x)‖
        ‖(fun i => iteratedFDeriv ℝ (c.partSize i) A x)‖ ^ (c.length - 1) ≤ (M + 1) ^ n :=
      (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _))
        (max_le (by linarith) (by linarith)) _).trans (pow_le_pow_right₀ hM1 (by omega))
    have hprod : ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) A x‖ ≤ (M + 1) ^ n := by
      calc ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) A x‖ ≤ ∏ _i : Fin c.length, (M + 1) :=
            Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
              (fun i _ => by linarith [(hM _ (hp i).1 (hp i).2).2])
        _ = (M + 1) ^ c.length := by simp
        _ ≤ (M + 1) ^ n := pow_le_pow_right₀ hM1 hl
    have hf1 : ‖iteratedFDeriv ℝ c.length g (Y x)‖ ≤ Gb := hGb _ (by omega) _
    have hln : (c.length : ℝ) ≤ n := by exact_mod_cast hl
    have hMn : 0 ≤ (M + 1) ^ n := pow_nonneg (by linarith) _
    refine add_le_add ?_ ?_
    · refine mul_le_mul (mul_le_mul (mul_le_mul hf1 hln (Nat.cast_nonneg _) hGb0) hmax
        (pow_nonneg (le_max_of_le_left (norm_nonneg _)) _)
        (mul_nonneg hGb0 (Nat.cast_nonneg _))) hg12 (norm_nonneg _)
        (mul_nonneg (mul_nonneg hGb0 (Nat.cast_nonneg _)) hMn)
    · exact mul_le_mul (hmv _ hl) hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        (mul_nonneg hGb0 hη0)
  refine (Finset.sum_le_sum fun c _ => hterm c).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end FdB

section Kin

variable {d : ℕ}

/-- Derivative bounds of the kinetic field, uniform in `|κ| ≤ κ₀`. -/
theorem kinF_hasDerivBounds {F : ℝ → Pos d → Pos d} (hF : IsJC F) {Cs : ℕ → ℝ}
    (hCs : ∀ j t x, ‖iteratedFDeriv ℝ j (F t) x‖ ≤ Cs j) {κ κ₀ : ℝ} (hκ : |κ| ≤ κ₀) :
    HasDerivBounds (fun j => 1 + κ₀ * Cs j) (kinF κ F) := by
  let L₁ : Phase d →L[ℝ] Phase d :=
    (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)).comp (ContinuousLinearMap.snd ℝ (Pos d) (Pos d))
  let L₂ : Pos d →L[ℝ] Phase d := κ • ContinuousLinearMap.inr ℝ (Pos d) (Pos d)
  let π : Phase d →L[ℝ] Pos d := ContinuousLinearMap.fst ℝ (Pos d) (Pos d)
  have e : kinF κ F = fun t p => L₁ p + L₂ (F t (π p)) := by
    funext t p
    refine Prod.ext ?_ ?_ <;> simp [kinF, L₁, L₂, π]
  have hB : IsJC (fun t (p : Phase d) => L₂ (F t (π p))) := isJC_clm_comp L₂ (isJC_comp_clm π hF)
  have hL₁ : ‖L₁‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul
      (ContinuousLinearMap.norm_inl_le_one ℝ _ _) (ContinuousLinearMap.norm_snd_le ℝ _ _)
      (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
  have hL₂ : ‖L₂‖ ≤ κ₀ := by
    refine (norm_smul_le κ (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))).trans ?_
    rw [Real.norm_eq_abs]
    calc |κ| * ‖ContinuousLinearMap.inr ℝ (Pos d) (Pos d)‖ ≤ |κ| * 1 :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inr_le_one ℝ _ _) (abs_nonneg κ)
      _ ≤ κ₀ := by rw [mul_one]; exact hκ
  intro j hj t p
  have hCj0 : 0 ≤ Cs j := (norm_nonneg _).trans (hCs j t 0)
  have hj' : (j : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  rw [e]
  show ‖iteratedFDeriv ℝ j ((fun p => L₁ p) + fun p => L₂ (F t (π p))) p‖ ≤ _
  rw [iteratedFDeriv_add_apply (f := fun p => L₁ p) (g := fun p => L₂ (F t (π p)))
    (L₁.contDiff.contDiffAt.of_le hj') ((hB.1 t).contDiffAt.of_le hj')]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [← norm_iteratedFDeriv_fderiv]
    have hf : fderiv ℝ (fun p => L₁ p) = fun _ => L₁ := funext fun _ => L₁.fderiv
    rw [hf]
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; rw [norm_iteratedFDeriv_zero]; exact hL₁
    · rw [iteratedFDeriv_const_of_ne (by omega)]
      simp
  refine (L₂.norm_iteratedFDeriv_comp_left (f := fun p => F t (π p))
    ((hF.1 t).comp π.contDiff).contDiffAt hj').trans ?_
  have hπ : ‖iteratedFDeriv ℝ j (fun p => F t (π p)) p‖ ≤ Cs j := by
    rw [show (fun p => F t (π p)) = F t ∘ π from rfl, π.iteratedFDeriv_comp_right (hF.1 t) p hj']
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hprod : ∏ _i : Fin j, ‖π‖ ≤ 1 := by
      rw [Finset.prod_const]
      exact pow_le_one₀ (norm_nonneg π) (ContinuousLinearMap.norm_fst_le ℝ _ _)
    calc ‖iteratedFDeriv ℝ j (F t) (π p)‖ * ∏ _i : Fin j, ‖π‖
        ≤ ‖iteratedFDeriv ℝ j (F t) (π p)‖ * 1 := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ ≤ Cs j := by rw [mul_one]; exact hCs j t (π p)
  exact mul_le_mul hL₂ hπ (norm_nonneg _) ((abs_nonneg κ).trans hκ)

end Kin

end KineticRiesz.Impl.LaneD.LocalKappa
