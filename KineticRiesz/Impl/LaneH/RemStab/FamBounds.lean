module

public import KineticRiesz.Impl.LaneA.LocalSupport
public import KineticRiesz.Impl.LaneD.SpatialDecay
public import KineticRiesz.Impl.LaneD.FieldQuant

/-! # Lane H checked helper: rem:stability node RS5, fork step F5b (constants uniform over the members)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (rem:stability; PRD-H-R14b).
Source: rem:stability l.9859-9868; route PRD-H-R14b.
The RS5 window length must not depend on the member `F j`. These lemmas give constants that depend only on the weighted bounds
`A` (RS4 `stab_bounds` form), never on the function:
* `kin_hasDerivBounds`: the kinetic field `(x, v) ↦ (v, G t x)` has derivative bounds `1 + Cg j` when `‖D^j G t‖ ≤ Cg j`
  (lane A's `kin_isSmoothBddField`, LaneA.LocalSupport, with the constant made explicit);
* `density_deriv_unif`: `‖D^k ρ_g x‖ ≤ C ⟨x⟩^{-(d+2)}` for every smooth `g` with `‖D^i g z‖ ≤ A i ⟨z⟩^{-((d+2)+(d+1))}`
  (lane D's `SpatialDecay.iteratedFDeriv_vint_bound`, applied to the index type of all such `g`);
* `field_deriv_unif`: `‖D^k F[g] x‖ ≤ C` for the same class (lane D's `FieldQuant.norm_iteratedFDeriv_rieszFieldSmooth_le`).
Pure analysis on arbitrary functions; no frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.RemStab

open Set MeasureTheory
open scoped ContDiff
open KineticRiesz KineticRiesz.LaneA.LocalFlow KineticRiesz.LaneA.LocalUniq
open KineticRiesz.Impl.LaneD.SpatialDecay

variable {d : ℕ}

/-- F5b-1. The kinetic field of `G` (no factor `κ`; it is part of `G`) with explicit derivative bounds. -/
theorem kin_hasDerivBounds {G : ℝ → Pos d → Pos d} (hG : IsJC G) {Cg : ℕ → ℝ}
    (hGb : ∀ j : ℕ, ∀ t x, ‖iteratedFDeriv ℝ j (G t) x‖ ≤ Cg j) :
    IsJC (fun t (p : Phase d) => (p.2, G t p.1)) ∧
      HasDerivBounds (fun j => 1 + Cg j) (fun t (p : Phase d) => (p.2, G t p.1)) := by
  let L₁ : Phase d →L[ℝ] Phase d :=
    (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)).comp (ContinuousLinearMap.snd ℝ (Pos d) (Pos d))
  let L₂ : Pos d →L[ℝ] Phase d := ContinuousLinearMap.inr ℝ (Pos d) (Pos d)
  let π : Phase d →L[ℝ] Pos d := ContinuousLinearMap.fst ℝ (Pos d) (Pos d)
  have e : (fun t (p : Phase d) => (p.2, G t p.1)) = fun t p => L₁ p + L₂ (G t (π p)) := by
    funext t p
    refine Prod.ext ?_ ?_ <;> simp [L₁, L₂, π]
  have hA : IsJC (fun (_ : ℝ) (p : Phase d) => L₁ p) := isJC_const L₁.contDiff
  have hB : IsJC (fun t (p : Phase d) => L₂ (G t (π p))) := isJC_clm_comp L₂ (isJC_comp_clm π hG)
  have hJ := isJC_add hA hB
  have hL₁ : ‖L₁‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖ContinuousLinearMap.inl ℝ (Pos d) (Pos d)‖ * ‖ContinuousLinearMap.snd ℝ (Pos d) (Pos d)‖
        ≤ 1 * 1 := mul_le_mul (ContinuousLinearMap.norm_inl_le_one _ _ _)
          (ContinuousLinearMap.norm_snd_le _ _ _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hL₂ : ‖L₂‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one _ _ _
  rw [e]
  refine ⟨hJ, fun j hj t p => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  show ‖iteratedFDeriv ℝ j ((fun p => L₁ p) + fun p => L₂ (G t (π p))) p‖ ≤ _
  rw [iteratedFDeriv_add_apply (f := fun p => L₁ p) (g := fun p => L₂ (G t (π p)))
    (L₁.contDiff.contDiffAt.of_le hj') ((hB.1 t).contDiffAt.of_le hj')]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- linear part
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [← norm_iteratedFDeriv_fderiv]
    have hf : fderiv ℝ (fun p => L₁ p) = fun _ => L₁ := funext fun _ => L₁.fderiv
    rw [hf]
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; rw [norm_iteratedFDeriv_zero]; exact hL₁
    · rw [iteratedFDeriv_const_of_ne (by omega)]
      simp
  refine (L₂.norm_iteratedFDeriv_comp_left (f := fun p => G t (π p))
    ((hG.1 t).comp π.contDiff).contDiffAt hj').trans ?_
  rw [show (fun p => G t (π p)) = G t ∘ π from rfl, π.iteratedFDeriv_comp_right (hG.1 t) p hj']
  have hprod : ∏ _i : Fin j, ‖π‖ ≤ 1 := by
    rw [Finset.prod_const]
    exact pow_le_one₀ (norm_nonneg π) (ContinuousLinearMap.norm_fst_le ℝ _ _)
  have h1 : ‖(iteratedFDeriv ℝ j (G t) (π p)).compContinuousLinearMap fun _ => π‖ ≤ Cg j :=
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      ((mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans (by rw [mul_one]; exact hGb j t (π p)))
  calc ‖L₂‖ * ‖(iteratedFDeriv ℝ j (G t) (π p)).compContinuousLinearMap fun _ => π‖
      ≤ 1 * ‖(iteratedFDeriv ℝ j (G t) (π p)).compContinuousLinearMap fun _ => π‖ :=
        mul_le_mul_of_nonneg_right hL₂ (norm_nonneg _)
    _ ≤ Cg j := by rw [one_mul]; exact h1

/-- The joint weight dominates the product weight. -/
theorem joint_weight_le (z : Phase d) :
    (1 + ‖z‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))) ≤
      (1 + ‖z.1‖) ^ (-(((d + 2 : ℕ) : ℝ))) * (1 + ‖z.2‖) ^ (-((d : ℝ) + 1)) := by
  have h0 : (0 : ℝ) < 1 + ‖z‖ := by positivity
  rw [neg_add, Real.rpow_add h0]
  have hN : -(((d + 2 : ℕ) : ℝ)) ≤ 0 := by
    have : (0 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hd : -((d : ℝ) + 1) ≤ 0 := by
    have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
    linarith
  have e1 : (1 + ‖z‖) ^ (-(((d + 2 : ℕ) : ℝ))) ≤ (1 + ‖z.1‖) ^ (-(((d + 2 : ℕ) : ℝ))) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [norm_fst_le z]) hN
  have e2 : (1 + ‖z‖) ^ (-((d : ℝ) + 1)) ≤ (1 + ‖z.2‖) ^ (-((d : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [norm_snd_le z]) hd
  exact mul_le_mul e1 e2 (by positivity) (by positivity)

/-- F5b-2. Density derivative bounds uniform over the class of phase functions with weighted bounds `A`. -/
theorem density_deriv_unif (A : ℕ → ℝ) (k : ℕ) :
    ∃ C : ℝ, ∀ g : Phase d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g →
      (∀ i : ℕ, ∀ z, ‖iteratedFDeriv ℝ i g z‖ ≤ A i * (1 + ‖z‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)))) →
      ∀ x, ‖iteratedFDeriv ℝ k (spatialDensity g) x‖ ≤ C * (1 + ‖x‖) ^ (-(((d + 2 : ℕ) : ℝ))) := by
  let ι := {g : Phase d → ℝ // ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧
    ∀ i : ℕ, ∀ z, ‖iteratedFDeriv ℝ i g z‖ ≤ A i * (1 + ‖z‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)))}
  have hP : PhaseDecay (((d + 2 : ℕ) : ℝ)) (fun i : ι => i.1) := by
    refine ⟨fun i => i.2.1, fun m => ⟨max (A m) 0, fun i z => ?_⟩⟩
    refine (i.2.2 m z).trans ?_
    have hw : 0 ≤ (1 + ‖z‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))) := by positivity
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hw).trans
      (mul_le_mul_of_nonneg_left (joint_weight_le z) (le_max_right _ _))
  obtain ⟨C, hC⟩ := iteratedFDeriv_vint_bound (d := d) (ι := ι) (Nat.cast_nonneg _) k hP
  exact ⟨C, fun g hg hb x => hC ⟨g, hg, hb⟩ x⟩

/-- F5b-3. Field derivative bounds uniform over the same class. -/
theorem field_deriv_unif {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (A : ℕ → ℝ) (k : ℕ) :
    ∃ C : ℝ, ∀ g : Phase d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k g z‖ ≤ C) →
      (∀ i : ℕ, ∀ z, ‖iteratedFDeriv ℝ i g z‖ ≤ A i * (1 + ‖z‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)))) →
      ∀ x, ‖iteratedFDeriv ℝ k (rieszFieldSmooth s g) x‖ ≤ C := by
  obtain ⟨K, -, hK⟩ := KineticRiesz.Impl.LaneD.FieldQuant.norm_iteratedFDeriv_rieszFieldSmooth_le (d := d) hs
  obtain ⟨C, hC⟩ := density_deriv_unif (d := d) A (k + 1)
  refine ⟨K * C, fun g hg hgd hb x => hK g hg hgd k C (fun y => ?_) x⟩
  have e : (((d + 2 : ℕ) : ℝ)) = (d : ℝ) + 2 := by push_cast; ring
  have h := hC g hg hb y
  rw [e] at h
  exact h

end KineticRiesz.Impl.LaneH.RemStab
