module

public import KineticRiesz.LaneG.PerturbCore

/-!
# lem:perturb provider, piece P6a: one sample size `n`, from orbit data to the lemma's conclusions

Consumer: `lem_perturb` assembly (pairs `m = 2`, triples `m = 3`). Inputs are the per-group facts of
the isolated orbits on `[-h, h]` (P3) and the external bounds (P2) at this `n`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Perturb

open Set Filter Topology KineticRiesz.LaneG

variable {d m n : ℕ} {s lam T A K B ρmin : ℝ}

theorem grpConfig_coreHyp {τ₀ : Fin n → ℝ} {C P : Fin n → Pos d} {w : Fin n → ℝ → Config d m}
    {ρ : Fin n → ℝ → ℝ} (hτ₀ : ∀ i, 0 < τ₀ i)
    (hw : ∀ i, IsGroupOrbit s (lam / (m * n : ℕ)) (w i))
    (hρ : ∀ i, ∀ t ∈ Icc (-T) T, ρmin ≤ ρ i t)
    (hint : ∀ i, ∀ t ∈ Icc (-T) T, ∀ a b : Fin m, a ≠ b → ρ i t ≤ ‖(w i t a).1 - (w i t b).1‖)
    (hMt : ∀ i, ∀ t ∈ Icc (-T) T, t ^ 2 * Mint s lam m (m * n) (ρ i t) ≤
      1 / 4 + K * t ^ 2 * τ₀ i ^ 2 / (τ₀ i ^ 2 + t ^ 2) ^ 2)
    (hsm : ∀ i, ∀ t ∈ Icc (-T) T, 2 * A * Real.exp (K / 2) * t ^ 2 ≤ ρ i t / 8)
    (hsmB : 2 * A * Real.exp (K / 2) * T ^ 2 ≤ B / 4)
    (hdisp : ∀ i, ∀ t ∈ Icc (-T) T, ∀ a, ‖t • P i + (w i t a).1‖ ≤ B / 2)
    (hext : ∀ X : Config d (m * n), (∀ j, ‖(X j).1 - C (grpOf j)‖ ≤ B) →
      ∀ j, ‖(lam / (m * n : ℕ)) • extForce s X j‖ ≤ A) :
    CoreHyp s lam T A K B ρmin τ₀ C (grpConfig C P w) ρ where
  hτ₀ := hτ₀
  hg := grpConfig_hasDerivAt hw
  hρ := hρ
  hρint := by
    intro t ht j j' hj hg
    obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective j
    rw [grpOf_apply] at hg ⊢
    rw [grpOf_eq_iff hg] at hj ⊢
    rw [grpConfig_fst, grpConfig_fst]
    have hab : (finProdFinEquiv.symm j').1 ≠ a := fun h => hj (by rw [h])
    have := hint i t ht a _ (Ne.symm hab)
    convert this using 2
    abel
  hMt := hMt
  hsm := hsm
  hsmB := hsmB
  hdisp := by
    intro t ht j
    obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective j
    rw [grpOf_apply, grpConfig_fst]
    have := hdisp i t ht a
    convert this using 2
    abel
  hext := hext

/-- Part 1 of lem:perturb at one `n`: existence, uniqueness and eq:motion on `[-T, T]`. -/
theorem fixed_motion {τ₀ : Fin n → ℝ} {C P : Fin n → Pos d} {w : Fin n → ℝ → Config d m}
    {ρ : Fin n → ℝ → ℝ} (hs : 0 ≤ s) (hlam : 0 < lam) (hA : 0 ≤ A) (hK : 0 ≤ K) (hB : 0 < B)
    (hρmin : 0 < ρmin) (hT : 0 ≤ T) (H : CoreHyp s lam T A K B ρmin τ₀ C (grpConfig C P w) ρ)
    (hsepC : ∀ i l, i ≠ l → 4 * B ≤ ‖C i - C l‖) {Lc : ℝ} (hLc : 0 ≤ Lc)
    (hLT : Lc * T ^ 2 * Real.exp (K / 2) ≤ 1 / 4)
    (hextL : ∀ X X' : Config d (m * n), (∀ j, ‖(X j).1 - C (grpOf j)‖ ≤ B) →
      (∀ j, ‖(X' j).1 - C (grpOf j)‖ ≤ B) →
      ∀ j, ‖(lam / (m * n : ℕ)) • (extForce s X j - extForce s X' j)‖ ≤
        Lc * ⨆ k, ‖(X k).1 - (X' k).1‖) :
    ∃ x : ℝ → Config d (m * n),
      IsCFSolutionIcc (odeField s lam) (-T) T (grpConfig C P w 0) x ∧
      (∀ x', IsCFSolutionIcc (odeField s lam) (-T) T (grpConfig C P w 0) x' →
        ∀ t ∈ Icc (-T) T, x' t = x t) ∧
      ∀ t ∈ Icc (-T) T, ∀ j,
        ‖(x t j).1 - (grpConfig C P w t j).1‖ ≤ 2 * A * Real.exp (K / 2) * t ^ 2 ∧
        ‖(x t j).2 - (grpConfig C P w t j).2‖ ≤ 2 * A * Real.exp (K / 2) * |t| := by
  obtain ⟨x, hx⟩ := core_exists hs hlam hA hK hB hρmin H hT
    (fun j j' h => hsepC _ _ h)
  refine ⟨x, hx, fun x' hx' => core_unique hs hlam hA hK hB hρmin H hLc hLT hextL hT hx hx', ?_⟩
  exact core_motion hs hlam hA hK hB hρmin H (le_refl _) (by linarith) hT le_rfl hx.1 hx.2.2

/-- Part 2 of lem:perturb at one `n`: the Lipschitz bound in the normalized form of the statement. -/
theorem fixed_lip {τ₀ : Fin n → ℝ} {C P C' P' : Fin n → Pos d} {w : Fin n → ℝ → Config d m}
    {ρ : Fin n → ℝ → ℝ} (hs : 0 ≤ s) (hlam : 0 < lam) (hA : 0 ≤ A) (hK : 0 ≤ K) (hB : 0 < B)
    (hρmin : 0 < ρmin) (hT : 0 < T) (H : CoreHyp s lam T A K B ρmin τ₀ C (grpConfig C P w) ρ)
    (H' : CoreHyp s lam T A K B ρmin τ₀ C' (grpConfig C' P' w) ρ) {Lc : ℝ} (hLc : 0 ≤ Lc)
    (hLT : Lc * T ^ 2 * Real.exp (K / 2) ≤ 1 / 4)
    (hextL : ∀ X X' : Config d (m * n), (∀ j, ‖(X j).1 - C (grpOf j)‖ ≤ B) →
      (∀ j, ‖(X' j).1 - C' (grpOf j)‖ ≤ B) →
      ∀ j, ‖(lam / (m * n : ℕ)) • (extForce s X j - extForce s X' j)‖ ≤
        Lc * ⨆ k, ‖(X k).1 - (X' k).1‖)
    {x x' : ℝ → Config d (m * n)}
    (hx : IsCFSolutionIcc (odeField s lam) (-T) T (grpConfig C P w 0) x)
    (hx' : IsCFSolutionIcc (odeField s lam) (-T) T (grpConfig C' P' w 0) x') :
    ∀ t ∈ Icc (-T) T, ∀ j,
      max (‖((x t j).1 - (grpConfig C P w t j).1) - ((x' t j).1 - (grpConfig C' P' w t j).1)‖ / T)
          ‖((x t j).2 - (grpConfig C P w t j).2) - ((x' t j).2 - (grpConfig C' P' w t j).2)‖ ≤
        4 * Lc * Real.exp (K / 2) * T ^ 2 *
          ⨆ i, max (‖C i - C' i‖ / T) ‖P i - P' i‖ := by
  set D₀ := ⨆ i, max (‖C i - C' i‖ / T) ‖P i - P' i‖
  have hbdd : BddAbove (Set.range fun i => max (‖C i - C' i‖ / T) ‖P i - P' i‖) :=
    (Set.finite_range _).bddAbove
  have hD₀ : 0 ≤ D₀ := Real.iSup_nonneg fun i => le_max_of_le_right (norm_nonneg _)
  have hgD : ∀ t ∈ Icc (-T) T, ∀ k,
      ‖(grpConfig C P w t k).1 - (grpConfig C' P' w t k).1‖ ≤ 2 * T * D₀ := by
    intro t ht k
    obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective k
    rw [grpConfig_fst, grpConfig_fst]
    have hi := le_ciSup hbdd i
    have h1 : ‖C i - C' i‖ ≤ T * D₀ := by
      have := (le_max_left _ _).trans hi
      rw [div_le_iff₀ hT] at this; linarith
    have h2 : ‖P i - P' i‖ ≤ D₀ := (le_max_right _ _).trans hi
    have hta : |t| ≤ T := abs_le.2 ⟨ht.1, ht.2⟩
    have : C i + t • P i + (w i t a).1 - (C' i + t • P' i + (w i t a).1) =
        (C i - C' i) + t • (P i - P' i) := by rw [smul_sub]; abel
    rw [this]
    calc _ ≤ ‖C i - C' i‖ + |t| * ‖P i - P' i‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs]
      _ ≤ T * D₀ + T * D₀ := by gcongr
      _ = 2 * T * D₀ := by ring
  have L := core_lip hs hlam hA hK hB hρmin H H' hLc (by positivity) hLT
    (fun t _ j j' hg => by
      obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective j
      rw [grpOf_apply] at hg
      rw [grpOf_eq_iff hg, grpConfig_fst, grpConfig_fst, grpConfig_fst, grpConfig_fst]
      abel)
    hgD hextL (le_refl _) (by linarith) hT.le le_rfl hx.1 hx'.1 hx.2.2 hx'.2.2
  intro t ht j
  obtain ⟨h1, h2⟩ := L t ht j
  have hta : |t| ≤ T := abs_le.2 ⟨ht.1, ht.2⟩
  have ht2 : t ^ 2 ≤ T ^ 2 := by rw [← sq_abs]; gcongr
  have hE : 0 ≤ Real.exp (K / 2) := (Real.exp_pos _).le
  refine max_le ?_ ?_
  · rw [div_le_iff₀ hT]
    refine h1.trans ?_
    have : 0 ≤ 2 * (Lc * (2 * T * D₀)) * Real.exp (K / 2) := by positivity
    calc 2 * (Lc * (2 * T * D₀)) * Real.exp (K / 2) * t ^ 2
        ≤ 2 * (Lc * (2 * T * D₀)) * Real.exp (K / 2) * T ^ 2 := by gcongr
      _ = 4 * Lc * Real.exp (K / 2) * T ^ 2 * D₀ * T := by ring
  · refine h2.trans ?_
    have : 0 ≤ 2 * (Lc * (2 * T * D₀)) * Real.exp (K / 2) := by positivity
    calc 2 * (Lc * (2 * T * D₀)) * Real.exp (K / 2) * |t|
        ≤ 2 * (Lc * (2 * T * D₀)) * Real.exp (K / 2) * T := by gcongr
      _ = 4 * Lc * Real.exp (K / 2) * T ^ 2 * D₀ := by ring

end KineticRiesz.Impl.LaneG.Perturb
