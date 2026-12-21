module

public import KineticRiesz.Impl.LaneD.FieldConv
public import KineticRiesz.Impl.LaneD.IterSymm

/-!
# lem:local, node L2 (§11(c2)): coordinate derivatives of the field functional (lane D)

Source: proof of lem:local, l.9636-9672 (the top-order term `∂^β F = F[∂^β ρ]` that is averaged by
eq:regularavg). For a kernel `g` (FieldConv's hypotheses) and a density `ρ` with all derivatives decaying:

* `iteratedFDeriv_negConv_gradient_apply`: `D^k(-g ⋆ ∇ρ)(x)[m] = -(g ⋆ ∇ρ_m)(x)`, where `ρ_m := D^kρ(·)[m]`.
  This is exactly the integrand shape of L3 (`hL3`/`hL3T`) at `w v`.
* `norm_iteratedFDeriv_iteratedFDeriv`: `‖D^j(D^k f)(x)‖ = ‖D^{j+k} f(x)‖`.
* `norm_iteratedFDeriv_coord_le`: `‖D^j ρ_m x‖ ≤ ‖apply m‖ ‖D^{j+k} ρ x‖`. So `ρ_m` inherits the decay hypotheses
  of L3 from `ρ`.

Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Function

namespace KineticRiesz.Impl.LaneD.FieldDeriv

open KineticRiesz KineticRiesz.LaneA KineticRiesz.Impl.LaneD.FieldConv KineticRiesz.Impl.LaneD.IterSymm
  KineticRiesz.Impl.LaneD.JointCont

/-- Generic isometric transfer, with the spaces explicit (avoids the `Fin`-specialised multilinear
norm instance in rewriting). -/
theorem norm_iteratedFDeriv_of_eq_isometry {E G G' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G']
    (L : G ≃ₗᵢ[ℝ] G') {φ : E → G'} {ψ : E → G} (h : φ = L ∘ ψ) (j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j φ x‖ = ‖iteratedFDeriv ℝ j ψ x‖ := by
  rw [h, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]

/-- `‖D^j(D^k f)(x)‖ = ‖D^{j+k} f(x)‖` for `C^∞` functions. -/
theorem norm_iteratedFDeriv_iteratedFDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) : ∀ (k : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F},
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ∀ x,
        ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f) x‖ = ‖iteratedFDeriv ℝ (j + k) f x‖
  | 0, F, _, _, f, _, x => by
    have h : iteratedFDeriv ℝ 0 f =
        (continuousMultilinearCurryFin0 ℝ E F).symm ∘ f := by
      funext y; ext m; simp
    rw [norm_iteratedFDeriv_of_eq_isometry (G := F)
      (G' := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) F)
      (continuousMultilinearCurryFin0 ℝ E F).symm h j x, Nat.add_zero]
  | k + 1, F, _, _, f, hf, x => by
    have h : iteratedFDeriv ℝ (k + 1) f =
        (continuousMultilinearCurryRightEquiv' ℝ k E F).symm ∘
          iteratedFDeriv ℝ k (fun y => fderiv ℝ f y) := by
      funext y; exact iteratedFDeriv_succ_eq_comp_right
    rw [norm_iteratedFDeriv_of_eq_isometry (G := ContinuousMultilinearMap ℝ (fun _ : Fin k => E) (E →L[ℝ] F))
      (G' := ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => E) F)
      (continuousMultilinearCurryRightEquiv' ℝ k E F).symm h j x,
      norm_iteratedFDeriv_iteratedFDeriv j k (hf.fderiv_right le_rfl) x, ← add_assoc,
      norm_iteratedFDeriv_fderiv]

variable {d : ℕ}

/-- Coordinate derivative of a function on `Pos d`. -/
theorem norm_iteratedFDeriv_coord_le {ρ : Pos d → ℝ} (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ)
    {k : ℕ} (m : Fin k → Pos d) (j : ℕ) (x : Pos d) :
    ‖iteratedFDeriv ℝ j (fun y => iteratedFDeriv ℝ k ρ y m) x‖ ≤
      ‖ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Pos d) ℝ m‖ *
        ‖iteratedFDeriv ℝ (j + k) ρ x‖ := by
  have h : (fun y => iteratedFDeriv ℝ k ρ y m) =
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Pos d) ℝ m) ∘ iteratedFDeriv ℝ k ρ := rfl
  rw [h, ← norm_iteratedFDeriv_iteratedFDeriv j k hρ x]
  exact ContinuousLinearMap.norm_iteratedFDeriv_comp_left _
    ((hρ.iteratedFDeriv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) le_rfl).contDiffAt) (le_top_nat j)

theorem contDiff_coord {ρ : Pos d → ℝ} (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) {k : ℕ}
    (m : Fin k → Pos d) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => iteratedFDeriv ℝ k ρ y m) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Pos d) ℝ m).contDiff.comp
    (hρ.iteratedFDeriv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) le_rfl)

/-- `D^k(∇ρ)(z)[m] = ∇(D^kρ(·)[m])(z)`. -/
theorem iteratedFDeriv_gradient_apply {ρ : Pos d → ℝ} (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ)
    (k : ℕ) (z : Pos d) (m : Fin k → Pos d) :
    iteratedFDeriv ℝ k (gradient ρ) z m = gradient (fun y => iteratedFDeriv ℝ k ρ y m) z := by
  set e := (InnerProductSpace.toDual ℝ (Pos d)).symm.toContinuousLinearEquiv with he
  have hg : gradient ρ = e ∘ fderiv ℝ ρ := rfl
  have hgm : gradient (fun y => iteratedFDeriv ℝ k ρ y m) z =
      e (fderiv ℝ (fun y => iteratedFDeriv ℝ k ρ y m) z) := rfl
  rw [hg, ContinuousLinearEquiv.iteratedFDeriv_comp_left, hgm]
  change e (iteratedFDeriv ℝ k (fderiv ℝ ρ) z m) = _
  congr 1
  have hcoord : HasFDerivAt (fun y => iteratedFDeriv ℝ k ρ y m)
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Pos d) ℝ m).comp
        (fderiv ℝ (iteratedFDeriv ℝ k ρ) z)) z :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Pos d) ℝ m).hasFDerivAt.comp z
      (((hρ.iteratedFDeriv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) le_rfl).differentiable (by simp)) z).hasFDerivAt
  rw [hcoord.fderiv]
  ext h
  have h1 : iteratedFDeriv ℝ k (fderiv ℝ ρ) z m h = iteratedFDeriv ℝ (k + 1) ρ z (Fin.snoc m h) := by
    rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
  have h2 : fderiv ℝ (iteratedFDeriv ℝ k ρ) z h m = iteratedFDeriv ℝ (k + 1) ρ z (Fin.cons h m) := by
    rw [iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
  rw [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply, h2, h1,
    iteratedFDeriv_cons_eq_snoc k hρ z h m]

/-- The top-order identity `D^k(-g ⋆ ∇ρ)(x)[m] = -(g ⋆ ∇ρ_m)(x)`. -/
theorem iteratedFDeriv_negConv_gradient_apply (hd : 1 ≤ d) {g : Pos d → ℝ} (hgm : Measurable g)
    {β c N : ℝ} (hβ : β + 1 < d) (hc : 0 ≤ c) (hg : ∀ y, |g y| ≤ c * (nearOne β y + (1 + ‖y‖)))
    (hN : (d : ℝ) + 1 < N) {ρ : Pos d → ℝ} (hρ : DecayAll N ρ) (k : ℕ) (x : Pos d)
    (m : Fin k → Pos d) :
    iteratedFDeriv ℝ k (fun x => -conv g (gradient ρ) x) x m =
      -conv g (gradient (fun y => iteratedFDeriv ℝ k ρ y m)) x := by
  have hG : DecayAll N (gradient ρ) := by
    have he : gradient ρ = (InnerProductSpace.toDual ℝ (Pos d)).symm ∘ fderiv ℝ ρ := rfl
    have hc' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ ρ) := hρ.1.fderiv_right (by simp)
    refine ⟨?_, fun j => ?_⟩
    · rw [he]; exact (InnerProductSpace.toDual ℝ (Pos d)).symm.contDiff.comp hc'
    · obtain ⟨C, hC⟩ := hρ.2 (j + 1)
      refine ⟨C, fun y => ?_⟩
      rw [he, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, norm_iteratedFDeriv_fderiv]
      exact hC y
  have hneg : (fun x => -conv g (gradient ρ) x) = -conv g (gradient ρ) := rfl
  rw [hneg, iteratedFDeriv_neg_apply, iteratedFDeriv_conv hd hgm hβ hc hg hN k hG,
    neg_apply]
  congr 1
  obtain ⟨C, hC⟩ := hG.2 k
  have hint : Integrable (fun y => g y • iteratedFDeriv ℝ k (gradient ρ) (x - y)) :=
    integrable_conv_integrand hd hgm hβ hc hg hN (hG.1.continuous_iteratedFDeriv (le_top_nat k)) hC x
  have hL := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Pos d) (Pos d) m).integral_comp_comm
    hint
  unfold conv
  refine (hL.symm.trans ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [map_smul, ContinuousMultilinearMap.apply_apply]
  rw [iteratedFDeriv_gradient_apply hρ.1 k (x - y) m]

end KineticRiesz.Impl.LaneD.FieldDeriv
