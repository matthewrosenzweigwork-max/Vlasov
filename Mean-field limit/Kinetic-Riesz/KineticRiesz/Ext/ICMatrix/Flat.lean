module
public import KineticRiesz.Ext.ICMatrix.Coordinates
public import KineticRiesz.Ext.ICProof.Dual

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory KineticRiesz KineticRiesz.Impl.LaneI.X7gIC3
open scoped ENNReal ContDiff
namespace KineticRiesz.Pro.IC
variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin (d+1))
local notation "Mat" => Matrix (Fin (d+1)) (Fin (d+1)) ℝ

/-- The weak row-divergence pairing in product coordinates agrees with the pairing
in Euclidean coordinates. Only the test is differentiated. -/
theorem icST_pair (A : ℝ × Pos d → Mat) (F : X → X) (hF : ContDiff ℝ ∞ F) :
    rowDivPair A (fun p i => F ((icST d).symm p) i) = ∫ x, icTrace (A ∘ icST d) F x := by
  unfold rowDivPair
  rw [← (icST_volume d).integral_comp (icST_emb d)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hi : ContDiff ℝ ∞ (fun z => F z i) :=
    (EuclideanSpace.proj i : X →L[ℝ] ℝ).contDiff.comp hF
  congr 1
  change fderiv ℝ ((fun z => F z i) ∘ (icST d).symm) (icST d x) (dirST j) = _
  rw [fderiv_comp _ (hi.differentiable (by simp) _) (icST d).symm.differentiableAt,
    (icST d).symm.fderiv,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  change fderiv ℝ (fun z => F z i) x ((icST d).symm (dirST j)) = _
  rw [icST_dir]

theorem flat_to_serre (h : ∀ (d : ℕ), 1 ≤ d → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (A : EuclideanSpace ℝ (Fin (d+1)) → Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (M : ℝ),
      (∀ i j, Integrable fun y => A y i j) → HasCompactSupport A →
      (∀ p, (A p).PosSemidef) → testBound A M →
      (∫⁻ p, ENNReal.ofReal ((A p).det ^ ((1:ℝ)/d))) ≤
        ENNReal.ofReal (C * M ^ (1 + (1:ℝ)/d))) :
    KineticRiesz.Crosswalk.IC1Probe.serreIC1Stmt := by
  intro d hd
  obtain ⟨C, hC, h⟩ := h d hd
  refine ⟨C, hC, ?_⟩
  intro A M hint hs hpos hdual
  have hc : HasCompactSupport (A ∘ icST d) := hs.comp_homeomorph (icST d).toHomeomorph
  rw [← (icST_volume d).lintegral_comp_emb (icST_emb d)]
  refine h (A ∘ icST d) M (fun i j => ?_) hc (fun x => hpos _) (testBound_of_compact hc ?_)
  · exact ((icST_volume d).integrable_comp_emb (icST_emb d)
      (g := fun y => A y i j)).mpr (hint i j)
  intro F hF hsF hnorm
  let Ψ (p : ℝ × Pos d) (i : Fin (d+1)) := F ((icST d).symm p) i
  have h₁ (i) : ContDiff ℝ ∞ (fun p => Ψ p i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (d+1)) →L[ℝ] ℝ).contDiff.comp (hF.comp (icST d).symm.contDiff)
  have h₂ (i) : HasCompactSupport (fun p => Ψ p i) :=
    (hsF.comp_homeomorph (icST d).symm.toHomeomorph).comp_left
      (g := fun z : EuclideanSpace ℝ (Fin (d+1)) => z i) rfl
  have h₃ (p i) : |Ψ p i| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (F ((icST d).symm p)) i).trans (hnorm _)
  have hb := hdual Ψ 1 h₁ h₂ h₃
  rw [mul_one] at hb
  rw [← icST_pair A F hF]
  exact (le_abs_self _).trans hb

#print axioms icST_pair
#print axioms flat_to_serre
end KineticRiesz.Pro.IC
