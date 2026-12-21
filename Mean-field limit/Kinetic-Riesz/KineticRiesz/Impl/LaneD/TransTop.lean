module

public import KineticRiesz.Impl.LaneD.FdBSplit
public import KineticRiesz.Impl.LaneD.JointCont

/-!
# lem:local, node L2 (§13 (c4b)): the top term of `D^m(f₀ ∘ Z)` (lane D)

Source: proof of lem:local, l.9640-9672. Route RD-L2: `f_t = f₀ ∘ Z_{0,t}`.

`transTop`: `D^{n+1}(f₀ ∘ Z) z e = Df₀(Z z)(D^{n+1}Z z e) + R`, where `‖R‖` is bounded by the mixed orders
`D^{i+1}(Df₀ ∘ Z)` and `D^{n-i}(DZ)` with `i < n` only. So the top flow derivative enters exactly.
Hypotheses on arbitrary smooth functions; no frozen statement.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneD.TransTop

open KineticRiesz.Impl.LaneD.FdBSplit KineticRiesz.Impl.LaneD.JointCont

/-- The Leibniz remainder bound with an abstract constant (avoids naming `‖B‖` for nested CLM types,
whose `Norm` instance is not found syntactically). -/
theorem exists_bilinear_sub_bound {D E F G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {a : D → E} {b : D → F}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b → ∀ (n : ℕ) (x₀ : D),
      ‖iteratedFDeriv ℝ n (fun y => B (a y) (b y)) x₀ -
          (B (a x₀)).compContinuousMultilinearMap (iteratedFDeriv ℝ n b x₀)‖ ≤
        K * ∑ i ∈ Finset.range n, (n.choose (i + 1) : ℝ) * ‖iteratedFDeriv ℝ (i + 1) a x₀‖ *
          ‖iteratedFDeriv ℝ (n - (i + 1)) b x₀‖ := by
  exact ⟨‖B‖, ContinuousLinearMap.opNorm_nonneg B,
    fun ha hb n x₀ => norm_iteratedFDeriv_bilinear_sub_le B ha hb n x₀⟩

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem transTop : ∃ K : ℝ, 0 ≤ K ∧ ∀ {f₀ : X → ℝ} {Z : X → X},
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Z →
    ∀ (n : ℕ) (z : X) (e : Fin (n + 1) → X),
    |iteratedFDeriv ℝ (n + 1) (f₀ ∘ Z) z e - fderiv ℝ f₀ (Z z) (iteratedFDeriv ℝ (n + 1) Z z e)| ≤
      K * (∑ i ∈ Finset.range n, (n.choose (i + 1) : ℝ) *
        ‖iteratedFDeriv ℝ (i + 1) (fun y => fderiv ℝ f₀ (Z y)) z‖ *
        ‖iteratedFDeriv ℝ (n - (i + 1)) (fderiv ℝ Z) z‖) * ∏ j, ‖e j‖ := by
  obtain ⟨K, hK0, hK⟩ := exists_bilinear_sub_bound (D := X) (ContinuousLinearMap.compL ℝ X X ℝ)
  refine ⟨K, hK0, fun {f₀ Z} hf hZ n z e => ?_⟩
  have ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => fderiv ℝ f₀ (Z y)) :=
    (hf.fderiv_right le_rfl).comp hZ
  have hb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ Z) := hZ.fderiv_right le_rfl
  have hchain : fderiv ℝ (f₀ ∘ Z) =
      fun y => ContinuousLinearMap.compL ℝ X X ℝ (fderiv ℝ f₀ (Z y)) (fderiv ℝ Z y) := by
    funext y
    rw [fderiv_comp y ((hf.differentiable (by simp)) (Z y)) ((hZ.differentiable (by simp)) y)]
    rfl
  have h := hK ha hb n z
  set Mx := iteratedFDeriv ℝ n
      (fun y => ContinuousLinearMap.compL ℝ X X ℝ (fderiv ℝ f₀ (Z y)) (fderiv ℝ Z y)) z -
    (ContinuousLinearMap.compL ℝ X X ℝ (fderiv ℝ f₀ (Z z))).compContinuousMultilinearMap
      (iteratedFDeriv ℝ n (fderiv ℝ Z) z) with hMx
  have hval : iteratedFDeriv ℝ (n + 1) (f₀ ∘ Z) z e -
      fderiv ℝ f₀ (Z z) (iteratedFDeriv ℝ (n + 1) Z z e) = Mx (Fin.init e) (e (Fin.last n)) := by
    rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right (f := Z), hchain, hMx]
    rfl
  rw [hval, ← Real.norm_eq_abs]
  calc ‖Mx (Fin.init e) (e (Fin.last n))‖ ≤ ‖Mx (Fin.init e)‖ * ‖e (Fin.last n)‖ :=
        (Mx (Fin.init e)).le_opNorm _
    _ ≤ (‖Mx‖ * ∏ j, ‖Fin.init e j‖) * ‖e (Fin.last n)‖ :=
        mul_le_mul_of_nonneg_right (Mx.le_opNorm _) (norm_nonneg _)
    _ = ‖Mx‖ * ∏ j, ‖e j‖ := by
        rw [Fin.prod_univ_castSucc (fun j => ‖e j‖)]; simp only [Fin.init]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (Finset.prod_nonneg fun j _ => norm_nonneg _)

end KineticRiesz.Impl.LaneD.TransTop
