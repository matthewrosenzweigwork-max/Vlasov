module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import KineticRiesz.Impl.LaneD.JointCont

/-!
# lem:local, node L2 (§11(c2) helper): moving a direction from the last to the first slot (lane D)

Source: proof of lem:local, l.9636-9672. The top-order field term is `D^m F[ρ](x)[e⃗] = F[∂_{e⃗} ρ](x)`,
where `F[ρ] = -g ⋆ ∇ρ`. To see this, `D^m(∇ρ)` (new direction in the last slot) has to be identified
with `∇(D^m ρ(·)[e⃗])` (new direction in the first slot). Mathlib proves full permutation symmetry only
for analytic functions (`ContDiffAt.iteratedFDeriv_comp_perm`, smoothness `ω`), and second-derivative
symmetry for `C²` over `ℝ` (`ContDiffAt.isSymmSndFDerivAt`). Here the cons/snoc case is derived for `C^∞`
from the latter by induction.
-/

set_option autoImplicit false

public section

open KineticRiesz.Impl.LaneD.JointCont

namespace KineticRiesz.Impl.LaneD.IterSymm

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A directional derivative's iterated derivative, with the direction in the last slot. -/
theorem iteratedFDeriv_fderiv_apply {f : E → F} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (k : ℕ) (x w : E) (m : Fin k → E) :
    iteratedFDeriv ℝ k (fun y => fderiv ℝ f y w) x m =
      iteratedFDeriv ℝ (k + 1) f x (Fin.snoc m w) := by
  rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
  have h : (fun y => fderiv ℝ f y w) = (ContinuousLinearMap.apply ℝ F w) ∘ fderiv ℝ f := rfl
  rw [h, (ContinuousLinearMap.apply ℝ F w).iteratedFDeriv_comp_left
    ((hf.fderiv_right le_rfl).contDiffAt) (le_top_nat k)]
  rfl

/-- Swapping the last two slots (second-derivative symmetry inside the iterated derivative). -/
theorem iteratedFDeriv_snoc_snoc_swap {f : E → F} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (j : ℕ) (x : E) (m : Fin j → E) (v w : E) :
    iteratedFDeriv ℝ (j + 2) f x (Fin.snoc (Fin.snoc m v) w) =
      iteratedFDeriv ℝ (j + 2) f x (Fin.snoc (Fin.snoc m w) v) := by
  have hf1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ f) := hf.fderiv_right le_rfl
  have hg : ∀ a : E, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => fderiv ℝ f y a) :=
    fun a => hf1.clm_apply contDiff_const
  have hd : ∀ a b : E, (fun y => fderiv ℝ (fun y' => fderiv ℝ f y' a) y b) =
      fun y => fderiv ℝ (fderiv ℝ f) y b a := by
    intro a b
    funext y
    rw [fderiv_clm_apply ((hf1.differentiable (by simp)) y) (differentiableAt_const a)]
    simp
  have hsym : ∀ a b : E, (fun y => fderiv ℝ (fun y' => fderiv ℝ f y' a) y b) =
      fun y => fderiv ℝ (fun y' => fderiv ℝ f y' b) y a := by
    intro a b
    rw [hd, hd]
    funext y
    exact (hf.contDiffAt (x := y)).isSymmSndFDerivAt (by simp) b a
  have step : ∀ a b : E, iteratedFDeriv ℝ (j + 2) f x (Fin.snoc (Fin.snoc m a) b) =
      iteratedFDeriv ℝ j (fun y => fderiv ℝ (fun y' => fderiv ℝ f y' b) y a) x m := by
    intro a b
    rw [← iteratedFDeriv_fderiv_apply hf (j + 1) x b (Fin.snoc m a),
      ← iteratedFDeriv_fderiv_apply (hg b) j x a m]
  rw [step, step, hsym]

/-- For `C^∞` functions a direction may be moved from the first slot to the last one. -/
theorem iteratedFDeriv_cons_eq_snoc : ∀ (k : ℕ) {f : E → F},
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ∀ (x v : E) (m : Fin k → E),
      iteratedFDeriv ℝ (k + 1) f x (Fin.cons v m) = iteratedFDeriv ℝ (k + 1) f x (Fin.snoc m v)
  | 0, f, _, x, v, m => by
    congr 1
    funext i
    fin_cases i
    simp [Fin.snoc]
  | j + 1, f, hf, x, v, m => by
    obtain ⟨m', w, rfl⟩ : ∃ (m' : Fin j → E) (w : E), m = Fin.snoc m' w :=
      ⟨Fin.init m, m (Fin.last j), (Fin.snoc_init_self m).symm⟩
    have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => fderiv ℝ f y w) :=
      (hf.fderiv_right le_rfl).clm_apply contDiff_const
    rw [Fin.cons_snoc_eq_snoc_cons, ← iteratedFDeriv_fderiv_apply hf (j + 1) x w (Fin.cons v m'),
      iteratedFDeriv_cons_eq_snoc j hg x v m', iteratedFDeriv_fderiv_apply hf (j + 1) x w]
    exact iteratedFDeriv_snoc_snoc_swap hf j x m' v w

end KineticRiesz.Impl.LaneD.IterSymm
