module

public import KineticRiesz.Impl.LaneA.ThClassKernelC
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# th:class TC-17a layer 3b (author A): the holomorphic extension `𝔊` of `(α,u,v) ↦ K_s(x - O_α x' + u - O_α v)`

`cG s q hq x x' (ζ, (u, v)) = cK s (ι x - cRot ζ (ι x') + u - cRot ζ v)` on `ℂ^q × (ℂ^d × ℂ^d)`.
- `contDiffAt_cG`: it is `C^∞` over `ℂ`, in fact analytic, wherever the bilinear square of the argument lies in the slit plane;
- `cG_periodic`: it is `2π`-periodic in each complex angle;
- `cG_real`: it restricts to `ι ∘ K_s(x - O_α x' + u - O_α v)` at real points.
-/

set_option autoImplicit false

@[expose] public section

open Complex

namespace KineticRiesz.Impl.LaneA.ThClassStrip

open KineticRiesz

variable {d : ℕ}

/-- The argument `ι x - cRot ζ (ι x') + u - cRot ζ v`. -/
noncomputable def cArg (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d)
    (w : (Fin q → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ))) : Fin d → ℂ :=
  cι x - cRot q hq w.1 (cι x') + w.2.1 - cRot q hq w.1 w.2.2

/-- The holomorphic extension. -/
noncomputable def cG (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d)
    (w : (Fin q → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ))) : Fin d → ℂ :=
  cK s (cArg q hq x x' w)

theorem analyticAt_cRot (q : ℕ) (hq : 2 * q ≤ d) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → Fin q → ℂ} {g : E → Fin d → ℂ} {e : E} (hf : AnalyticAt ℂ f e) (hg : AnalyticAt ℂ g e) :
    AnalyticAt ℂ (fun y => cRot q hq (f y) (g y)) e := by
  rw [analyticAt_pi_iff] at hf hg ⊢
  intro i
  simp only [cRot]
  split_ifs with h he
  · exact ((analyticAt_cos.comp (hf _)).mul (hg _)).sub ((analyticAt_sin.comp (hf _)).mul (hg _))
  · exact ((analyticAt_sin.comp (hf _)).mul (hg _)).add ((analyticAt_cos.comp (hf _)).mul (hg _))
  · exact hg i

theorem analyticAt_cArg (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) (w : (Fin q → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ))) :
    AnalyticAt ℂ (cArg q hq x x') w := by
  unfold cArg
  refine ((analyticAt_const.sub (analyticAt_cRot q hq analyticAt_fst analyticAt_const)).add
    (analyticAt_fst.comp analyticAt_snd)).sub
    (analyticAt_cRot q hq analyticAt_fst (analyticAt_snd.comp analyticAt_snd))

theorem analyticAt_cK (s : ℝ) {P : Fin d → ℂ} (hP : (∑ i, P i ^ 2) ∈ slitPlane) :
    AnalyticAt ℂ (cK s) P := by
  unfold cK
  have hsum : AnalyticAt ℂ (fun Q : Fin d → ℂ => ∑ i, Q i ^ 2) P := by
    have : (fun Q : Fin d → ℂ => ∑ i, Q i ^ 2) = ∑ i, fun Q : Fin d → ℂ => Q i ^ 2 := by
      funext Q; simp
    rw [this]
    exact Finset.analyticAt_sum _ fun i _ => ((ContinuousLinearMap.proj (R := ℂ) i).analyticAt P).pow 2
  exact (hsum.cpow analyticAt_const hP).smul analyticAt_id

theorem contDiffAt_cG (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d)
    (w : (Fin q → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ)))
    (hw : (∑ i, cArg q hq x x' w i ^ 2) ∈ slitPlane) :
    ContDiffAt ℂ (⊤ : ℕ∞) (cG s q hq x x') w :=
  ((analyticAt_cK s hw).comp (analyticAt_cArg q hq x x' w)).contDiffAt

theorem cRot_periodic (q : ℕ) (hq : 2 * q ≤ d) (ζ : Fin q → ℂ) (l : Fin q) (p : Fin d → ℂ) :
    cRot q hq (Function.update ζ l (ζ l + 2 * Real.pi)) p = cRot q hq ζ p := by
  have hc : ∀ j, Complex.cos (Function.update ζ l (ζ l + 2 * Real.pi) j) = Complex.cos (ζ j) := by
    intro j; rcases eq_or_ne j l with rfl | hj
    · simp [Complex.cos_add_two_pi]
    · simp [Function.update_of_ne hj]
  have hs : ∀ j, Complex.sin (Function.update ζ l (ζ l + 2 * Real.pi) j) = Complex.sin (ζ j) := by
    intro j; rcases eq_or_ne j l with rfl | hj
    · simp [Complex.sin_add_two_pi]
    · simp [Function.update_of_ne hj]
  funext i
  simp only [cRot, hc, hs]

theorem cG_periodic (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) (ζ : Fin q → ℂ) (l : Fin q)
    (ξ : (Fin d → ℂ) × (Fin d → ℂ)) :
    cG s q hq x x' (Function.update ζ l (ζ l + 2 * Real.pi), ξ) = cG s q hq x x' (ζ, ξ) := by
  simp only [cG, cArg, cRot_periodic]

theorem cι_sub (x y : Pos d) : cι (x - y) = cι x - cι y := by
  funext i; simp [cι]

theorem cι_add (x y : Pos d) : cι (x + y) = cι x + cι y := by
  funext i; simp [cι]

theorem cG_real (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) (α : Fin q → ℝ) (u v : Pos d) :
    cG s q hq x x' ((fun j => (α j : ℂ)), (cι u, cι v)) =
      cι (rieszForce s (x - planeRotation q hq α x' + u - planeRotation q hq α v)) := by
  simp only [cG, cArg, cRot_real, ← cK_real, cι_sub, cι_add]

end KineticRiesz.Impl.LaneA.ThClassStrip
