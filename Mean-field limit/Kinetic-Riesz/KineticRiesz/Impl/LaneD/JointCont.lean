module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno

/-!
# lem:local, node L2d (part J): joint continuity of state derivatives with a time parameter (lane D)

Source: proof of lem:local, l.9732-9734 (the first-order variation system at each derivative order).
To differentiate the variational identity `D Z_u = 1 - ∫_u^t DH_r(Z_r) ∘ DZ_r dr` in the state to all orders
(`ParamInt.iteratedFDeriv_integral_param`), the state derivatives of the integrand must be jointly
continuous in `(r, z)`. L1a and `IsSmoothBddField` give this for `Y`, `H`; here it is propagated through
compositions (Faà di Bruno, `iteratedFDeriv_comp`), pairs and first derivatives.

Write `JC g` for: every `g x` is `C^∞` and every `(x, y) ↦ D^j (g x) y` is jointly continuous.

* `JC.comp`: `JC g`, `JC f` give `JC (fun x => g x ∘ f x)`;
* `JC.prodMk`: `JC f`, `JC g` give `JC (fun x y => (f x y, g x y))`;
* `JC.fderiv`: `JC g` gives `JC (fun x => fderiv ℝ (g x))`;
* `JC.const`: a fixed `C^∞` map is `JC`;
* `JC.continuous`: `JC g` gives joint continuity of `(x, y) ↦ g x y`.

Proof-internal helpers; no frozen statement.
-/

set_option autoImplicit false

public section

open Set Filter Topology

namespace KineticRiesz.Impl.LaneD.JointCont

variable {X : Type*} [TopologicalSpace X]
  {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Smooth slices with jointly continuous state derivatives of every order. -/
@[expose] def JC (g : X → E → F) : Prop :=
  (∀ x, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g x)) ∧
    ∀ j : ℕ, Continuous (fun p : X × E => iteratedFDeriv ℝ j (g p.1) p.2)

theorem le_top_nat (n : ℕ) : ((n : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_le_coe.2 le_top

theorem JC.continuous {g : X → E → F} (h : JC g) : Continuous (fun p : X × E => g p.1 p.2) :=
  ((continuousMultilinearCurryFin0 ℝ E F).continuous.comp (h.2 0)).congr
    fun p => by simp [iteratedFDeriv_zero_eq_comp]

theorem JC.const {g : E → F} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) :
    JC (fun _ : X => g) :=
  ⟨fun _ => hg, fun j => (hg.continuous_iteratedFDeriv (le_top_nat j)).comp continuous_snd⟩

/-- Faà di Bruno with a parameter. -/
theorem JC.comp {g : X → F → G} {f : X → E → F} (hg : JC g) (hf : JC f) :
    JC (fun x => g x ∘ f x) := by
  refine ⟨fun x => (hg.1 x).comp (hf.1 x), fun n => ?_⟩
  have e : ∀ p : X × E, iteratedFDeriv ℝ n (g p.1 ∘ f p.1) p.2 =
      ∑ c : OrderedFinpartition n, c.compAlongOrderedFinpartitionL ℝ E F G
        (iteratedFDeriv ℝ c.length (g p.1) (f p.1 p.2))
        (fun m => iteratedFDeriv ℝ (c.partSize m) (f p.1) p.2) := by
    intro p
    rw [iteratedFDeriv_comp (hg.1 p.1).contDiffAt (hf.1 p.1).contDiffAt (le_top_nat n)]
    rfl
  have hfc := hf.continuous
  refine (continuous_finsetSum _ fun c _ => ?_).congr fun p => (e p).symm
  have hA : Continuous (fun p : X × E => c.compAlongOrderedFinpartitionL ℝ E F G
      (iteratedFDeriv ℝ c.length (g p.1) (f p.1 p.2))) :=
    (c.compAlongOrderedFinpartitionL ℝ E F G).continuous.comp
      ((hg.2 c.length).comp (continuous_fst.prodMk hfc))
  have hB : Continuous (fun p : X × E => fun m => iteratedFDeriv ℝ (c.partSize m) (f p.1) p.2) :=
    continuous_pi fun m => hf.2 (c.partSize m)
  exact continuous_eval.comp (hA.prodMk hB)

/-- Pairs. -/
theorem JC.prodMk {f : X → E → F} {g : X → E → G} (hf : JC f) (hg : JC g) :
    JC (fun x y => (f x y, g x y)) := by
  refine ⟨fun x => (hf.1 x).prodMk (hg.1 x), fun n => ?_⟩
  refine ((ContinuousMultilinearMap.prodL ℝ (fun _ : Fin n => E) F G).continuous.comp
    ((hf.2 n).prodMk (hg.2 n))).congr fun p => ?_
  simp only [Function.comp_apply]
  rw [iteratedFDeriv_prodMk (hf.1 p.1).contDiffAt (hg.1 p.1).contDiffAt (le_top_nat n)]
  rfl

/-- First derivatives. -/
theorem JC.fderiv {g : X → E → F} (hg : JC g) : JC (fun x => fderiv ℝ (g x)) := by
  refine ⟨fun x => (hg.1 x).fderiv_right le_rfl, fun j => ?_⟩
  refine ((continuousMultilinearCurryRightEquiv' ℝ j E F).continuous.comp (hg.2 (j + 1))).congr
    fun p => ?_
  simp only [Function.comp_apply]
  rw [iteratedFDeriv_succ_eq_comp_right]
  simp

end KineticRiesz.Impl.LaneD.JointCont
