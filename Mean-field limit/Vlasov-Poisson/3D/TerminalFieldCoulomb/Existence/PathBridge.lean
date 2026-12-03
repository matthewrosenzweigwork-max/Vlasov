import Mathlib
import HRS.Stochastic.SDE
import TerminalFieldCoulomb.Existence.Smooth

/-!
# Per-path dictionary between the frozen equation and `HRS.IsPathSolution`

The frozen solution concept (`IsGlobalCollisionFreeSolution`, last conjunct) is written per
particle with `ℝ≥0` time; HRS uses a phase-space path `ℝ → PS N` and a coordinate noise path
`ℝ≥0 → Fin N × Fin 3 → ℝ`.  This file proves both directions for a fixed sample path.
-/

namespace TerminalFieldCoulomb.Existence

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- Real-time phase path of `ℝ≥0`-time position/velocity paths. -/
noncomputable def toPath {N : ℕ} (X V : ℝ≥0 → Cfg N) : ℝ → PS N := fun s => (X s.toNNReal, V s.toNNReal)

/-- Coordinate noise path of a `Space`-valued noise path. -/
def noisePath {N : ℕ} (g : ℝ≥0 → Cfg N) : ℝ≥0 → Fin N × Fin 3 → ℝ := fun t ik => g t ik.1 ik.2

/-- The last conjunct of the frozen solution predicate, for one sample path. -/
def FrozenEq (N : ℕ) (ν : ℝ) (X V g : ℝ≥0 → Cfg N) : Prop :=
  ∀ (t : ℝ≥0) (i : Fin N),
    IntegrableOn (fun s : ℝ => pairForce N (X s.toNNReal) i) (Icc 0 t) ∧
    X t i = X 0 i + (∫ s in Icc (0 : ℝ) t, V s.toNNReal i) ∧
    V t i = V 0 i + (∫ s in Icc (0 : ℝ) t, pairForce N (X s.toNNReal) i) +
      Real.sqrt (2 * ν) • g t i

theorem sum_noisePath (N : ℕ) (ν : ℝ) (g : ℝ≥0 → Cfg N) (t : ℝ≥0) :
    ∑ ik, noisePath g t ik • noiseVec N ν ik = (0, fun i => Real.sqrt (2 * ν) • g t i) :=
  sum_noiseVec N ν (g t)

theorem continuous_of_continuousOn_Icc {F : Type*} [TopologicalSpace F] {y : ℝ → F}
    (h : ∀ t : ℝ, 0 ≤ t → ContinuousOn y (Icc 0 t)) : Continuous fun t : ℝ≥0 => y t := by
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  have h1 : ContinuousWithinAt y (Icc 0 ((t₀ : ℝ) + 1)) t₀ :=
    h _ (by positivity) _ ⟨t₀.2, by linarith⟩
  let s : Set ℝ≥0 := {t | (t : ℝ) < t₀ + 1}
  have hs : s ∈ 𝓝 t₀ := (isOpen_lt NNReal.continuous_coe continuous_const).mem_nhds
    (show (t₀ : ℝ) < t₀ + 1 by linarith)
  have h2 : ContinuousWithinAt (fun t : ℝ≥0 => (t : ℝ)) s t₀ :=
    NNReal.continuous_coe.continuousWithinAt
  have h3 : MapsTo (fun t : ℝ≥0 => (t : ℝ)) s (Icc 0 ((t₀ : ℝ) + 1)) :=
    fun t ht => ⟨t.2, le_of_lt ht⟩
  exact (h1.comp h2 h3).continuousAt hs

theorem integrableOn_Icc_eval {N : ℕ} {f : ℝ → Cfg N} {a b : ℝ}
    (hf : IntegrableOn f (Icc a b)) (i : Fin N) : IntegrableOn (fun s => f s i) (Icc a b) :=
  (integrable_pi_iff.1 hf) i

theorem setIntegral_eval {N : ℕ} {f : ℝ → Cfg N} {a b : ℝ}
    (hf : IntegrableOn f (Icc a b)) (i : Fin N) :
    (∫ s in Icc a b, f s) i = ∫ s in Icc a b, f s i :=
  eval_integral (fun j => integrableOn_Icc_eval hf j) i

/-- Frozen equation ⇒ HRS pathwise solution. -/
theorem isPathSolution_of_frozenEq {N : ℕ} {ν : ℝ} {X V g : ℝ≥0 → Cfg N}
    (hX : Continuous X) (hV : Continuous V) (hc : ∀ t, ∀ i j, i ≠ j → X t i ≠ X t j)
    (hE : FrozenEq N ν X V g) :
    HRS.IsPathSolution (drift N) (noiseVec N ν) (noisePath g) (X 0, V 0) ⊤ (toPath X V) := by
  have hXc : Continuous fun s : ℝ => X s.toNNReal := hX.comp continuous_real_toNNReal
  have hVc : Continuous fun s : ℝ => V s.toNNReal := hV.comp continuous_real_toNNReal
  have hFc : Continuous fun s : ℝ => pairForce N (X s.toNNReal) :=
    (continuousOn_pairForce N).comp_continuous hXc (fun s => hc _)
  refine ⟨by simp [toPath], fun t ht _ => ?_⟩
  have hint : IntegrableOn (fun s => drift N s (toPath X V s)) (Icc 0 t) :=
    (hVc.prodMk hFc).integrableOn_Icc
  refine ⟨(hXc.prodMk hVc).continuousOn, hint, ?_⟩
  set t' := t.toNNReal with ht'
  have htt : (t' : ℝ) = t := Real.coe_toNNReal t ht
  have hVi : IntegrableOn (fun s : ℝ => V s.toNNReal) (Icc 0 t) := hVc.integrableOn_Icc
  have hFi : IntegrableOn (fun s : ℝ => pairForce N (X s.toNNReal)) (Icc 0 t) :=
    hFc.integrableOn_Icc
  have hI : (∫ s in Icc 0 t, drift N s (toPath X V s)) =
      (∫ s in Icc 0 t, V s.toNNReal, ∫ s in Icc 0 t, pairForce N (X s.toNNReal)) :=
    integral_pair hVi hFi
  rw [hI, sum_noisePath]
  ext : 1
  · funext i
    have := (hE t' i).2.1
    rw [htt] at this
    simp only [toPath, Prod.fst_add, Pi.add_apply, Pi.zero_apply, add_zero]
    rw [setIntegral_eval hVi i]
    simpa [ht'] using this
  · funext i
    have := (hE t' i).2.2
    rw [htt] at this
    simp only [toPath, Prod.snd_add, Pi.add_apply]
    rw [setIntegral_eval hFi i]
    simpa [ht'] using this

/-- HRS pathwise global solution staying collision-free ⇒ frozen equation. -/
theorem frozenEq_of_isPathSolution {N : ℕ} {ν : ℝ} {g : ℝ≥0 → Cfg N} {y₀ : PS N} {y : ℝ → PS N}
    (hy : HRS.IsPathSolution (drift N) (noiseVec N ν) (noisePath g) y₀ ⊤ y) :
    FrozenEq N ν (fun t => (y t).1) (fun t => (y t).2) g := by
  intro t i
  obtain ⟨_, hint, heq⟩ := hy.2 t t.2 (WithTop.coe_lt_top _)
  have h0 : y 0 = y₀ := hy.1
  have hcongr : EqOn (fun s : ℝ => drift N s (y s))
      (fun s : ℝ => ((y (s.toNNReal : ℝ)).2, pairForce N (y (s.toNNReal : ℝ)).1)) (Icc 0 t) := by
    intro s hs
    simp [drift, Real.coe_toNNReal s hs.1]
  have hint' := hint.congr_fun hcongr measurableSet_Icc
  have hVi : IntegrableOn (fun s : ℝ => (y (s.toNNReal : ℝ)).2) (Icc 0 t) := hint'.fst
  have hFi : IntegrableOn (fun s : ℝ => pairForce N (y (s.toNNReal : ℝ)).1) (Icc 0 t) := hint'.snd
  have hI : (∫ s in Icc (0:ℝ) t, drift N s (y s)) = (∫ s in Icc (0:ℝ) t, (y (s.toNNReal : ℝ)).2,
      ∫ s in Icc (0:ℝ) t, pairForce N (y (s.toNNReal : ℝ)).1) := by
    rw [setIntegral_congr_fun measurableSet_Icc hcongr]; exact integral_pair hVi hFi
  rw [hI, sum_noisePath] at heq
  refine ⟨integrableOn_Icc_eval hFi i, ?_, ?_⟩
  · have := congrArg (fun z : PS N => z.1 i) heq
    simp only [Prod.fst_add, Pi.add_apply, Pi.zero_apply, add_zero] at this
    rw [setIntegral_eval hVi i] at this
    simpa [h0] using this
  · have := congrArg (fun z : PS N => z.2 i) heq
    simp only [Prod.snd_add, Pi.add_apply] at this
    rw [setIntegral_eval hFi i] at this
    simpa [h0] using this

end TerminalFieldCoulomb.Existence
