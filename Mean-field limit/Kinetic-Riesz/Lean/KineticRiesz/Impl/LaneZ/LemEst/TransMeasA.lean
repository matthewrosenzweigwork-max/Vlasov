module

public import KineticRiesz.Frozen.LaneF.AngAvgForce
public import KineticRiesz.Frozen.LaneF.DyadicPiece
public import KineticRiesz.Frozen.LaneF.GridDist
public import KineticRiesz.Frozen.LaneF.BumpWith
public import KineticRiesz.Frozen.Shared.rieszForce
public import KineticRiesz.Frozen.Shared.planeRotation
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Impl.LaneF.DyadicBounds
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# lem:est, LE-18m (lane Z): measurability of the elementary building blocks

`angAvgForce`, `dyadicPiece` (jointly in the two positions, for continuous `φ`), and `f₀`, `h` for a bump `BumpWith q hq c h f₀`.
Used for the joint measurability of `transKernel` (hypothesis `hF` of LE-18a).
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

namespace KineticRiesz.Impl.LaneZ.LemEst

theorem continuous_planeRotation_joint' {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) :
    Continuous (fun p : (Fin q → ℝ) × Pos d => planeRotation q hq p.1 p.2) := by
  unfold planeRotation
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have hc : ∀ c : Fin d, Continuous fun p : (Fin q → ℝ) × Pos d => p.2.ofLp c :=
    fun c => (continuous_apply c).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  have ha : ∀ k : Fin q, Continuous fun p : (Fin q → ℝ) × Pos d => p.1 k :=
    fun k => (continuous_apply k).comp continuous_fst
  split_ifs
  · exact ((Real.continuous_cos.comp (ha _)).mul (hc _)).sub
      ((Real.continuous_sin.comp (ha _)).mul (hc _))
  · exact ((Real.continuous_sin.comp (ha _)).mul (hc _)).add
      ((Real.continuous_cos.comp (ha _)).mul (hc _))
  · exact hc _

theorem measurable_rieszForce' {d : ℕ} (s : ℝ) : Measurable (rieszForce (d := d) s) := by
  unfold rieszForce; fun_prop

theorem measurable_rieszForce_rot {d : ℕ} (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) :
    Measurable (fun r : (Pos d × Pos d) × (Fin q → ℝ) =>
      rieszForce s (r.1.1 - planeRotation q hq r.2 r.1.2)) := by
  have hpair : Continuous (fun r : (Pos d × Pos d) × (Fin q → ℝ) =>
      ((r.2, r.1.2) : (Fin q → ℝ) × Pos d)) :=
    continuous_snd.prodMk (continuous_snd.comp continuous_fst)
  have hrot : Continuous (fun r : (Pos d × Pos d) × (Fin q → ℝ) =>
      planeRotation q hq r.2 r.1.2) :=
    (continuous_planeRotation_joint' q hq).comp hpair
  have hsub : Continuous (fun r : (Pos d × Pos d) × (Fin q → ℝ) =>
      r.1.1 - planeRotation q hq r.2 r.1.2) :=
    (continuous_fst.comp continuous_fst).sub hrot
  exact (measurable_rieszForce' s).comp hsub.measurable

theorem measurable_angAvgForce_joint {d : ℕ} (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) :
    Measurable (fun p : Pos d × Pos d => angAvgForce s q hq p.1 p.2) := by
  unfold angAvgForce
  have hf : StronglyMeasurable (Function.uncurry fun (p : Pos d × Pos d) (α : Fin q → ℝ) =>
      rieszForce s (p.1 - planeRotation q hq α p.2)) :=
    (measurable_rieszForce_rot s q hq).stronglyMeasurable
  exact (hf.integral_prod_right (ν := volume.restrict
    (Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi))))).measurable.const_smul
      ((2 * Real.pi) ^ q)⁻¹

theorem measurable_dyadicPiece_joint {d : ℕ} (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (b : ℝ) :
    Measurable (fun p : Pos d × Pos d => dyadicPiece s q hq φ b p.1 p.2) := by
  unfold dyadicPiece
  have hD : Continuous (fun p : Pos d × Pos d => gridDist q hq p.1 p.2) :=
    (lipschitzWith_gridDist q hq).continuous
  exact ((hφ.comp (hD.div_const b)).measurable).smul (measurable_angAvgForce_joint s q hq)

theorem continuous_measurable_of_bump {d q : ℕ} {hq : 2 * q ≤ d} {c : ℝ} {h f₀ : Phase d → ℝ}
    (hb : BumpWith q hq c h f₀) : Continuous h ∧ Measurable f₀ := by
  have hh : Continuous h := hb.1.continuous
  refine ⟨hh, ?_⟩
  have hf : f₀ = fun z => if 0 < h z then c * Real.exp (-1 / h z) else 0 := funext hb.2.2.1
  rw [hf]
  exact Measurable.ite (measurableSet_lt measurable_const hh.measurable)
    (measurable_const.mul (Real.measurable_exp.comp (measurable_const.div hh.measurable)))
    measurable_const

end KineticRiesz.Impl.LaneZ.LemEst
