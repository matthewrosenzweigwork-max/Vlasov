module
public import KineticRiesz.Impl.LaneC.LemPairProv
public import KineticRiesz.Frozen.LaneE.ScoreFreeA
public import KineticRiesz.Frozen.LaneE.ScoreFreeB
public import KineticRiesz.Frozen.LaneE.CenterSecond
public import KineticRiesz.Frozen.LaneE.VelPairFDeriv
public import KineticRiesz.Impl.LaneE.CriterionPathErr

/-! Vlasov pair paths as zero-extra-force pair paths for the occupation estimates. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.SF
open KineticRiesz.Fluct KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
variable {d : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Z : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}

def P (Z : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d)
    (t : Icc (0:ℝ) T) (z : Phase d × Phase d) (u : ℝ) :=
  (Z (clampT T u) t z.1,Z (clampT T u) t z.2)

structure Control (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ)
    (Z : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d)
    (L : ℝ≥0) (Cw Me M1 Pd : ℝ) (t : Icc (0:ℝ) T) : Prop where
  force : ∀ u ∈ Icc (0:ℝ) T, LipschitzWith L (vlasovForce K (f u))
  drift : ∀ u ∈ Icc (0:ℝ) (t:ℝ), ∀ zz : Phase d × Phase d,
    ‖((P Z t zz u).1.2 - (P Z t zz u).2.2) - (zz.1.2 - zz.2.2)‖ ≤ Pd
  cw : 0 ≤ Cw
  me : 0 ≤ Me
  m1 : 0 ≤ M1
  env : ∃ (wt : Phase d → ℝ) (m : Pos d → ℝ), Measurable wt ∧ Measurable (f t) ∧
    Measurable m ∧ Integrable m ∧ (∀ v, 0 ≤ m v ∧ m v ≤ Me) ∧ (∫ v, m v) ≤ M1 ∧
    (∀ x v v' : Pos d, ‖v' - v‖ ≤ Pd → wt (x,v') ≤ m v) ∧
    (∀ z, ENNReal.ofReal (f t z) ≤ ENNReal.ofReal (Cw * wt z))

end KineticRiesz.Pro.SF
