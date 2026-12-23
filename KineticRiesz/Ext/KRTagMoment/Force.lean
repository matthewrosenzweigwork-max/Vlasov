module
public import KineticRiesz.Ext.KRTagMoment.Projection
public import KineticRiesz.Ext.KRFluct.Centered
public import KineticRiesz.Frozen.LaneE.VelPairFDeriv
/-! Distinct labels, manuscript lines 3584–3591. Both entries of the
velocity derivative are evaluated simultaneously. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Fluct
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
  {μ : Measure (Phase d)} {p : ℝ} {b : Phase d → Phase d → Pos d}

def drift (K : Pos d → Pos d) (ρ : Phase d → ℝ) (x z : Phase d) :=
  K (x.1-z.1) - vlasovForce K ρ x.1

def kick (K : Pos d → Pos d) (ρ : Phase d → ℝ) (b : Phase d → Phase d → Pos d)
    (x y z : Phase d) :=
  velPairFDeriv b x y (drift K ρ x z,drift K ρ y z)
end KineticRiesz.Pro.Tagged
