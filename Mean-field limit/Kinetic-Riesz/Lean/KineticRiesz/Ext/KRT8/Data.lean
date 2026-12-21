module
public import KineticRiesz.Frozen.LaneE.IsRadialCutoff
public import KineticRiesz.Ext.KRTight.Cutoff
public import KineticRiesz.Frozen.Shared.Config
public import KineticRiesz.Frozen.Shared.prodLaw
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.T8

open KineticRiesz.Fluct KineticRiesz.Pro.Fluct KineticRiesz.Pro.Tagged SchwartzMap
variable {d k m : ℕ} {q : ℝ} {T : ℝ≥0}
  {K : Pos d → Pos d} {f : ℝ → Phase d → ℝ}
  {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}

/-- One impulse, obtained for every admissible regularization. The outer limit is in
the smoothing index. Replacing R by max R 1 leaves the large-radius limit unchanged. -/
def AllImpulses (K : Pos d → Pos d)
    (hc : Continuous fun p : Icc (0:ℝ) T × Icc (0:ℝ) T × Phase d =>
      Zf p.1 p.2.1 p.2.2)
    (tν : Fin m → ℝ)
    (P : Measure (Config d k × C(Icc (0:ℝ) T, Hq d q)))
    (J : (Config d k × C(Icc (0:ℝ) T, Hq d q)) → Fin k → VelSpace d T m) : Prop :=
  ∀ (χ : Pos d → ℝ) (_ : IsRadialCutoff χ) (ψ : Phase d → ℝ) (hψ : IsPhaseCutoff ψ)
    (Kl : ℕ → Pos d → Pos d) (hKl : IsSmoothTruncation K χ Kl)
    (φ : ℕ → ℝ → Pos d → Fin d → 𝓢(PhaseE d, ℂ)) (hφ : IsTestFamily ψ Kl φ),
    ∃ Y : ℕ → (Config d k × C(Icc (0:ℝ) T, Hq d q)) → Fin k → VelSpace d T m,
      (∀ n, AEMeasurable (Y n) P) ∧
      (∀ n, ∀ ε : ℝ, 0 < ε → Tendsto (fun R : ℝ => P {x | ε ≤
        dist (fun i => taggedImpulse hc hψ hKl hφ n (R := max R 1)
          (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) tν (x.1 i,x.2)) (Y n x)})
            atTop (𝓝 0)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P {x | ε ≤ dist (Y n x) (J x)}) atTop (𝓝 0)

#check AllImpulses
end KineticRiesz.Pro.T8
