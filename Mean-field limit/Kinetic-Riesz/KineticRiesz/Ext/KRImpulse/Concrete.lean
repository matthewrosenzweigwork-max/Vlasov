module
public import KineticRiesz.Ext.KRImpulse.Twice
public import KineticRiesz.Ext.KRImpulse.Truncate
public import KineticRiesz.Ext.KRT8.Vel
public import KineticRiesz.Ext.KRT8.Data
public import KineticRiesz.Ext.KRTag.ImpulseMeas
public import KineticRiesz.Ext.KRTagged.PairLaw

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set SchwartzMap BesselPotentialSpace
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Pro.Fluct
variable {d k m : ℕ} {q : ℝ} {T : ℝ≥0}
  {K : Pos d → Pos d} {f : ℝ → Phase d → ℝ} {f₀ : Phase d → ℝ}
  {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
  {s CK : ℝ} {tν : Fin m → ℝ}
local notation "H" => C(Icc (0:ℝ) T, Hq d q)
local notation "D" => (Config d k × H)
local notation "V" => (Fin k → VelSpace d T m)
local notation "B" => (Fin k → TagSpace d T m)
variable {μ : Measure H} [IsProbabilityMeasure μ]
  {ζN : (n : ℕ) → Config d (k+n) → H}

def impulses (k : ℕ) (K L : Pos d → Pos d) (f : ℝ → Phase d → ℝ)
    (T : ℝ≥0) (tν : Fin m → ℝ) (n : ℕ) (Z : Config d (k+n)) (i : Fin k) :=
  JN K L f T tν Z (Fin.castAdd n i)

def obs (k : ℕ) (ζN : (n : ℕ) → Config d (k+n) → H)
    (n : ℕ) (Z : Config d (k+n)) := (labels k n Z,ζN n Z)

def cutVec (k : ℕ) (hc : Continuous fun p : Icc (0:ℝ) T × Icc (0:ℝ) T × Phase d =>
      Zf p.1 p.2.1 p.2.2) (tν : Fin m → ℝ)
    {χ : Pos d → ℝ} {ψ : Phase d → ℝ} (hψ : IsPhaseCutoff ψ)
    {Kl : ℕ → Pos d → Pos d} (hl : IsSmoothTruncation K χ Kl)
    {φ : ℕ → ℝ → Pos d → Fin d → 𝓢(PhaseE d,ℂ)} (hφ : IsTestFamily ψ Kl φ)
    (j : ℕ) (R : ℝ) (x : Config d k × H) (i : Fin k) :=
  taggedImpulse hc hψ hl hφ j (R := max R 1) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    tν (x.1 i,x.2)

theorem cutVec_cont (hc : Continuous fun p : Icc (0:ℝ) T × Icc (0:ℝ) T × Phase d =>
      Zf p.1 p.2.1 p.2.2) (tν : Fin m → ℝ)
    {χ : Pos d → ℝ} {ψ : Phase d → ℝ} (hψ : IsPhaseCutoff ψ)
    {Kl : ℕ → Pos d → Pos d} (hl : IsSmoothTruncation K χ Kl)
    {φ : ℕ → ℝ → Pos d → Fin d → 𝓢(PhaseE d,ℂ)} (hφ : IsTestFamily ψ Kl φ)
    (j : ℕ) (R : ℝ) :
    Continuous (cutVec (q := q) k hc tν hψ hl hφ j R) := by
  refine continuous_pi fun i => ?_
  exact (taggedImpulse hc hψ hl hφ j (R := max R 1) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    (q := q) tν).continuous.comp (((continuous_apply i).comp continuous_fst).prodMk continuous_snd)

theorem impulses_meas (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hs : 0 ≤ s)
    (hc : Continuous (fun p : ℝ × Pos d => vlasovForce K (f (clampT T p.1)) p.2))
    (k n : ℕ) (tν : Fin m → ℝ) : Measurable (impulses k K K f T tν n) :=
  Measurable.of_eval fun i => measurable_JN hK2 hKb hs hK2.continuousOn hc tν (Fin.castAdd n i)

#print axioms cutVec_cont
#print axioms impulses_meas
end KineticRiesz.Pro.Tagged
