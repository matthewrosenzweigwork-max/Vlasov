module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
/-! Statement surface reconstructed from the independently reviewed frozen declarations of the released kinetic Riesz development. Deliberate proof holes occur only at the explicitly compared theorem declarations. Definitions are taken verbatim from the release; Solution imports the unchanged proved declarations. -/
section
set_option autoImplicit false
public section
namespace PalomarKR15
open MeasureTheory
/-- Position space `ℝ^d` (R-1). -/
abbrev Pos (d : ℕ) := EuclideanSpace ℝ (Fin d)
end PalomarKR15
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR15
open MeasureTheory
/-- Phase space `𝔻 = ℝ^d × ℝ^d`, `z = (x, v)` (L119). Product (max) norm, R-2 / W-2. -/
abbrev Phase (d : ℕ) := Pos d × Pos d
end PalomarKR15
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR15
/-- Configurations `𝐙 = (Z_1, …, Z_N) ∈ 𝔻^N` (𝔻 at l.119). -/
abbrev Config (d N : ℕ) := Fin N → Phase d
end PalomarKR15
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR15.LaneG
open MeasureTheory Filter Topology Set
/-- `B = N^{-D}` (l.6166). -/
@[expose] def sepB (D : ℝ) (N : ℕ) : ℝ := (N : ℝ) ^ (-D)
end PalomarKR15.LaneG
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR15.LaneG
open MeasureTheory Filter Topology Set
/-- The allowed set for centers and boosts (l.6159-6181): concentric closed balls, all center
distances `> 8B`, eq:count for `s > 0`, the four-ball condition for `s = 0`. -/
@[expose] def IsAllowedCenters (d : ℕ) (s D ρC ρP C₀ R₀ r ρ₄ c : ℝ) (m n : ℕ)
    (C P : Fin n → Pos d) : Prop :=
  (∀ i, ‖C i‖ ≤ ρC ∧ ‖P i‖ ≤ ρP) ∧
    (∀ i l, i ≠ l → 8 * sepB D (m * n) < ‖C i - C l‖) ∧
    (0 < s → ∀ i, ∀ R ∈ Icc (sepB D (m * n)) R₀,
      ((Finset.univ.filter fun l => l ≠ i ∧ ‖C l - C i‖ ≤ R).card : ℝ) ≤
        C₀ * (((m * n : ℕ) : ℝ) * R ^ d + Real.log (m * n : ℕ))) ∧
    (s = 0 → ∀ j : Fin d, (j.val = 0 ∨ j.val = d - 1) → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      c * n ≤ ((Finset.univ.filter fun i => ‖C i - (σ * r) • EuclideanSpace.single j (1 : ℝ)‖ ≤ ρ₄).card : ℝ))
end PalomarKR15.LaneG
end
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR15
/-- Distinct positions (`Ω_N`, l.971). -/
def NoCollision {d N : ℕ} (Z : Config d N) : Prop :=
  ∀ i j, i ≠ j → (Z i).1 ≠ (Z j).1
end PalomarKR15
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR15.LaneG
open MeasureTheory Filter Topology Set
/-- Two-sided collision-free solution of `ż = F(z)` on `[a,b]` with `z 0 = Z₀` (callers use `a ≤ 0 ≤ b`). -/
@[expose] def IsCFSolutionIcc {d N : ℕ} (F : Config d N → Config d N) (a b : ℝ) (Z₀ : Config d N)
    (z : ℝ → Config d N) : Prop :=
  z 0 = Z₀ ∧ (∀ t ∈ Icc a b, NoCollision (z t)) ∧
    ∀ t ∈ Icc a b, HasDerivWithinAt z (F (z t)) (Icc a b) t
end PalomarKR15.LaneG
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR15.LaneG
open MeasureTheory Filter Topology Set
/-- Positions and velocities with sum zero (l.6067). -/
@[expose] def IsMeanZero {d m : ℕ} (X : Config d m) : Prop :=
  ∑ a, (X a).1 = 0 ∧ ∑ a, (X a).2 = 0
end PalomarKR15.LaneG
end
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR15
/-- Pair field `𝐙 ↦ (v_i, c ∑_{j ≠ i} K(x_i - x_j))_i`. -/
noncomputable def pairField {d N : ℕ} (c : ℝ) (K : Pos d → Pos d) (Z : Config d N) : Config d N :=
  fun i => ((Z i).2, c • ∑ j ∈ Finset.univ.filter (· ≠ i), K ((Z i).1 - (Z j).1))
end PalomarKR15
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR15
open MeasureTheory
/-- `eq:potential` (L88-89): `K_s(x) = x / |x|^{s+2}`. Value at `0` is `0`, watch W-1. -/
@[expose] noncomputable def rieszForce {d : ℕ} (s : ℝ) (x : Pos d) : Pos d :=
  (‖x‖ ^ (s + 2))⁻¹ • x
end PalomarKR15
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR15.LaneG
open MeasureTheory Filter Topology Set
/-- An isolated group motion: global collision-free solution of the group's own equations with
coupling `c` (`c = λ/N`, "the equation without the other groups", l.5835-5839, l.6062-6066). -/
@[expose] def IsGroupOrbit {d m : ℕ} (s c : ℝ) (w : ℝ → Config d m) : Prop :=
  (∀ t, NoCollision (w t)) ∧ ∀ t, HasDerivAt w (pairField c (rieszForce s) (w t)) t
end PalomarKR15.LaneG
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR15.LaneG
open MeasureTheory Filter Topology Set
/-- Pair parameters `(p, η or b, A, B, u₀)` (l.5841-5853, l.5891-5895). -/
abbrev PairParam (d : ℕ) := ℝ × ℝ × Pos d × Pos d × ℝ
end PalomarKR15.LaneG
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR15.LaneG
open MeasureTheory Filter Topology Set
/-- The two members at `±y` with velocities `±y'` (positions `C + tP ± y(t)`, l.5835). -/
@[expose] def pairConfig {d : ℕ} (y v : Pos d) : Config d 2 := ![(y, v), (-y, -v)]
end PalomarKR15.LaneG
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR15.LaneG
open MeasureTheory Filter Topology Set
/-- `κ = 2^{-s-1} λ / N` (l.5838). -/
@[expose] def pairKappa (s lam : ℝ) (N : ℕ) : ℝ := (2 : ℝ) ^ (-s - 1) * lam / N
end PalomarKR15.LaneG
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR15.LaneG
open MeasureTheory Filter Topology Set
/-- Closest-approach radius: `r₀ = (2κ/(s p² η))^{1/s}` (l.5852) for `s > 0`;
`r₀ = exp(-p²/(2κ))` (eq:logorbit, l.5893) for `s = 0`. Here `e` is `η` resp. `b`. -/
@[expose] def pairR0 (s lam : ℝ) (N : ℕ) (p e : ℝ) : ℝ :=
  if s = 0 then Real.exp (-(p ^ 2) / (2 * pairKappa s lam N))
  else (2 * pairKappa s lam N / (s * p ^ 2 * e)) ^ (1 / s)
end PalomarKR15.LaneG
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR15.LaneG
open MeasureTheory Filter Topology Set
/-- Time of closest approach measured from the central time: the central phase is the phase at time
`r₀u₀/p` after closest approach (l.5853), resp. at scaled time `u₀` (eq:logorbit). -/
@[expose] def pairTau (s lam : ℝ) (N : ℕ) (p e u₀ : ℝ) : ℝ :=
  if s = 0 then -(u₀ * pairR0 s lam N p e / Real.sqrt (pairKappa s lam N))
  else -(pairR0 s lam N p e * u₀ / p)
end PalomarKR15.LaneG
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR15.LaneG
open MeasureTheory Filter Topology Set
/-- Tangential speed at closest approach: `p √(1-η)` (l.5852); for `s = 0`, `y' = r₀ (√κ/r₀) b B`. -/
@[expose] def pairV0 (s lam : ℝ) (N : ℕ) (p e : ℝ) : ℝ :=
  if s = 0 then Real.sqrt (pairKappa s lam N) * e else p * Real.sqrt (1 - e)
end PalomarKR15.LaneG
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR15.LaneG
open MeasureTheory Filter Topology Set
/-- `w` is the isolated pair orbit with parameters `k` (`N` total particles): it passes through
closest approach `(r₀A, v₀B)` at time `pairTau`. -/
@[expose] def IsPairOrbit {d : ℕ} (s lam : ℝ) (N : ℕ) (k : PairParam d) (w : ℝ → Config d 2) : Prop :=
  IsGroupOrbit s (lam / N) w ∧
    w (pairTau s lam N k.1 k.2.1 k.2.2.2.2) =
      pairConfig (pairR0 s lam N k.1 k.2.1 • k.2.2.1) (pairV0 s lam N k.1 k.2.1 • k.2.2.2.1)
end PalomarKR15.LaneG
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR15.LaneG
open MeasureTheory Filter Topology Set
/-- Domain of the pair parametrization: `p > 0`, `0 < η < 1` (`s > 0`) resp. `b > 0` (`s = 0`),
`A, B` orthonormal. -/
@[expose] def IsPairParamDomain {d : ℕ} (s : ℝ) (k : PairParam d) : Prop :=
  0 < k.1 ∧ (0 < s → 0 < k.2.1 ∧ k.2.1 < 1) ∧ (s = 0 → 0 < k.2.1) ∧
    ‖k.2.2.1‖ = 1 ∧ ‖k.2.2.2.1‖ = 1 ∧ inner ℝ k.2.2.1 k.2.2.2.1 = 0
end PalomarKR15.LaneG
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR15.LaneG
open MeasureTheory Filter Topology Set
/-- `w` is the isolated triple orbit whose central phase is `X` in internal units
(length and time in units `(λ/N)^{1/s}`, l.6062-6063; velocities unscaled). -/
@[expose] def IsTripleOrbit {d : ℕ} (s lam : ℝ) (N : ℕ) (X : Config d 3) (w : ℝ → Config d 3) : Prop :=
  IsGroupOrbit s (lam / N) w ∧ w 0 = fun a => ((lam / N) ^ (1 / s) • (X a).1, (X a).2)
end PalomarKR15.LaneG
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR15.LaneG
open MeasureTheory Filter Topology Set
/-- `A_N` (l.6211-6213, constant normalized to one; `A_N = N^{20}` for `s = 0`, l.6225). -/
@[expose] def accelA (d : ℕ) (s D : ℝ) (N : ℕ) : ℝ :=
  if s = 0 then (N : ℝ) ^ (20 : ℝ)
  else (1 + Real.log N) ^ 2 * (1 + sepB D N ^ ((d : ℝ) - s - 1) + (N : ℝ)⁻¹ * sepB D N ^ (-s - 1))
end PalomarKR15.LaneG
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR15.LaneG
open MeasureTheory Filter Topology Set
/-- Member `a` of group `i` at time `t` of the isolated motions: `x̂ = C_i + tP_i + y_{i,a}(t)`,
`v̂ = P_i + y'_{i,a}(t)` (l.6205-6206). At `t = 0`: the central configuration. -/
@[expose] def grpConfig {d m n : ℕ} (C P : Fin n → Pos d) (w : Fin n → ℝ → Config d m) (t : ℝ) :
    Config d (m * n) :=
  fun j => (C (finProdFinEquiv.symm j).2 + t • P (finProdFinEquiv.symm j).2 +
      (w (finProdFinEquiv.symm j).2 t (finProdFinEquiv.symm j).1).1,
    P (finProdFinEquiv.symm j).2 + (w (finProdFinEquiv.symm j).2 t (finProdFinEquiv.symm j).1).2)
end PalomarKR15.LaneG
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR15.LaneG
open MeasureTheory Filter Topology Set
/-- `L_N = A_N / B` (l.6213; `L_N = N^{20}` for `s = 0`, l.6225). -/
@[expose] def lipL (d : ℕ) (s D : ℝ) (N : ℕ) : ℝ :=
  if s = 0 then (N : ℝ) ^ (20 : ℝ) else accelA d s D N / sepB D N
end PalomarKR15.LaneG
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR15.LaneG
open MeasureTheory Filter Topology Set
/-- `h = N^{-H}` (l.6166). -/
@[expose] def stepH (H : ℝ) (N : ℕ) : ℝ := (N : ℝ) ^ (-H)
end PalomarKR15.LaneG
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR15.LaneG
open MeasureTheory Filter Topology Set
/-- Reference triple `(-1,0,1)` at rest (sec:triple, l.6068-6069), along the coordinate `j`. -/
@[expose] def tripleRef {d : ℕ} (j : Fin d) : Config d 3 :=
  ![(-(EuclideanSpace.single j 1), 0), (0, 0), (EuclideanSpace.single j 1, 0)]
end PalomarKR15.LaneG
end
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR15
/-- eq:ode (l.92-95) with coupling `κ` (l.5773; `κ = 1` is eq:ode): normalization `κ/N`,
Riesz force `K_s`. -/
noncomputable def odeField {d N : ℕ} (s : ℝ) (κ : ℝ) : Config d N → Config d N :=
  pairField (κ / N) (rieszForce s)
end PalomarKR15
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR15.LaneG
open MeasureTheory Filter Topology Set
/-- Candidate v1.1 (P-1 hoist, P-3 cap invariance): lem:perturb (l.6226-6236), stated for every compact parameter restriction; pairs for
`d ≥ 2`, triples for `d = 1`. Exact solution in the R-6b form; no pushforward (R-W3 not triggered). -/
@[expose] def PerturbStatement (d : ℕ) (s : ℝ) : Prop :=
    -- pairs (d ≥ 2)
    (2 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ D H : ℝ,
      ((0 < s → 1 / (d : ℝ) < D ∧ D < H ∧ H < 1 / s) ∧ (s = 0 → D = 3 ∧ H = 1000)) →
      ∀ ρC ρP C₀ R₀ r ρ₄ c : ℝ, 0 < ρC → 0 < ρP → 0 < C₀ → 2 * ρC < R₀ →
      (s = 0 → 0 < ρ₄ ∧ 0 < r ∧ r + ρ₄ < ρC ∧ 0 < c) →
      ∀ K : Set (PairParam d), IsCompact K → (∀ k ∈ K, IsPairParamDomain s k) →
      (∀ N : ℕ, 0 < N → ∀ k ∈ K, ∃ w, IsPairOrbit s lam N k w) ∧
      ∃ Cst : ℝ, 0 < Cst ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ 2 * n →
        (∀ (C P : Fin n → Pos d) (w : Fin n → ℝ → Config d 2),
          IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c 2 n C P →
          (∀ i, ∃ k ∈ K, IsPairOrbit s lam (2 * n) k (w i)) →
          ∃ x : ℝ → Config d (2 * n),
            IsCFSolutionIcc (odeField s lam) (-stepH H (2 * n)) (stepH H (2 * n)) (grpConfig C P w 0) x ∧
            (∀ x', IsCFSolutionIcc (odeField s lam) (-stepH H (2 * n)) (stepH H (2 * n))
                (grpConfig C P w 0) x' → ∀ t ∈ Icc (-stepH H (2 * n)) (stepH H (2 * n)), x' t = x t) ∧
            ∀ t ∈ Icc (-stepH H (2 * n)) (stepH H (2 * n)), ∀ j,
              ‖(x t j).1 - (grpConfig C P w t j).1‖ ≤ Cst * t ^ 2 * accelA d s D (2 * n) ∧
              ‖(x t j).2 - (grpConfig C P w t j).2‖ ≤ Cst * |t| * accelA d s D (2 * n)) ∧
        ∀ (C P C' P' : Fin n → Pos d) (w : Fin n → ℝ → Config d 2),
          IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c 2 n C P →
          IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c 2 n C' P' →
          (∀ i, ∃ k ∈ K, IsPairOrbit s lam (2 * n) k (w i)) →
          ∀ x x' : ℝ → Config d (2 * n),
            IsCFSolutionIcc (odeField s lam) (-stepH H (2 * n)) (stepH H (2 * n)) (grpConfig C P w 0) x →
            IsCFSolutionIcc (odeField s lam) (-stepH H (2 * n)) (stepH H (2 * n)) (grpConfig C' P' w 0) x' →
            ∀ t ∈ Icc (-stepH H (2 * n)) (stepH H (2 * n)), ∀ j,
              max (‖((x t j).1 - (grpConfig C P w t j).1) - ((x' t j).1 - (grpConfig C' P' w t j).1)‖ /
                    stepH H (2 * n))
                  ‖((x t j).2 - (grpConfig C P w t j).2) - ((x' t j).2 - (grpConfig C' P' w t j).2)‖ ≤
                Cst * stepH H (2 * n) ^ 2 * lipL d s D (2 * n) *
                  ⨆ i, max (‖C i - C' i‖ / stepH H (2 * n)) ‖P i - P' i‖) ∧
    -- triples (d = 1, 0 < s < 1)
    -- (P-1) the neighbourhood depends only on s (sec:triple); λ, D, H and the allowed-set
    -- parameters are chosen after it
    (∀ hd : d = 1, ∃ U ∈ 𝓝 (tripleRef (⟨0, hd.symm ▸ Nat.zero_lt_one⟩ : Fin d)),
      ∀ lam : ℝ, 0 < lam → ∀ D H : ℝ,
      ((0 < s → 1 / (d : ℝ) < D ∧ D < H ∧ H < 1 / s) ∧ (s = 0 → D = 3 ∧ H = 1000)) →
      ∀ ρC ρP C₀ R₀ r ρ₄ c : ℝ, 0 < ρC → 0 < ρP → 0 < C₀ → 2 * ρC < R₀ →
      (s = 0 → 0 < ρ₄ ∧ 0 < r ∧ r + ρ₄ < ρC ∧ 0 < c) →
      ∀ K : Set (Config d 3), IsCompact K → K ⊆ U → (∀ X ∈ K, IsMeanZero X) →
      (∀ N : ℕ, 0 < N → ∀ X ∈ K, ∃ w, IsTripleOrbit s lam N X w) ∧
      ∃ Cst : ℝ, 0 < Cst ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ 3 * n →
        (∀ (C P : Fin n → Pos d) (w : Fin n → ℝ → Config d 3),
          IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c 3 n C P →
          (∀ i, ∃ X ∈ K, IsTripleOrbit s lam (3 * n) X (w i)) →
          ∃ x : ℝ → Config d (3 * n),
            IsCFSolutionIcc (odeField s lam) (-stepH H (3 * n)) (stepH H (3 * n)) (grpConfig C P w 0) x ∧
            (∀ x', IsCFSolutionIcc (odeField s lam) (-stepH H (3 * n)) (stepH H (3 * n))
                (grpConfig C P w 0) x' → ∀ t ∈ Icc (-stepH H (3 * n)) (stepH H (3 * n)), x' t = x t) ∧
            ∀ t ∈ Icc (-stepH H (3 * n)) (stepH H (3 * n)), ∀ j,
              ‖(x t j).1 - (grpConfig C P w t j).1‖ ≤ Cst * t ^ 2 * accelA d s D (3 * n) ∧
              ‖(x t j).2 - (grpConfig C P w t j).2‖ ≤ Cst * |t| * accelA d s D (3 * n)) ∧
        ∀ (C P C' P' : Fin n → Pos d) (w : Fin n → ℝ → Config d 3),
          IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c 3 n C P →
          IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c 3 n C' P' →
          (∀ i, ∃ X ∈ K, IsTripleOrbit s lam (3 * n) X (w i)) →
          ∀ x x' : ℝ → Config d (3 * n),
            IsCFSolutionIcc (odeField s lam) (-stepH H (3 * n)) (stepH H (3 * n)) (grpConfig C P w 0) x →
            IsCFSolutionIcc (odeField s lam) (-stepH H (3 * n)) (stepH H (3 * n)) (grpConfig C' P' w 0) x' →
            ∀ t ∈ Icc (-stepH H (3 * n)) (stepH H (3 * n)), ∀ j,
              max (‖((x t j).1 - (grpConfig C P w t j).1) - ((x' t j).1 - (grpConfig C' P' w t j).1)‖ /
                    stepH H (3 * n))
                  ‖((x t j).2 - (grpConfig C P w t j).2) - ((x' t j).2 - (grpConfig C' P' w t j).2)‖ ≤
                Cst * stepH H (3 * n) ^ 2 * lipL d s D (3 * n) *
                  ⨆ i, max (‖C i - C' i‖ / stepH H (3 * n)) ‖P i - P' i‖)
end PalomarKR15.LaneG
end
end
end

public section
/-- Perturbation estimate (Lemma 5.1 of the manuscript). -/
theorem PalomarKR15.LaneG.lem_perturb (d : ℕ) (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) : PalomarKR15.LaneG.PerturbStatement d s := by sorry
end
