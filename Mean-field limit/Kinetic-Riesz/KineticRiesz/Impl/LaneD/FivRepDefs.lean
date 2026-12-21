module

public import KineticRiesz.Impl.LaneD.FivDensA
public import KineticRiesz.Impl.LaneG.FailEntUpper
public import KineticRiesz.Impl.LaneD.PairInverse

/-!
# th:failure (iv), node Fiv5g (DENS_A): shared definitions of REP_SPLIT (Workers/D/shared/REP_SPLIT.lean.txt, c74a0b96)

Byte-identical copies of the definitions in REP_SPLIT v1, consumed by [B1]-[B3] (lanes J, T, S) and by D's
`rep_of_split` / DENS_A part (A):
* `patOf`: the member pattern of the observed singles in the chart convention (`grpSize d = 2`);
* `chartOmega`: the group data `((C_i, P_i), central internal phase)` of a chart point, with internal phases
  `pairCentral 0 lam N (qParam 0 k_i)` (as in `internalLaw`);
* `goodSet`: the group data covered by the restricted chart (unobserved pair `l`, endpoint `σ`);
* `centCfg`: the central configuration of `centralLaw` at `s = 0`;
* `endPt`: the endpoint map of `failMix` at `s = 0`;
* `selSet`: the selected endpoint set of the one-pair marginal, on group data.
Definitions only. Author D; reviewer B.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.Fiv5

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
  KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal

variable {d : ℕ}

/-- The member pattern of the observed singles in the chart convention (`grpSize d = 2`). -/
def patOf (hd : 2 ≤ d) {k : ℕ} (pat : Fin k → Fin (grpSize d)) : Fin (k - 2) → Fin 2 :=
  fun i => Fin.cast (by simp [grpSize, hd]) (pat ⟨i.val + 2, by omega⟩)

/-- The group data `((C_i, P_i), central internal phase)` of the chart point `z`, with the internal phases
given by `pairCentral` of the chart's pair parameters (as in `internalLaw`). -/
def chartOmega (lam : ℝ) (hd : 2 ≤ d) {n k : ℕ} (l : Fin n) (σ : ℝ) (ρ : Fin n → Pos d × Pos d × PairParam d)
    (pr : ℝ × ℝ × Pos d) (z : Fiv5In d k) : Fin n → (Pos d × Pos d) × Config d (grpSize d) :=
  fun i => ((chartC l ρ z i, chartP ρ z i),
    castCfg (by simp [grpSize, hd]) (pairCentral 0 lam (grpSize d * n)
      (PairInverse.qParam 0 (if i.val = 0 then chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1 else (ρ i).2.2))))

/-- The group data covered by the restricted chart with unobserved pair `l` and endpoint `σ`. -/
def goodSet (lam : ℝ) (hd : 2 ≤ d) {n k : ℕ} (hk : 2 ≤ k) (l : Fin n) (σ : ℝ) (K : Set (PairParam d))
    (R δa : ℝ) : Set (Fin n → (Pos d × Pos d) × Config d (grpSize d)) :=
  {ω | ∃ ρ pr z, z ∈ fiv5SIn hk l σ ρ pr K R δa ∧ ω = chartOmega lam hd l σ ρ pr z}

/-- The central configuration of `centralLaw` at `s = 0`. -/
def centCfg (lam : ℝ) (n : ℕ) (ω : Fin n → (Pos d × Pos d) × Config d (grpSize d)) :
    Config d (grpSize d * n) :=
  grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2)
    (fun i => groupOrbitOf 0 (lam / (grpSize d * n : ℕ)) (ω i).2) 0

/-- The endpoint map of `failMix` at `s = 0`: `S` of the exact motion at `+h` (`σ = 1`), else the exact motion at `-h`. -/
def endPt (δ : FailData d) (lam σ : ℝ) (n : ℕ) (Z : Config d (grpSize d * n)) : Config d (grpSize d * n) :=
  if σ = 1 then
    fun i => (srcS d (exactFlowAt (odeField 0 lam) (-stepH δ.H (grpSize d * n)) (stepH δ.H (grpSize d * n))
        (stepH δ.H (grpSize d * n)) Z i).1,
      srcS d (exactFlowAt (odeField 0 lam) (-stepH δ.H (grpSize d * n)) (stepH δ.H (grpSize d * n))
        (stepH δ.H (grpSize d * n)) Z i).2)
  else exactFlowAt (odeField 0 lam) (-stepH δ.H (grpSize d * n)) (stepH δ.H (grpSize d * n))
    (-stepH δ.H (grpSize d * n)) Z

/-- The selected endpoint set of the one-pair marginal, on group data. -/
def selSet (δ : FailData d) (lam σ : ℝ) {n k : ℕ} (hkn : k ≤ n) (pat : Fin k → Fin (grpSize d))
    (A : Set (Config d k)) : Set (Fin n → (Pos d × Pos d) × Config d (grpSize d)) :=
  {ω | (fun i : Fin k => endPt δ lam σ n (centCfg lam n ω) (onePairIdxA (two_le_grpSize d) hkn pat i)) ∈ A}

end KineticRiesz.Impl.LaneD.Fiv5
