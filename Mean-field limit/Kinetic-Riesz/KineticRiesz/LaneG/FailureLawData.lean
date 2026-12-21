module

public import KineticRiesz.LaneG.FailureLawGen
public import KineticRiesz.LaneG.PolarLaw
public import KineticRiesz.LaneG.PairOrbit
public import KineticRiesz.Frozen.LaneG.IsGroupOrbit
public import KineticRiesz.Frozen.LaneG.IsPairParamDomain
public import KineticRiesz.Frozen.LaneG.IsPairOrbit
public import KineticRiesz.Frozen.Shared.densMeas

/-!
# th:failure, node F6b-2: the concrete objects `failF`, `failLaw`

Source l.5820-5833 (group law: centre/boost with smooth radial densities, independent internal phase),
l.5841-5853 (pairs: `p`, caps `n₋`, `n₊ = S`-image, `u₀`), l.6132-6138 (triples: smooth law of the
central phase in the mean-zero subspace, internal units), eq:fixed l.6144 (`f° = law(C, P + U₋)`),
l.6152-6156 (compact restrictions, "concentric closed balls strictly inside their supports"; level `j`),
l.6160-6181 (allowed set, `h = N^{-H}`, `B = N^{-D}`).
The numerical data (densities, radii, allowed-set constants, `D`, `H`) form a `FailData` bundle;
F5 fixes an admissible bundle. Every interface of FAILURE_SPLIT.md is read with
`fc := failF δ s`, `P := failLaw δ s`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter ProbabilityTheory KineticRiesz.LaneG
open scoped ENNReal

/-- Number of particles per group: pairs for `d ≥ 2`, triples on the line. -/
@[expose] def grpSize (d : ℕ) : ℕ := if 2 ≤ d then 2 else 3

/-- Numerical data of the construction. Radial densities `rC, rP` of centre and boost (balls of
radii `ρC, ρP`); pair data `π` (law of `p`), `g` (cap density of `n₋` on the sphere), `ϑ` (law of
`u₀`); triple data `χ` (density of the central phase in the mean-zero subspace, internal units,
in the coordinates `meanZeroLift`); allowed-set constants. -/
structure FailData (d : ℕ) where
  rC : ℝ → ℝ
  rP : ℝ → ℝ
  ρC : ℝ
  ρP : ℝ
  π : ℝ → ℝ
  g : Pos d → ℝ
  ϑ : ℝ → ℝ
  χ : Config d 2 → ℝ
  C₀ : ℝ
  R₀ : ℝ
  r : ℝ
  ρ₄ : ℝ
  c₄ : ℝ
  D : ℝ
  H : ℝ

variable {d : ℕ}

/-- Relabel along an equality of sizes. -/
@[expose] def castCfg {a b : ℕ} (h : a = b) (Z : Config d a) : Config d b :=
  fun i => Z (Fin.cast h.symm i)

/-- Coordinates of the mean-zero subspace of triple phases (l.6067): `(Y₀, Y₁, -Y₀-Y₁)`. -/
@[expose] def meanZeroLift (Y : Config d 2) : Config d 3 :=
  ![Y 0, Y 1, -(Y 0) - Y 1]

/-- The isolated group motion through `X` at time `0` with coupling `c` (chosen; unique by
ODE uniqueness), and the constant path when there is none. -/
@[expose] def groupOrbitOf {m : ℕ} (s c : ℝ) (X : Config d m) : ℝ → Config d m :=
  open Classical in
  if h : ∃ w : ℝ → Config d m, IsGroupOrbit s c w ∧ w 0 = X then Classical.choose h else fun _ => X

/-- Law of the pair parameters `(p, n₋, n₊, u₀)`: independent, `n₊` the `S`-image of the cap law. -/
@[expose] def pairParamLaw (π ϑ : ℝ → ℝ) (g : Pos d → ℝ) : Measure (ℝ × Pos d × Pos d × ℝ) :=
  ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (π x)).prod
    (((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
        Subtype.val).prod
      ((((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
          Subtype.val).map (srcS d)).prod
        ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϑ x))))

/-- Central relative phase of the pair with parameters `q` (the spec of FAILURE_SPLIT.md I1). -/
@[expose] def pairCentral (s lam : ℝ) (N : ℕ) (q : ℝ × Pos d × Pos d × ℝ) : Config d 2 :=
  open Classical in
  if h : ∃ z : Config d 2, ∃ k : PairParam d, IsPairParamDomain s k ∧ k.1 = q.1 ∧
      pairNMinus s k = q.2.1 ∧ pairNPlus s k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧
      ∃ w, IsPairOrbit s lam N k w ∧ w 0 = z
  then Classical.choose h else 0

/-- Law of the internal central phase of one group (`N` particles in all, coupling `lam`). -/
@[expose] def internalLaw (δ : FailData d) (s lam : ℝ) (N : ℕ) : Measure (Config d (grpSize d)) :=
  if h : 2 ≤ d then
    (pairParamLaw δ.π δ.ϑ δ.g).map fun q =>
      castCfg (by simp [grpSize, h]) (pairCentral s lam N q)
  else
    ((volume : Measure (Config d 2)).withDensity fun Y => ENNReal.ofReal (δ.χ Y)).map fun Y =>
      castCfg (by simp [grpSize, h])
        (fun a => (((lam / N) ^ (1 / s)) • (meanZeroLift Y a).1, (meanZeroLift Y a).2) : Config d 3)

/-- Restricted centre/boost law at level `j`: radial densities conditioned on the concentric balls
of radii `(1 - 1/(j+2)) ρC`, `(1 - 1/(j+2)) ρP`. -/
@[expose] def cpLaw (δ : FailData d) (j : ℕ) : Measure (Pos d × Pos d) :=
  (((volume : Measure (Pos d)).withDensity fun x => ENNReal.ofReal (δ.rC ‖x‖)).prod
      ((volume : Measure (Pos d)).withDensity fun v => ENNReal.ofReal (δ.rP ‖v‖)))[|
    Metric.closedBall (0 : Pos d) ((1 - 1 / ((j : ℝ) + 2)) * δ.ρC) ×ˢ
      Metric.closedBall (0 : Pos d) ((1 - 1 / ((j : ℝ) + 2)) * δ.ρP)]

/-- Limiting incoming velocity of member `a` of the triple with central phase `X` (internal units). -/
@[expose] def tripleU (s : ℝ) (X : Config d 3) (a : Fin 3) : Pos d :=
  limUnder atBot fun t => (groupOrbitOf s 1 X t a).2

/-- `f° = law(C, P + U₋)` (eq:fixed). Pairs: `fcircDens` with the symmetrised velocity density
`pairVelDens` of `U₋ = ±p n₋`. Triples: `U₋` of a uniformly chosen member. -/
@[expose] def failF (δ : FailData d) (s : ℝ) (z : Phase d) : ℝ :=
  if 2 ≤ d then fcircDens δ.rC δ.rP (pairVelDens δ.π δ.g) z
  else δ.rC ‖z.1‖ * ((3 : ℝ)⁻¹ * ∑ a : Fin 3, ∫ Y, δ.rP ‖z.2 - tripleU s (meanZeroLift Y) a‖ * δ.χ Y)

/-- Q°_N for `N = grpSize d * n`: restriction level `j`, coupling `lam`. -/
@[expose] def failLaw (δ : FailData d) (s : ℝ) (j : ℕ) (lam : ℝ) (n : ℕ) :
    Measure (Config d (grpSize d * n)) :=
  failLawGen s lam δ.H (cpLaw δ j) (internalLaw δ s lam (grpSize d * n))
    (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
    (fun X => groupOrbitOf s (lam / (grpSize d * n : ℕ)) X)

theorem isSymmetric_failLaw (δ : FailData d) (s : ℝ) (j : ℕ) (lam : ℝ) (n : ℕ) :
    IsSymmetric (failLaw δ s j lam n) :=
  isSymmetric_failLawGen _ _ _ _ _ _ _

/-- Probability of Q°, given probability laws for the group data (discharged for the bundle fixed
in F5) and positive probability of the allowed event (B's sampling theorems, eventually in `n`). -/
theorem isProbabilityMeasure_failLaw (δ : FailData d) (s : ℝ) (j : ℕ) (lam : ℝ) (n : ℕ)
    [IsProbabilityMeasure (cpLaw δ j)] [IsProbabilityMeasure (internalLaw δ s lam (grpSize d * n))]
    (hpos : Measure.pi (fun _ : Fin n => (cpLaw δ j).prod (internalLaw δ s lam (grpSize d * n)))
      {ω | IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
        (fun i => (ω i).1.1) (fun i => (ω i).1.2)} ≠ 0) :
    IsProbabilityMeasure (failLaw δ s j lam n) :=
  isProbabilityMeasure_failLawGen _ _ _ _ _ _ _ hpos

theorem grpSize_eq (d : ℕ) : grpSize d = if 2 ≤ d then 2 else 3 := rfl

end KineticRiesz.Impl.LaneG.Failure
