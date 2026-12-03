/- Statement audit, definition checks (final verification 2026-12-03).
   Literal defining equations of the frozen definitions in the types of the eight targets, carrier
   checks (Euclidean phase metric, sup metric and Borel σ-algebra on path space, Lebesgue volume on
   phase space), and a non-vacuity check for the launch hypothesis.
   Run from the repository root:  lake env lean <this file>
   EXPECTED OUTPUT: no errors, no warnings, no `sorry`; exactly one `#check` line:
     TerminalFieldCoulomb.Existence.exists_standardLaunch {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) (N : ℕ) :
       ∃ Ω, ∃ (_ : MeasurableSpace Ω), ∃ P, IsProbabilityMeasure P ∧ ∃ X₀ V₀ W, IsStandardLaunch P N f₀ X₀ V₀ W
   (modulo line wrapping by the pretty printer). -/
import Mathlib
import TerminalFieldCoulomb.EndToEnd
import TerminalFieldCoulomb.Existence.StandardLaunchExists

open MeasureTheory ProbabilityTheory Filter Topology Set TerminalFieldCoulomb
open scoped ENNReal NNReal

-- Carriers (L18, L22, L28, L39)
example : Space = EuclideanSpace ℝ (Fin 3) := rfl
example : Phase = WithLp 2 (Space × Space) := rfl
example (T : ℝ) : PathSpace T = C(Icc (0 : ℝ) T, Phase) := rfl
example (x v : Space) : (phase x v).pos = x := rfl
example (x v : Space) : (phase x v).vel = v := rfl
-- Euclidean (L²) distance on phase space (L28), not the `Prod` sup metric
example (x v x' v' : Space) :
    dist (phase x v) (phase x' v') = Real.sqrt (dist x x' ^ 2 + dist v v' ^ 2) :=
  WithLp.prod_dist_eq_of_L2 (phase x v) (phase x' v')
-- Supremum distance on 𝒞 (L39) and Borel σ-algebra on 𝒞
example (T C : ℝ) (hC : 0 ≤ C) (γ η : PathSpace T) :
    dist γ η ≤ C ↔ ∀ s, dist (γ s) (η s) ≤ C :=
  ContinuousMap.dist_le hC
example (T : ℝ) : (inferInstance : MeasurableSpace (PathSpace T)) = borel (PathSpace T) := rfl
-- Lebesgue volume on ℝ⁶ = ℝ³ × ℝ³ (densities in L18 are Lebesgue densities)
example : MeasurePreserving (@WithLp.ofLp 2 (Space × Space))
    (volume : Measure Phase) (volume : Measure (Space × Space)) :=
  WithLp.volume_preserving_ofLp Space Space

-- Uncut repulsive Coulomb force K = -∇|x|⁻¹ = x/|x|³ (L18) and 1/N pair force (L25)
example (x : Space) : coulombForce x = (‖x‖ ^ 3)⁻¹ • x := rfl
example (N : ℕ) (x : Fin N → Space) (i : Fin N) :
    pairForce N x i = (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, coulombForce (x i - x j) := rfl

-- Datum (L18): nonnegative C¹_c probability density
example (f₀ : Phase → ℝ) : IsAdmissibleDatum f₀ ↔
    (∀ z, 0 ≤ f₀ z) ∧ ContDiff ℝ 1 f₀ ∧ HasCompactSupport f₀ ∧ ∫ z, f₀ z = 1 := Iff.rfl
example (g : Phase → ℝ) : densityLaw g = volume.withDensity fun z => ENNReal.ofReal (g z) := rfl

-- Vlasov–Poisson (L18-20), normalization E = K * ρ
example (f : ℝ → Phase → ℝ) (t : ℝ) (x : Space) :
    spatialDensity f t x = ∫ v, f t (phase x v) := rfl
example (f : ℝ → Phase → ℝ) (t : ℝ) (x : Space) :
    coulombField f t x = ∫ y, spatialDensity f t y • coulombForce (x - y) := rfl
example (f₀ : Phase → ℝ) (f : ℝ → Phase → ℝ) : IsC1VlasovPoissonSolution 1 f₀ f ↔
    (ContDiffOn ℝ 1 (fun p : ℝ × Phase => f p.1 p.2) (Ici 0 ×ˢ univ) ∧
    f 0 = f₀ ∧
    (∀ t, 0 ≤ t → ∀ x, Integrable fun v => f t (phase x v)) ∧
    (∀ t, 0 ≤ t → ∀ x, Integrable fun y => spatialDensity f t y • coulombForce (x - y)) ∧
    (∀ t, 0 ≤ t → ∀ x v,
      fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2) (Ici 0 ×ˢ univ) (t, phase x v)
        (1, phase v ((1 : ℝ) • coulombField f t x)) = 0)) := Iff.rfl
example (f : ℝ → Phase → ℝ) : HasLocallyBoundedSupport f ↔
    ∀ T : ℝ, ∃ R : ℝ, ∀ t ∈ Icc 0 T, ∀ x v, f t (phase x v) ≠ 0 → ‖x‖ ≤ R ∧ ‖v‖ ≤ R := Iff.rfl

-- Characteristics (L39, L304)
example (T : ℝ) (f : ℝ → Phase → ℝ) (Φ : Phase → ℝ → Phase) : IsCharacteristicFlow T f Φ ↔
    ∀ z, ContinuousOn (Φ z) (Icc 0 T) ∧ ∀ s ∈ Icc (0 : ℝ) T,
      (Φ z s).pos = z.pos + ∫ r in (0 : ℝ)..s, (Φ z r).vel ∧
      (Φ z s).vel = z.vel + ∫ r in (0 : ℝ)..s, coulombField f r (Φ z r).pos := Iff.rfl
example (T : ℝ) (f : ℝ → Phase → ℝ) (Φ : Phase → ℝ → Phase) (hΦ : IsCharacteristicFlow T f Φ)
    (z : Phase) (s : Icc (0 : ℝ) T) : characteristicPath T f Φ hΦ z s = Φ z s := rfl

-- Wasserstein, couplings, empirical measures (L28, L37, L41)
example {X : Type*} [MeasurableSpace X] [EDist X] (p : ℝ≥0∞) (μ ν : Measure X) :
    wasserstein p μ ν =
      ⨅ (π : Measure (X × X)) (_ : π.fst = μ ∧ π.snd = ν),
        eLpNorm (fun z : X × X => edist z.1 z.2) p π := rfl
example {X : Type*} [MeasurableSpace X] {N : ℕ} (z : Fin N → X) :
    empiricalMeasure z = (N : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (z i) := rfl

-- Particle system (L22-28, L35, L110)
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : ℕ) (f₀ : Phase → ℝ)
    (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space) :
    IsStandardLaunch P N f₀ X₀ V₀ W ↔
      (Measurable fun ω => (X₀ ω, V₀ ω)) ∧
      (∀ i t, Measurable (W i t)) ∧
      (∀ i k, IsBrownianReal (fun t ω => W i t ω k) P) ∧
      iIndepFun (fun (ik : Fin N × Fin 3) ω => fun t : ℝ≥0 => W ik.1 t ω ik.2) P ∧
      (∀ i, HasLaw (fun ω => phase (X₀ ω i) (V₀ ω i)) (densityLaw f₀) P) ∧
      iIndepFun (fun i ω => phase (X₀ ω i) (V₀ ω i)) P ∧
      IndepFun (fun ω => (X₀ ω, V₀ ω)) (fun ω i t => W i t ω) P := Iff.rfl
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : ℕ) (ν : ℝ)
    (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space) (X V : ℝ≥0 → Ω → Fin N → Space) :
    IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V ↔
      (∀ t, Measurable[launchFiltration P X₀ V₀ W t] fun ω => (X t ω, V t ω)) ∧
      (∀ ω i, Continuous (fun t => X t ω i) ∧ Continuous (fun t => V t ω i)) ∧
      (∀ᵐ ω ∂P, X 0 ω = X₀ ω ∧ V 0 ω = V₀ ω) ∧
      (∀ᵐ ω ∂P, ∀ t i j, i ≠ j → X t ω i ≠ X t ω j) ∧
      (∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i : Fin N),
        IntegrableOn (fun s : ℝ => pairForce N (X s.toNNReal ω) i) (Icc 0 t) ∧
        X t ω i = X 0 ω i + (∫ s in Icc (0 : ℝ) t, V s.toNNReal ω i) ∧
        V t ω i = V 0 ω i + (∫ s in Icc (0 : ℝ) t, pairForce N (X s.toNNReal ω) i) +
          Real.sqrt (2 * ν) • W i t ω) := Iff.rfl
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space) (t : ℝ≥0) :
    launchFiltration P X₀ V₀ W t =
      MeasurableSpace.comap (fun ω => (X₀ ω, V₀ ω)) inferInstance ⊔
        (⨆ s ≤ t, MeasurableSpace.comap (fun ω i => W i s ω) inferInstance) ⊔
        MeasurableSpace.generateFrom {s | MeasurableSet s ∧ P s = 0} := rfl
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : ℕ) (ν : ℝ)
    (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space) :
    PathwiseUnique P N ν X₀ V₀ W ↔
      ∀ X V X' V', IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V →
        IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X' V' →
          ∀ᵐ ω ∂P, ∀ t, X t ω = X' t ω ∧ V t ω = V' t ω := Iff.rfl
example (T : ℝ) {Ω : Type*} {N : ℕ} (X V : ℝ≥0 → Ω → Fin N → Space)
    (h : ∀ ω i, Continuous (fun t => X t ω i) ∧ Continuous (fun t => V t ω i)) (ω : Ω) (i : Fin N)
    (s : Icc (0 : ℝ) T) :
    particlePath T X V h ω i s = phase (X (s : ℝ).toNNReal ω i) (V (s : ℝ).toNNReal ω i) := rfl

-- Non-vacuity of the launch premise (every N, on Ω : Type)
#check TerminalFieldCoulomb.Existence.exists_standardLaunch
