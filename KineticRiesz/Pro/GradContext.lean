module
public import KineticRiesz.Pro.GradMeanMaps
public import KineticRiesz.Pro.GradPairEndpoint
public import KineticRiesz.Impl.LaneC.PropGradientInterQEnd2
public import KineticRiesz.Impl.LaneC.PropGradientFineDefect

/-! Internal types used twice, with the score on either endpoint.
The outer estimate is uniform in all labels, times, score and shift choices. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.GradPair
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.ShiftsAux
open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Impl.LaneB.Vacuum
open KineticRiesz.Impl.LaneM.Grad.QAsmSliceCov
open scoped ENNReal NNReal InnerProductSpace
variable {d : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ}
  {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}


open KineticRiesz.Pro.GradMean

variable {E₁ E₂ : Type}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

def ShiftInputs (K : Pos d → Pos d) (χ : Pos d → ℝ) (f : ℝ → Phase d → ℝ)
    (w : Phase d → ℝ) (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (e r₀ δ R Cw : ℝ) (Cim : ℝ≥0∞) : Prop :=
    ∀ ε : ℝ≥0, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ κ K₀ H M : ℝ, 0 < κ →
    ShiftRegime d e κ K₀ r₀ δ N H M → ∀ t ∈ Icc (0 : ℝ) T,
    ∀ keep src : Finset (Fin N), src ⊆ keep → ∀ Z, GoodEvent 1 e r₀ δ H M Zf t keep Z →
    ∀ i j : Fin N, ∀ ζ ∈ Icc (0 : ℝ) 1,
      let V := vShift K χ r₀ M δ H (alpha d e) f Zf src Z i j ζ t
      let U := fun z : Phase d => Ushift K χ r₀ M δ H (alpha d e) f Zf src (Function.update Z i z) i j t
      Continuous (Function.uncurry V) ∧ (∀ x, LipschitzWith ε (V x)) ∧ (∀ x v, ‖V x v‖ ≤ R) ∧
      (∀ z, shearWeight w t (slicePhi V z) ≤ Cw * shearWeight w t z) ∧
      (∀ u ∈ Icc (0 : ℝ) T, ∀ g : Pos d → ℝ≥0∞, Measurable g →
        ∫⁻ z, ENNReal.ofReal (shearWeight w t z) * g ((flowAt Zf u t (slicePhi V z)).1) ≤
          Cim * ∫⁻ y, g y) ∧
      (∫⁻ z : Phase d, ‖V z.1 z.2‖ₑ ^ 2 * ENNReal.ofReal (shearWeight w t z)) ≤
        (∫⁻ z, ‖U z‖ₑ ^ 2 * ENNReal.ofReal (shearWeight w t z)) ∧
      (∫⁻ z : Phase d, ‖fderiv ℝ (V z.1) z.2‖ₑ ^ 2 * ENNReal.ofReal (shearWeight w t z)) ≤
        (∫⁻ z : Phase d, ‖fderiv ℝ (fun v => U (z.1,v)) z.2‖ₑ ^ 2 * ENNReal.ofReal (shearWeight w t z))

def PairInputs (Θ : Mat d →L[ℝ] E₂ →L[ℝ] E₁ →L[ℝ] ℝ)
    (Cim : ℝ≥0∞) (Ca Cp Cw Cx Ck C : ℝ) : Prop :=
    ∃ (ε₀ : ℝ≥0) (D : ℝ), 0 < ε₀ ∧ 0 ≤ D ∧ ∀ (ω : Phase d → ℝ), Measurable ω →
      Integrable ω → (∀ z, 0 < ω z) →
      ∀ (X : Phase d → Pos d), Continuous X → (∀ z z', ‖X z - X z'‖ ≤ Cx * ‖z-z'‖) →
      ∀ (r ρ R : ℝ), 0 < r → ∀ k : Pos d → Mat d, Continuous k → (∃ M : ℝ, ∀ y, ‖k y‖ ≤ M) →
      (∫⁻ y, ‖k y‖ₑ) ≤ ENNReal.ofReal (Ck * r ^ (ρ-1)) →
      ∀ (B : Phase d → Pos d →L[ℝ] E₁), StronglyMeasurable B → (∀ z, ‖B z‖ ≤ Ca * ω z) →
      ∀ (β : Phase d → E₂), Continuous β → Integrable β →
      (∀ z, ‖β z‖ ≤ Cp * ω z) →
      (∀ z z', ‖z-z'‖ ≤ R → ‖β z - β z'‖ ≤ Cp * ω z * ‖z-z'‖) →
      Bounds C r ρ (fun y => ∫ z, Θ (k (y-X z)) (β z)) →
      ∃ a : Phase d → Pos d, Measurable a ∧ (∀ z, ‖a z‖ ≤ D * r ^ ρ * ω z) ∧
      ∀ (A : Phase d → Pos d), Continuous A → (∃ M : ℝ, ∀ z, ‖A z‖ ≤ M) →
      ∀ (e l : Pos d → Pos d → Pos d), Continuous (Function.uncurry e) → Continuous (Function.uncurry l) →
      (∀ x, LipschitzWith ε₀ (l x)) → (∀ x v, ‖l x v‖ ≤ R) →
      (∀ z, ω (slicePhi l z) ≤ Cw * ω z) →
      (∀ g : Pos d → ℝ≥0∞, Measurable g →
        ∫⁻ z, ENNReal.ofReal (ω z) * g (X (slicePhi e z)) ≤ Cim * ∫⁻ y, g y) →
      (∀ g : Pos d → ℝ≥0∞, Measurable g →
        ∫⁻ z, ENNReal.ofReal (ω z) * g (X (slicePhi l z)) ≤ Cim * ∫⁻ y, g y) →
      ‖∫ z, ∫ c, Θ (k (X (slicePhi e z) - X (slicePhi l c))) (β c) (B z (A z))‖ₑ ^ 2 ≤
        ENNReal.ofReal ((D * r ^ (ρ-1)) ^ 2) *
          (∫⁻ z, ‖A z‖ₑ ^ 2 * ENNReal.ofReal (ω z)) *
          ((∫⁻ z : Phase d, ‖e z.1 z.2‖ₑ ^ 2 * ENNReal.ofReal (ω z)) +
            ((∫⁻ z : Phase d, ‖l z.1 z.2‖ₑ ^ 2 * ENNReal.ofReal (ω z)) +
             (∫⁻ z : Phase d, ‖fderiv ℝ (l z.1) z.2‖ₑ ^ 2 * ENNReal.ofReal (ω z)))) +
        ENNReal.ofReal (D^2) * ‖∫ z, inner ℝ (a z) (A z)‖ₑ ^ 2

def Applied (Θ : Mat d →L[ℝ] E₂ →L[ℝ] E₁ →L[ℝ] ℝ)
    (K : Pos d → Pos d) (χ : Pos d → ℝ) (f : ℝ → Phase d → ℝ) (w : Phase d → ℝ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (e r₀ δ R C : ℝ) : Prop :=
    ∃ D₀ : ℝ, 0 ≤ D₀ ∧ ∃ N₀ : ℕ, ∀ D ≥ D₀, ∀ N ≥ N₀, ∀ κ K₀ H M : ℝ, 0 < κ →
    ShiftRegime d e κ K₀ r₀ δ N H M → ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T,
    ∀ keep src I₂ : Finset (Fin N), src ⊆ keep → ∀ i j : Fin N, ∀ ζ ∈ Icc (0 : ℝ) 1,
    ∀ r ∈ Ioc (0 : ℝ) (1/2), ∀ orient Achoice : Bool,
    ∀ (B : Phase d → Pos d →L[ℝ] E₁) (β : Phase d → E₂),
      TestData (shearWeight w t) (fun z => (flowAt Zf u t z).1) (oriented K χ r orient)
        Θ B β R C r (rho d e) →
      let A := fun (z : Phase d) (Z : Config d N) =>
        Afield K χ r₀ M δ H (alpha d e) f Zf I₂ (Function.update Z i z) i j t Achoice
      let U := fun (i j : Fin N) (z : Phase d) (Z : Config d N) =>
        Ushift K χ r₀ M δ H (alpha d e) f Zf src (Function.update Z i z) i j t
      ∃ a : Phase d → Pos d, Measurable a ∧
        (∀ z, ‖a z‖ ≤ D * r^(rho d e) * shearWeight w t z) ∧
        ∀ Z, GoodEvent 1 e r₀ δ H M Zf t keep Z →
        ‖∫ a, ∫ c, Θ (oriented K χ r orient
            (shiftedX K χ r₀ M δ H (alpha d e) f Zf src Z i j ζ t u a -
             shiftedX K χ r₀ M δ H (alpha d e) f Zf src Z j i ζ t u c)) (β c) (B a (A a Z))‖ₑ ^ 2 ≤
        ENNReal.ofReal ((D * r^(rho d e - 1)) ^ 2) *
          (∫⁻ z, ‖A z Z‖ₑ ^ 2 * ENNReal.ofReal (shearWeight w t z)) *
          ((∫⁻ z, ‖U i j z Z‖ₑ ^ 2 * ENNReal.ofReal (shearWeight w t z)) +
            ((∫⁻ z, ‖U j i z Z‖ₑ ^ 2 * ENNReal.ofReal (shearWeight w t z)) +
             (∫⁻ z, ‖fderiv ℝ (fun v => U j i (z.1,v) Z) z.2‖ₑ ^ 2 *
               ENNReal.ofReal (shearWeight w t z)))) +
        ENNReal.ofReal (D^2) * ‖∫ z, inner ℝ (a z) (A z Z)‖ₑ ^ 2

end KineticRiesz.Pro.GradPair
