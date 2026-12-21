module
public import KineticRiesz.Pro.ClassProjectIdentity
public import KineticRiesz.Pro.ClassDistinct
/-! Averaging the pair contractions in both label orders. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class.Triple
open KineticRiesz.Impl.LaneB.LemStats
variable {E : Type*} [MeasurableSpace E] {d n : ℕ}
variable {μ ν ρ : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

lemma twice_bound {A : ℝ≥0∞} (ha : A ≠ ⊤) {b : ℝ} (hb : 0 ≤ b) :
    A * ENNReal.ofReal b + A * ENNReal.ofReal b ≤ ENNReal.ofReal (2 * A.toReal * b) := by
  rw [mul_assoc, two_mul, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha]

structure GradBounds (μ ρ : Measure E) (L : E → E → Pos d →L[ℝ] ℝ) (B C M : ℝ) : Prop where
  meas : Measurable (Function.uncurry L)
  cent : ∀ᵐ x ∂μ, Integrable (L x) ρ ∧ ∫ z, L x z ∂ρ = 0
  joint : eLpNorm (Function.uncurry L) 2 (μ.prod ρ) ≤ ENNReal.ofReal B
  row : ∀ᵐ x ∂μ, eLpNorm (L x) 2 ρ ≤ ENNReal.ofReal C
  col : ∀ᵐ y ∂ρ, eLpNorm (fun x => L x y) 2 μ ≤ ENNReal.ofReal C
  sup : ∀ᵐ p ∂μ.prod ρ, ‖L p.1 p.2‖ₑ ≤ ENNReal.ofReal M

structure ForceBounds (μ ν : Measure E) (K : E → E → Pos d) (A F : ℝ≥0∞) : Prop where
  meas : Measurable (Function.uncurry K)
  cent : ∀ᵐ x ∂μ, Integrable (K x) ν ∧ ∫ y, K x y ∂ν = 0
  pow : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ^ ((8:ℝ)/5) ∂ν ≤ F
  row : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ A
  col : ∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ A

theorem one_dyad (m : Fin n → Measure E) [∀ i, IsProbabilityMeasure (m i)]
    (K : Fin n → E → E → Pos d) (L : Fin n → Fin n → E → E → Pos d →L[ℝ] ℝ)
    {A F : ℝ≥0∞} (hA : A ≠ ⊤) (hF : F ≠ ⊤) {B C M : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C) (hu : 0 ≤ M)
    (hm : ∀ j, Measurable (Function.uncurry (K j)))
    (hK : ∀ i j, i ≠ j → ForceBounds (m i) (m j) (K j) A F)
    (hL : ∀ i k, i ≠ k → GradBounds (m i) (m k) (L i k) B C M) :
    let W := symAverage (contracted m K L)
    PairData m W (2*A.toReal*B) (2*A.toReal*C) (2*A.toReal*M) ∧
    Measurable (scalarTriple K L) ∧
    eLpNorm (fun x => scalarTriple K L x - pairStat W x) 1 (Measure.pi m) ≤
      ENNReal.ofReal (432 * (F ^ ((5:ℝ)/8)).toReal * B * (n:ℝ)^((-1:ℝ)/8)) := by
  have hl := fun i k h => (hL i k h).meas
  obtain ⟨hc',ht⟩ := distinct_rate m K L hF ENNReal.ofReal_ne_top hm hl
    (fun i j h => (hK i j h).cent) (fun i k h => (hL i k h).cent)
    (fun i j h => (hK i j h).pow) (fun i k h => (hL i k h).joint)
  refine ⟨symAverage_data m _ (fun i j k hij hik hjk => project_bounds
    (hm j) (hl i k hik) (hc' i j k hij hik hjk) (hK i j hij).row (hK i j hij).col
    (hL i k hik).joint (hL i k hik).row (hL i k hik).col (hL i k hik).sup)
    (twice_bound hA hb) (twice_bound hA hc) (twice_bound hA hu) (by positivity),
    scalar_meas K L hm hl,?_⟩
  rw [scalar_split]
  refine (eLpNorm_le_eLpNorm_of_exponent_le
    (show (1:ℝ≥0∞) ≤ ENNReal.ofReal (8/5) by norm_num)).trans (ht.trans ?_)
  have hF' := ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0:ℝ) ≤ 5/8) hF
  rw [show 432 * (F ^ ((5:ℝ)/8)).toReal * B * (n:ℝ)^((-1:ℝ)/8) =
      216 * (n:ℝ)^((-1:ℝ)/8) * (2 * ((F ^ ((5:ℝ)/8)).toReal * B)) by ring,
    ENNReal.ofReal_mul (show 0 ≤ 216 * (n:ℝ)^((-1:ℝ)/8) from mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)), ENNReal.ofReal_mul (show (0:ℝ) ≤ 2 by norm_num),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hF',ENNReal.ofReal_ofNat]

#print axioms one_dyad
end KineticRiesz.Pro.Class.Triple
