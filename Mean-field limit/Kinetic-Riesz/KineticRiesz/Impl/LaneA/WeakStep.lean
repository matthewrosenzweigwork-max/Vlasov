module

public import KineticRiesz.Impl.LaneA.WeakDerivative
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! The Euler estimate and its signed measure normalization. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace KineticRiesz.Impl.LaneA.WeakEnvelope

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]

def sumInt (μ ν : Measure X) (B : X → ℝ) := (∫ x, B x ∂μ) + ∫ x, B x ∂ν

theorem surrogate_update {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {φ : X → ℝ} (hφ : Test (lc a b) φ)
    {h : ℝ} (hh : 0 ≤ h) (U V : X → X) (hU : Continuous U)
    (B : X → ℝ) (hBμ : Integrable B μ) (hBν : Integrable B ν)
    (A : Set X) (hAμ : ∀ᵐ x ∂μ, x ∈ A) (hAν : ∀ᵐ x ∂ν, x ∈ A)
    (hpos : ∀ x ∈ A, 0 ≤ B x)
    (hpair : ∀ x ∈ A, ∀ y ∈ A, dist (V x) (V y) ≤ (B x + B y) * dist x y)
    (hi : Integrable (fun x => dist (U x) (V x)) μ)
    (hj : Integrable (fun x => dist (U x) (V x)) ν) :
    (∫ x, φ (x + h • U x) ∂μ) - (∫ x, φ (x + h • U x) ∂ν) ≤ D a b μ ν +
      h * (a * sumInt μ ν B + a * b * sumInt μ ν (fun x => dist (U x) (V x))) := by
  let G := fun x => dist (U x) (V x)
  let e := fun x => h * (a * B x + a * b * G x)
  have he (ρ : Measure X) (h1 : Integrable B ρ) (h2 : Integrable G ρ) :
      Integrable e ρ ∧ (∫ x, e x ∂ρ) = h * (a * (∫ x, B x ∂ρ) + a * b * (∫ x, G x ∂ρ)) := by
    refine ⟨((h1.const_mul a).add (h2.const_mul (a*b))).const_mul h,?_⟩
    unfold e
    rw [integral_const_mul,integral_add (h1.const_mul a) (h2.const_mul (a*b)),
      integral_const_mul,integral_const_mul]
  obtain ⟨h1,hi1⟩ := he μ hBμ hi
  obtain ⟨h2,hi2⟩ := he ν hBν hj
  have hp (x : X) (hx : x ∈ A) : 0 ≤ e x :=
    mul_nonneg hh (add_nonneg (mul_nonneg ha (hpos x hx))
      (mul_nonneg (mul_nonneg ha hb) dist_nonneg))
  refine (euler_bound ha hb hφ (fun x => x + h • U x)
      (continuous_id.add (continuous_const.smul hU)) e h1 h2 A hAμ hAν hp
      (fun x hx y hy => surrogate_pair ha hb hh U V B x y (hpos x hx) (hpos y hy)
        (hpair x hx y hy))).trans_eq ?_
  rw [hi1,hi2]
  unfold G sumInt
  ring

theorem approx_of_test_step {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (μ ν : ℝ → Measure X) [∀ t, IsProbabilityMeasure (μ t)] [∀ t, IsProbabilityMeasure (ν t)]
    (S P : ℝ → ℝ) (t L : ℝ)
    (V : X → X) (B : X → ℝ) (hBμ : Integrable B (μ t)) (hBν : Integrable B (ν t))
    (A : Set X) (hAμ : ∀ᵐ x ∂μ t, x ∈ A) (hAν : ∀ᵐ x ∂ν t, x ∈ A)
    (hpos : ∀ x ∈ A, 0 ≤ B x)
    (hpair : ∀ x ∈ A, ∀ y ∈ A, dist (V x) (V y) ≤ (B x + B y) * dist x y)
    (hL : sumInt (μ t) (ν t) B ≤ L)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ U : X → X, ∃ M : ℝ, ∃ E : ℝ → ℝ,
      Continuous U ∧ Integrable (fun x => dist (U x) (V x)) (μ t) ∧
      Integrable (fun x => dist (U x) (V x)) (ν t) ∧
      a*b * sumInt (μ t) (ν t) (fun x => dist (U x) (V x)) < ε ∧
      HasDerivAt E (a*b * sumInt (μ t) (ν t) (fun x => dist (U x) (V x))) t ∧
      ∀ᶠ h in 𝓝[>] 0, ∀ φ : X → ℝ, Test (lc a b) φ →
        diff μ ν φ (t+h) ≤ diff μ ν (fun x => φ (x + h • U x)) t +
          (S (t+h) - S t) + (E (t+h) - E t) + h * M * (P (t+h) - P t)) :
    Approx (fun u => D a b (μ u) (ν u)) S P t a L := by
  intro ε hε
  obtain ⟨U,M,E,hU,hi,hj,ht,he,hh⟩ := happrox ε hε
  refine ⟨_,M,E,ht,he,?_⟩
  filter_upwards [hh,self_mem_nhdsWithin] with h hf hp
  have h0 : 0 < h := hp
  refine D_le ha hb fun φ hφ => ?_
  have h1 := hf φ hφ
  have h2 := surrogate_update ha hb hφ h0.le U V hU B hBμ hBν A hAμ hAν hpos hpair hi hj
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL ha) h0.le
  unfold diff at h1
  linarith

end KineticRiesz.Impl.LaneA.WeakEnvelope
