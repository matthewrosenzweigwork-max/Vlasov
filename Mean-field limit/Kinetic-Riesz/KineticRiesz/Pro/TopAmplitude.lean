module

public import KineticRiesz.Pro.TopTensor

/-! # The scalar amplitudes in the formula (packetavg)
Factor the positive time difference r out of the propagator before
estimating the twice differentiable coefficients. Phase has the product norm.
The map U is the terminal map ξ ↦ (ξ,W(ξ,y)). -/

set_option autoImplicit false

@[expose] public section
namespace KineticRiesz.Pro.Top

open MeasureTheory Set Metric Filter Topology MvPolynomial
open KineticRiesz.Impl.LaneN.Packet KineticRiesz.Impl.LaneO.Packet
open KineticRiesz.Impl.LaneH.Packet.TopCarrier KineticRiesz.Impl.LaneSF.Packet.TopOrder
open KineticRiesz.Impl.LaneSF.Packet.CoeffC2
open KineticRiesz.Impl.LaneM.Packet.TopEvalBound KineticRiesz.Impl.LaneM.Packet.TopAffine
open scoped ContDiff Nat

variable {d m : ℕ} {K : ℝ} {Y W : Phase d → Pos d} {G : Phase d → ℝ}

variable {j : ℕ}

/-- C² composition estimate. The state itself need not be bounded. -/
theorem ck_pullback {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {U : X → E} {B R : ℝ} (hg : CkBOn 2 B g) (hU : ContDiff ℝ 2 U) (hR : 1 ≤ R)
    (hUR : ∀ r : ℕ, 1 ≤ r → r ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ r U x‖ ≤ R) :
    CkBOn 2 (2 * B * R ^ 2) (g ∘ U) := by
  refine ⟨hg.1.comp hU, fun n hn x => ?_⟩
  have key := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (N := (2 : WithTop ℕ∞)) hg.1 hU (n := n)
    (by exact_mod_cast hn) x (C := B) (D := R) (fun i hi => hg.2 i (hi.trans hn) _)
    (fun i hi1 hi2 => (hUR i hi1 (hi2.trans hn) x).trans (le_self_pow₀ hR (by omega)))
  have hB : 0 ≤ B := (norm_nonneg _).trans (hg.2 0 (by omega) (U 0))
  have hf : (n ! : ℝ) ≤ 2 := by interval_cases n <;> norm_num
  have hp : R ^ n ≤ R ^ 2 := pow_le_pow_right₀ hR hn
  refine key.trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right hf hB) hp (by positivity) (by positivity)

/-- Normalization of Γ by r. -/
theorem ck_normalize {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {B r : ℝ}
    (hg : CkBOn 2 (B*r) g) (hr : 0 < r) :
    CkBOn 2 B (fun x => r⁻¹ • g x) := by
  refine ⟨hg.1.const_smul _, fun i hi x => ?_⟩
  rw [iteratedFDeriv_const_smul_apply' ((hg.1.of_le (by exact_mod_cast hi)).contDiffAt),
    norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr]
  exact (inv_mul_le_iff₀ hr).2 ((hg.2 i hi x).trans (le_of_eq (mul_comm _ _)))

/-- Scalar amplitudes have a common bound, before r, b, Γ, A, U and E are chosen.
The domain V later becomes TopPair d m. -/
theorem amplitudes (d j : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (R A B L : ℝ) (hR : 1 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℝ, 0 < r →
      ∀ (b : Pos d → V →L[ℝ] ℝ) (Γ : Phase d → V →L[ℝ] V)
        (a : Phase d → FTen d j →L[ℝ] V) (U : Pos d → Phase d),
      CkBOn 2 L b → CkBOn 2 (B * r) Γ → CkBOn 2 A a → ContDiff ℝ 2 U →
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ k U x‖ ≤ R) →
      ∃ f : Index d j → Pos d → ℝ, (∀ i, CkBOn 2 D (f i)) ∧
        (∀ i ξ, b ξ = 0 → f i ξ = 0) ∧
        ∀ ξ (M : FTen d j), b ξ (Γ (U ξ) (a (U ξ) M)) =
          r * ∑ i, f i ξ * entry i M := by
  obtain ⟨T,N,hN,hT,he⟩ := reconstruct d j
  refine ⟨4 * (L * (4 * (2 * B * R ^ 2 * (N * (2 * A * R ^ 2))))), by positivity, ?_⟩
  intro r hr b Γ a U hb hΓ ha hU hUb
  let f := fun i ξ => b ξ ((r⁻¹ • Γ (U ξ)) (a (U ξ) (T i)))
  have hγ := ck_pullback (ck_normalize hΓ hr) hU hR hUb
  have ha' := ck_pullback ha hU hR hUb
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i
    have h1 := ck_apply_const ha' (hT i)
    have h2 := ck_apply hγ h1
    exact ck_apply hb h2
  · intro i ξ hξ
    simp [f, hξ]
  · intro ξ M
    conv_lhs => rw [he M]
    rw [map_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f, smul_apply, map_smul, smul_eq_mul]
    field_simp

/-- Integrated form of the scalar expansion. The component hypotheses are
supplied by the near and far estimates in the application. -/
theorem scalar_average {F : Pos d → ℝ} {M : Pos d → FTen d j}
    {r B : ℝ} (hr : 0 < r) {f : Index d j → Pos d → ℝ}
    (he : ∀ ξ, F ξ = r * ∑ i, f i ξ * entry i (M ξ))
    (hb : ∀ i, Integrable (fun ξ => f i ξ * entry i (M ξ)) ∧
      |∫ ξ, f i ξ * entry i (M ξ)| ≤ B) :
    Integrable F ∧ |∫ ξ, F ξ| ≤ r * (Fintype.card (Index d j) * B) := by
  rw [funext he]
  refine ⟨(integrable_finsetSum _ (fun i _ => (hb i).1)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hb i).1), abs_mul, abs_of_pos hr]
  apply mul_le_mul_of_nonneg_left _ hr.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hb i).2)

#print axioms amplitudes
#print axioms scalar_average
end KineticRiesz.Pro.Top
end
