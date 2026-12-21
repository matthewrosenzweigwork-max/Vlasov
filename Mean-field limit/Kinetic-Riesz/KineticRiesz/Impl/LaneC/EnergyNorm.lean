module

public import KineticRiesz.Impl.LaneC.IndependentPairs

/-! Energy normalization for unordered pair sums. All constants uniform in N. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneC.Elimination
open MeasureTheory Set Filter

variable {X : Type*} {N : ℕ} {A L T : X → X → ℝ} {p : X → ℝ} {I : ℝ}

def center (A : X → X → ℝ) (p : X → ℝ) (I : ℝ) (x y : X) : ℝ :=
  A x y - p x - p y + I

theorem pairTest_center (h : pairTest A) (p : X → ℝ) (I : ℝ) :
    pairTest (center A p I) := by
  intro m z y
  have H := h z y
  unfold center
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  linarith

theorem pairs_center (h : ∀ x y, A x y = A y x) (p : X → ℝ) (I : ℝ) (z : Fin N → X) :
    pairs (center A p I) z = pairs A z -
      ((N : ℝ) - 1) * ∑ i, p (z i) + N * ((N : ℝ) - 1) * I / 2 := by
  have hs : ∀ x y, center A p I x y = center A p I y x := by
    intro x y
    unfold center
    rw [h x y]
    ring
  have H := split_pairs z hs
  simp only [center, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at H
  rw [split_pairs z h] at H
  linarith

theorem pairs_add (A L : X → X → ℝ) (z : Fin N → X) :
    pairs (fun x y => A x y + L x y) z = pairs A z + pairs L z := by
  unfold pairs
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i < j <;> simp [h]

theorem pairs_scale (b : ℝ) (A : X → X → ℝ) (z : Fin N → X) :
    pairs (fun x y => b * A x y) z = b * pairs A z := by
  unfold pairs
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i < j <;> simp [h]

def raw (A : X → X → ℝ) (p : X → ℝ) (I : ℝ) (z : Fin N → X) : ℝ :=
  (N : ℝ)⁻¹ * pairs A z - ∑ i, p (z i) + N * I / 2

def normD (L T : X → X → ℝ) (p : X → ℝ) (I : ℝ) (z : Fin N → X) : ℝ :=
  (N : ℝ)⁻¹ * ((pairs L z + pairs T z) - ∑ i, p (z i)) + I / 2

theorem raw_eq_normD (h : ∀ x y, A x y = A y x)
    (hc : ∀ x y, center A p I x y = L x y + T x y)
    (hN : 0 < N) (z : Fin N → X) : raw A p I z = normD L T p I z := by
  have he : center A p I = fun x y => L x y + T x y := funext fun x => funext (hc x)
  have H := pairs_center h p I z
  rw [he,pairs_add] at H
  unfold normD raw
  rw [H]
  have hn : 0 < (N : ℝ) := by positivity
  field_simp
  ring

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem normD_mean (hL : Centered μ L) (hT : Centered μ T)
    (hp : Integrable p μ) (hI : (∫ x, p x ∂μ) = I) (hN : 0 < N) :
    Integrable (fun z : Fin N → X => normD L T p I z) (iid μ N) ∧
      (∫ z, normD L T p I z ∂iid μ N) = -I / 2 := by
  obtain ⟨hl,hl0⟩ := hL.sum_mean N
  obtain ⟨ht,ht0⟩ := hT.sum_mean N
  obtain ⟨hu,hu0⟩ := sample_mean hp N
  have hsum : Integrable (fun z => pairs L z + pairs T z) (iid μ N) := hl.add ht
  have hdiff : Integrable (fun z => pairs L z + pairs T z - ∑ i, p (z i)) (iid μ N) :=
    hsum.sub hu
  have hx := hdiff.const_mul ((N : ℝ)⁻¹)
  refine ⟨hx.add (integrable_const _), ?_⟩
  unfold normD
  rw [integral_add hx (integrable_const _), integral_const_mul, integral_sub hsum hu,
    integral_add hl ht, hl0, ht0, hu0, hI, integral_const, probReal_univ, one_smul]
  have hn : (N : ℝ) ≠ 0 := by positivity
  rw [zero_add, zero_sub, mul_neg, ← mul_assoc, inv_mul_cancel₀ hn]
  ring

theorem normD_bound {D P K b B : ℝ} (hN : 0 < N)
    (hL : Centered μ L) (ht : pairTest L) (hd : ∀ x, L x x ≤ D)
    (hp : ∀ x, p x ≤ P) (hb : 0 ≤ b) (hB : b ≤ B)
    (hK : D + P - I / 2 ≤ K) (hk : 0 ≤ K) (z : Fin N → X) :
    -b * normD L T p I z ≤
      B * K + (N : ℝ)⁻¹ * pairs (fun x y => -b * T x y) z := by
  have h1 := hL.pairs_lower ht hd z
  have h2 : (∑ i, p (z i)) ≤ (N : ℝ) * P := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hp (z i)
  have h3 : (N : ℝ)⁻¹ * pairs T z - normD L T p I z ≤ K := by
    unfold normD
    refine le_trans ?_ hK
    have hn : 0 < (N : ℝ) := by positivity
    field_simp
    linarith
  rw [pairs_scale]
  linarith [mul_le_mul_of_nonneg_left h3 hb, mul_le_mul_of_nonneg_right hB hk]

end KineticRiesz.Impl.LaneC.Elimination
