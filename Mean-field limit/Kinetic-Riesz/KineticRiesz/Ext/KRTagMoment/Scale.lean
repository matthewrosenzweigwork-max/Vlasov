module
public import KineticRiesz.Ext.KRTagMoment.Powers
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
variable {d N : ℕ} {s α β ε p γ r : ℝ}

theorem endpoint_rate {n A B u : ℝ} (hn : 1 ≤ n) (hu : 0 ≤ u)
    (hr0 : n^(-u) ≤ r) (hr1 : r ≤ 1)
    (h : ∀ c ∈ Icc (0:ℝ) u, A - c*B ≤ -γ) :
    n^A * r^B ≤ n^(-γ) := by
  have hp : 0 < n := by linarith
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hr0
  rcases le_total 0 B with hB|hB
  · have he := h 0 (left_mem_Icc.mpr hu)
    refine le_trans (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one hr.le hr1 hB)) ?_
    exact Real.rpow_le_rpow_of_exponent_le hn (by simpa using he)
  · refine le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (by positivity) hr0 hB) (by positivity)) ?_
    rw [← Real.rpow_mul hp.le, ← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hn
    linarith [h u (right_mem_Icc.mpr hu)]

theorem TaggedPowers.positive (h : TaggedPowers d s α β ε p γ) (hd : 2 ≤ d) :
    0 < (d:ℝ)-α ∧ 0 < (1+ε)/(2*(d-α)) ∧
    1/2 < (1+ε)/(2*(d-α)) * (d-α) ∧ 0 < ((d:ℝ)+1)/2 - α - β/2 := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hρ : 0 < (d:ℝ)-α := by linarith [h.hα]
  have he := h.hε
  refine ⟨hρ,by positivity,?_,by linarith [h.hβ']⟩
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
  nlinarith

theorem TaggedPowers.rates (h : TaggedPowers d s α β ε p γ) (hd : 2 ≤ d)
    (hN : 2 ≤ N) (hr0 : (N:ℝ)^(-((1+ε)/(2*(d-α)))) ≤ r) (hr1 : r ≤ 1) :
    let m := r^(((d:ℝ)+1)/2-α) * Real.sqrt (r^β)
    let a := ((d:ℝ)+1)/2-α-β/2
    (N:ℝ)^(-(1:ℝ)/2) * r^((d:ℝ)-2*α-1/100) ≤ (N:ℝ)^(-γ) ∧
    (N:ℝ)^(2/p-3/2) * (r^(((d:ℝ)-1)/p-α) * (r^β)^(1+1/p)) ≤ (N:ℝ)^(-γ) ∧
    m ≤ r^a ∧ m = r^β * r^a := by
  intro m a
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn0 : (0:ℝ) < N := by linarith
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hr0
  have hu := (h.positive hd).2.1
  have he : m = r^β * r^a := by
    unfold m a
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hr.le,← Real.rpow_add hr,← Real.rpow_add hr]
    congr 1
    ring
  refine ⟨endpoint_rate hn hu.le hr0 hr1 (fun c hc => (h.hscale c hc).2.2.1),?_,?_,he⟩
  · rw [← Real.rpow_mul hr.le,← Real.rpow_add hr]
    exact endpoint_rate hn hu.le hr0 hr1 (fun c hc => (h.hscale c hc).2.2.2)
  · rw [he]
    exact mul_le_of_le_one_left (by positivity) (Real.rpow_le_one hr.le hr1 h.hβ.le)

#print axioms TaggedPowers.rates
end KineticRiesz.Pro.Tagged
