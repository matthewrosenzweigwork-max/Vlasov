module
public import KineticRiesz.Pro.ClassBiasEv
public import KineticRiesz.Pro.ClassSurvivalClose
/-! Add the far and projected pairs without discarding the exponent margin. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.Impl.LaneB.LemStats
open Triple
variable {d n : ℕ} {E : Type*} [MeasurableSpace E]

theorem pair_data_add {μ : Fin n → Measure E} [∀ i, IsProbabilityMeasure (μ i)]
    {U V : Fin n → Fin n → E → E → ℝ} {A B C A' B' C' : ℝ}
    (hU : PairData μ U A B C) (hV : PairData μ V A' B' C')
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hA' : 0 ≤ A') (hB' : 0 ≤ B') (hC' : 0 ≤ C') :
    PairData μ (fun i j z y => U i j z y + V i j z y) (A+A') (B+B') (C+C') := by
  have h := PairData.sum (μ := μ) {0,1} (fun k => if k = 0 then U else V)
    (C := fun k => if k = 0 then A else A') (L := fun k => if k = 0 then B else B')
    (M := fun k => if k = 0 then C else C')
    (fun k _ => by split_ifs <;> exact ⟨by assumption, by assumption, by assumption⟩)
    (fun k _ => by split_ifs <;> assumption)
  simpa using h

theorem pair_budget {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^((1:ℝ)/2) + (n:ℝ)^(1-ε) ≤
      (n:ℝ)^(1-min (1/2) ε / 2) := by
  let δ := min (1/2) ε / 2
  have hδ : 0 < δ := by unfold δ; positivity
  have ht := (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 2),eventually_ge_atTop 1] with n hn hn'
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hn0 : 0 < (n:ℝ) := zero_lt_one.trans_le hn1
  change 2 ≤ (n:ℝ)^δ at hn
  calc
    _ ≤ (n:ℝ)^(1-2*δ) + (n:ℝ)^(1-2*δ) := by
      refine add_le_add (Real.rpow_le_rpow_of_exponent_le hn1 ?_)
        (Real.rpow_le_rpow_of_exponent_le hn1 ?_)
      · unfold δ; linarith [min_le_left ((1:ℝ)/2) ε]
      · unfold δ; linarith [min_le_right ((1:ℝ)/2) ε]
    _ ≤ (n:ℝ)^δ * (n:ℝ)^(1-2*δ) := by rw [←two_mul]; gcongr
    _ = _ := by rw [←Real.rpow_add hn0]; unfold δ; congr 1; ring
theorem joint_pair {μ : Fin n → Measure E} [∀ i, IsProbabilityMeasure (μ i)]
    {U V : Fin n → Fin n → E → E → ℝ} {D D' L L' ε B : ℝ}
    (hU : PairData μ U D (L * (1+Real.log n)^L) ((n:ℝ)^((1:ℝ)/2)))
    (hV : PairData μ V D' (L' * (1+Real.log n)^L') ((n:ℝ)^(1-ε)))
    (hD : 0 < D) (hD' : 0 < D') (hL : 0 < L) (hL' : 0 < L')
    (hB : D+D' ≤ B)
    (hn : (n:ℝ)^((1:ℝ)/2) + (n:ℝ)^(1-ε) ≤ (n:ℝ)^(1-min (1/2) ε / 2)) :
    PairData μ (fun i j z y => U i j z y + V i j z y) B
      ((L+L') * (1+Real.log n)^(L+L')) ((n:ℝ)^(1-min (1/2) ε / 2)) := by
  have hx := Real.log_natCast_nonneg n
  refine (pair_data_add hU hV hD.le (by positivity) (by positivity) hD'.le (by positivity)
    (by positivity)).mono hB ?_ hn
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by linarith) (by linarith)) hL.le)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by linarith) (by linarith)) hL'.le)

theorem small_join {μ : Measure E} {f g : E → ℝ}
    {C D ξ : ℝ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf1 : (∫⁻ z, ENNReal.ofReal (f z) ∂μ) ≤ ENNReal.ofReal (C * (n:ℝ)^(-ξ)))
    (hg1 : (∫⁻ z, ENNReal.ofReal (g z) ∂μ) ≤ ENNReal.ofReal (D * (n:ℝ)^(-ξ))) :
    (∫⁻ z, ENNReal.ofReal (f z + g z) ∂μ) ≤ ENNReal.ofReal ((C+D) * (n:ℝ)^(-ξ)) := by
  simp_rw [ENNReal.ofReal_add (hf0 _) (hg0 _)]
  rw [lintegral_add_left hf.ennreal_ofReal,add_mul,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add hf1 hg1

theorem small_relax {μ : Measure E} {f : E → ℝ} {C ξ ξ' : ℝ}
    (hn : 1 ≤ (n:ℝ)) (hC : 0 ≤ C) (hξ : ξ' ≤ ξ)
    (hf : (∫⁻ z, ENNReal.ofReal (f z) ∂μ) ≤ ENNReal.ofReal (C * (n:ℝ)^(-ξ))) :
    (∫⁻ z, ENNReal.ofReal (f z) ∂μ) ≤ ENNReal.ofReal (C * (n:ℝ)^(-ξ')) :=
  hf.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg hξ)) hC))

#print axioms joint_pair
