module
public import KineticRiesz.Pro.ClassTrimRates
public import KineticRiesz.Impl.LaneA.ThClassGridChar
public import KineticRiesz.Impl.LaneF.DyadicMeans

/-! A repeated label group costs at most a constant times k²/n. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric InformationTheory
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneG.Failure
open KineticRiesz.Impl.LaneA.ThClassFbAsym KineticRiesz.Impl.LaneA.ThClassFbGrowth
attribute [local instance] phaseHaar configHaar
variable {d q n N k : ℕ} {hq : 2*q ≤ d} {μ h : Phase d → ℝ} {c θ β η lam : ℝ}
variable {nG m : ℕ → ℕ} {side : (N : ℕ) → Fin (nG N) → Fin q → ℕ}


open KineticRiesz.Impl.LaneA.ThClassAliasOp
variable {sd : Fin n → Fin q → ℕ} {W : ℝ} {M : ℕ}

theorem vertex_size (hs : ∀ i l, 0 < sd i l) (hN : (∑ i, ∏ l, sd i l) = N) :
    Nonempty (Fin N ≃ Vertex sd) ∧ ∀ i l, sd i l ≤ N := by
  refine ⟨⟨Fintype.equivOfCardEq ?_⟩,?_⟩
  · simp only [Vertex,Fintype.card_fin,Fintype.card_sigma,card_gridIdx,hN]
  · intro i l
    rw [← hN]
    have : 0 < ∏ j, sd i j := Finset.prod_pos (fun j _ => hs i j)
    refine (Nat.le_of_dvd this (Finset.dvd_prod_of_mem (sd i) (Finset.mem_univ l))).trans ?_
    exact Finset.single_le_sum (f := fun i => ∏ j, sd i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

def repeatCost (k : ℕ) (W : ℝ) := (k:ℝ≥0∞)*k*(2*ENNReal.ofReal W)

lemma repeatCost_fin (k : ℕ) (W : ℝ) : repeatCost k W ≠ ⊤ := by
  unfold repeatCost; finiteness

lemma overlap_rate (hN : 2 ≤ N) (hM : (n:ℝ) * (M/(N:ℝ)) ≤ W)
    {p : ℝ≥0∞} (hp : p * ↑(N - 1) ≤ (k:ℝ≥0∞) * k * M) : p * n ≤ repeatCost k W := by
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hW : 0 ≤ W := le_trans (by positivity) hM
  rw [← mul_div_assoc,div_le_iff₀ hN0] at hM
  have hM' := ENNReal.ofReal_le_ofReal hM
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hW,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast] at hM'
  have hN' : (N:ℝ≥0∞) ≤ 2*(↑(N - 1):ℝ≥0∞) := by exact_mod_cast (show N ≤ 2*(N-1) by omega)
  have hNne : (N:ℝ≥0∞) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  apply (ENNReal.mul_le_mul_iff_left hNne (ENNReal.natCast_ne_top N)).mp
  calc
    _ ≤ p * n * (2 * ↑(N - 1)) := mul_le_mul_right hN' _
    _ = p * ↑(N - 1) * (2 * n) := by ring
    _ ≤ (k:ℝ≥0∞) * k * M * (2 * n) := mul_le_mul_left hp _
    _ = (k:ℝ≥0∞) * k * 2 * (n * (M:ℝ≥0∞)) := by ring
    _ ≤ (k:ℝ≥0∞) * k * 2 * (ENNReal.ofReal W * N) := mul_le_mul_right hM' _
    _ = _ := by unfold repeatCost; ring

lemma overlap_limit (hn : Tendsto (fun N => (nG N:ℝ)) atTop atTop)
    (hθ : θ < 1) (D W : ℝ) (k : ℕ) :
    Tendsto (fun N => repeatCost k W * ENNReal.ofReal (D * (nG N:ℝ)^(θ-1))) atTop (𝓝 0) := by
  have ht : Tendsto (fun N => D * (nG N:ℝ)^(θ-1)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hθ)).comp hn
    rw [neg_sub] at h
    simpa only [Function.comp_def,mul_zero] using h.const_mul D
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  rw [ENNReal.ofReal_zero] at h
  simpa only [Function.comp_def,mul_zero] using ENNReal.Tendsto.const_mul (a := repeatCost k W) h
    (Or.inr (repeatCost_fin k W))

lemma overlap_apply {p : ℝ≥0∞} {D : ℝ} (hn : 0 < (n:ℝ))
    (hp : p * n ≤ repeatCost k W) :
    p * ENNReal.ofReal (D * (n:ℝ)^θ) ≤ repeatCost k W * ENNReal.ofReal (D * (n:ℝ)^(θ-1)) := by
  refine le_trans ?_ (mul_le_mul_left hp _)
  rw [mul_assoc, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul hn.le,
    mul_left_comm (n:ℝ) D, mul_comm (n:ℝ) (_ ^ _), ← Real.rpow_add_one hn.ne']
  simp

end KineticRiesz.Pro.Class
