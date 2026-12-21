module

public import KineticRiesz.Pro.ThMainTail
public import KineticRiesz.Impl.LaneF.EstBasic
public import KineticRiesz.Pro.ThMainCompare
public import KineticRiesz.Pro.ThMainTrack
public import KineticRiesz.LaneG.FailureInteractE5b
public import KineticRiesz.LaneG.FailureSmoothN
public import KineticRiesz.Frozen.Shared.ContiguousTo
public import KineticRiesz.Impl.LaneE.CriterionHellinger
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

variable {q : ℕ} {hq : 2*q ≤ d} {f : Phase d → ℝ}

open KineticRiesz.Impl.LaneG.Failure
variable {r L R ε : ℝ} {Φ : ℝ → Phase d → Phase d}

variable {P : (N : ℕ) → Measure (Config d N)} [∀ N, IsProbabilityMeasure (P N)]

open KineticRiesz.LaneG

theorem tail_mod (hs : 0 < s) (hN : 0 < N) (r : ℝ) (Z : Config d N) :
    tailCost s r Z ≤ 2 * ENNReal.ofReal (modEnergy s Z) := by
  let V := fun p : Fin N × Fin N => rieszPotential s ((Z p.1).1 - (Z p.2).1)
  have hV (p) : 0 ≤ V p := rieszPotential_nonneg_of_pos hs _
  have hs' (p) : V (Prod.swap p) = V p := by
    simp only [V, Prod.fst_swap, Prod.snd_swap, rieszPotential, norm_sub_rev (Z p.2).1 (Z p.1).1]
  have hsum := Impl.LaneB.LemStats.sum_ne_eq_sum_lt V
  simp only [hs',Finset.sum_add_distrib] at hsum
  have h0 : ∑ p, V p = ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter
      (fun p => p.1 ≠ p.2), V p := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun p _ => by
      by_cases h : p.1 = p.2
      · simp [V,h,rieszPotential,hs.ne',Real.zero_rpow (neg_ne_zero.mpr hs.ne')]
      · simp [h]
  have hmod : ((N:ℝ)^2)⁻¹ * ∑ p, V p ≤ 2 * modEnergy s Z := by
    rw [h0,hsum,mul_add,modEnergy,mul_add, two_mul (((N:ℝ)^2)⁻¹ * _)]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    apply add_le_add <;> exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun p _ => le_max_right _ _)) (by positivity)
  have hn : 0 < (N:ℝ) := by positivity
  have he := ENNReal.ofReal_le_ofReal hmod
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow hn.le, ENNReal.ofReal_natCast,
    ENNReal.inv_pow,sq,mul_assoc,ENNReal.ofReal_sum_of_nonneg (fun p _ => hV p),
    Fintype.sum_prod_type] at he
  norm_num only [ENNReal.ofReal_ofNat] at he
  refine le_trans ?_ he
  unfold tailCost
  exact mul_le_mul_right (mul_le_mul_right (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => by unfold tailK V; split <;> simp) _) _

theorem residual_tail (hd : 2 ≤ d) (hs0 : 0 < s) (hs : s < (d:ℝ) - 1)
    (hf : IsRotationAdmissible s q hq f) {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (ht : Tendsto b atTop (𝓝 0)) (w : ℕ → Measure (Phase d)) [∀ n, IsProbabilityMeasure (w n)]
    (hr : ∀ n, ENNReal.ofReal (b n) • w n ≤ densMeas f) (r : ℝ) :
    Tendsto (fun n => ENNReal.ofReal (b n) *
      ∫⁻ Z, tailCost s r Z ∂(Measure.pi fun _ : Fin n => w n)) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.const_mul (a:=2) (small_modEnergy hd hs0.le hs hf hb ht w hr)
    (Or.inr (by norm_num))
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [mul_left_comm 2, ← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤)]
  exact mul_le_mul_right (lintegral_mono (tail_mod hs0 hn r)) _

#print axioms residual_tail

