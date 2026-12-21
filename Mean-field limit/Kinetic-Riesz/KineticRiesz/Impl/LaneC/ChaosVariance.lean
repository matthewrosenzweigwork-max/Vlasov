module

public import KineticRiesz.Impl.LaneC.ChaosBlocks
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Variance under a chaotic symmetric sequence. Only 2k-marginal convergence
is used for a centered k-coordinate test. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneC.Chaos
open Set MeasureTheory Filter Topology
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.Contig
open scoped BoundedContinuousFunction ENNReal

variable {d k N : ℕ}
variable (u : Config d k →ᵇ ℝ)

theorem variance_bound {P : Measure (Config d N)} [IsProbabilityMeasure P]
    (hP : IsSymmetric P) (hk : k + k ≤ N) (hL : 0 < N / k) :
    (∫ z, avg u z ^ 2 ∂P) ≤
      ((N / k : ℕ) : ℝ)⁻¹ * ‖u‖ ^ 2 + |∫ z, cross u z ∂margLE (k+k) hk P| := by
  let L : ℝ := ((N / k : ℕ) : ℝ)
  let c := ∫ z, cross u z ∂margLE (k+k) hk P
  have hLp : 0 < L := by unfold L; exact_mod_cast hL
  have hi (i j : Fin (N / k)) : Integrable (fun z => block u i z * block u j z) P :=
    (block_int u j).bdd_mul (block_meas u i).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact block_le u i z)
  have step (i j : Fin (N / k)) : (∫ z, block u i z * block u j z ∂P) ≤
      (if i = j then ‖u‖ ^ 2 else 0) + |c| := by
    by_cases he : i = j
    · subst j
      rw [ite_eq_left rfl]
      refine le_add_of_le_of_nonneg ?_ (abs_nonneg _)
      calc
        _ ≤ ∫ _z, ‖u‖ ^ 2 ∂P := by
          refine integral_mono (hi i i) (integrable_const _) fun z => ?_
          rw [← pow_two, ← sq_abs (block u i z)]
          exact pow_le_pow_left₀ (abs_nonneg _) (block_le u i z) 2
        _ = _ := by simp
    · rw [ite_eq_right he, zero_add, cross_int u hP hk he]
      exact le_abs_self _
  have inner (i : Fin (N / k)) :
      (∫ z, ∑ j : Fin (N / k), block u i z * block u j z ∂P) ≤ ‖u‖ ^ 2 + L * |c| := by
    rw [integral_finsetSum _ fun j _ => hi i j]
    have H := Finset.sum_le_sum (s := Finset.univ) (fun j _ => step i j)
    simpa [Finset.sum_add_distrib, L] using H
  have hsq (z : Config d N) : avg u z ^ 2 =
      L⁻¹ ^ 2 * ∑ i : Fin (N / k), ∑ j : Fin (N / k), block u i z * block u j z := by
    unfold avg
    rw [mul_pow, pow_two (∑ i, block u i z), Finset.sum_mul_sum]
  simp_rw [hsq]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    hi i j]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => inner i)) (sq_nonneg _)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change L⁻¹ ^ 2 * (L * (‖u‖ ^ 2 + L * |c|)) ≤ L⁻¹ * ‖u‖ ^ 2 + |c|
  apply le_of_eq
  field_simp

variable {P : (N : ℕ) → Measure (Config d N)} {ν : Measure (Phase d)}

theorem variance_limit (hk : 1 ≤ k) [IsProbabilityMeasure ν]
    (hp : ∀ N, IsProbabilityMeasure (P N)) (hs : ∀ N, IsSymmetric (P N))
    (hc : IsChaoticM P ν) (hu : (∫ z, u z ∂Measure.pi (fun _ : Fin k => ν)) = 0) :
    Tendsto (fun N => ∫ z, avg u z ^ 2 ∂P N) atTop (𝓝 0) := by
  let : ∀ N, IsProbabilityMeasure (P N) := hp
  have ht : Tendsto (fun N : ℕ => ((N / k : ℕ) : ℝ)) atTop atTop :=
    tendsto_div_blocks (k := fun _ => k) (fun _ => hk)
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hcv := hc (k+k) (by omega) (cross u)
  rw [cross_prod u ν hu] at hcv
  have htail : Tendsto (fun n : ℕ =>
      ((((k+k+n) / k : ℕ) : ℝ)⁻¹ * ‖u‖ ^ 2) +
        |∫ z, cross u z ∂marg (k+k) n (P (k+k+n))|) atTop (𝓝 0) := by
    have ha : Tendsto (fun n : ℕ => k+k+n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_add_left n (k+k)) tendsto_id
    simpa [Function.comp_def] using (((ht.comp ha).inv_tendsto_atTop.mul_const (‖u‖ ^ 2)).add hcv.abs)
  rw [← tendsto_add_atTop_iff_nat (k+k)]
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg (fun z => sq_nonneg _))
    (Eventually.of_forall fun n => ?_) htail
  rw [Nat.add_comm n (k+k)]
  have hdiv : 0 < (k+k+n) / k := Nat.div_pos (by omega) hk
  exact variance_bound u (hs _) (Nat.le_add_right _ _) hdiv

theorem small_event (hp : ∀ N, IsProbabilityMeasure (P N))
    (hv : Tendsto (fun N => ∫ z, avg u z ^ 2 ∂P N) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun N => P N {z | ε ^ 2 ≤ avg u z ^ 2}) atTop (𝓝 0) := by
  let : ∀ N, IsProbabilityMeasure (P N) := hp
  refine (ENNReal.tendsto_toReal_zero_iff (fun N => measure_ne_top (P N) _)).mp ?_
  have hlim : Tendsto (fun N => (∫ z, avg u z ^ 2 ∂P N) / ε ^ 2) atTop (𝓝 0) := by
    simpa using hv.div_const (ε ^ 2)
  refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun N => ?_) hlim
  rw [le_div_iff₀' (by positivity : 0 < ε ^ 2)]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun z => sq_nonneg (avg u z))
    (avg_sq_int (P := P N) u) (ε ^ 2)

end KineticRiesz.Impl.LaneC.Chaos
