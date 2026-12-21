module
public import KineticRiesz.Ext.KRReview.Cost

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Pro.Round

open MeasureTheory Set Filter Topology ProbabilityTheory KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.Perturb Metric
open scoped ENNReal

variable {d n : ℕ}


@[expose] def nearMean {N : ℕ} (s r L : ℝ) (Z : Config d N) : ℝ≥0∞ :=
  ENNReal.ofReal ((((N:ℝ)^2)⁻¹) *
    ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
      nearError s r L (Z p.1,Z p.2))

theorem near_sum_le (s r L : ℝ) (ν : Measure (Config d (2*n)))
    {W C : ℝ} (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hw : ∀ i : Fin n, ∀ (a b : Fin 2), a ≠ b →
      ∫⁻ Z, ENNReal.ofReal (nearError s r L
        (Z (finProdFinEquiv (a,i)), Z (finProdFinEquiv (b,i)))) ∂ν ≤ ENNReal.ofReal W)
    (hc : ∀ i l : Fin n, ∀ (a b : Fin 2), i ≠ l →
      ∫⁻ Z, ENNReal.ofReal (nearError s r L
        (Z (finProdFinEquiv (a,i)), Z (finProdFinEquiv (b,l)))) ∂ν ≤ ENNReal.ofReal C) :
    ∫⁻ Z, nearMean s r L Z ∂ν ≤ ENNReal.ofReal (((((2*n:ℕ):ℝ)^2)⁻¹) *
      (2^2 * (n * W + (n:ℝ)^2 * C))) := by
  let D : ℝ := ((((2*n:ℕ):ℝ)^2)⁻¹)
  let S := (Finset.univ : Finset (Fin (2*n) × Fin (2*n))).filter (fun p => p.1 < p.2)
  let A (p : Fin (2*n) × Fin (2*n)) (Z : Config d (2*n)) :=
    ENNReal.ofReal (nearError s r L (Z p.1, Z p.2))
  have hm : ∀ p, Measurable (A p) := by
    intro p
    have hp : Measurable (fun Z : Config d (2*n) => (Z p.1, Z p.2)) := by fun_prop
    exact ENNReal.measurable_ofReal.comp (((measurable_rieszPotential_diff (d := d) s).comp hp).sub
      ((measurable_potTr (d := d) s r L).comp hp)).abs
  let f (i l : Fin (2*n)) := if (finProdFinEquiv.symm i : Fin 2 × Fin n).2 =
    (finProdFinEquiv.symm l : Fin 2 × Fin n).2 then W else C
  have hf : ∀ i l, 0 ≤ f i l := fun i l => by unfold f; split <;> assumption
  have htotal : ∑ p ∈ S, f p.1 p.2 ≤ 2^2 * (n * W + (n:ℝ)^2 * C) := by
    refine (sum_filter_lt_le_grp (m:=2) (n:=n) f hW (fun _ _ => C)
      (fun _ _ _ => hC) (by intros; simp only [f, Equiv.symm_apply_apply, ite_true, le_refl]) (by intros i l a b hil; simp only [f, Equiv.symm_apply_apply, ite_eq_right hil, le_refl])).trans ?_
    norm_num only [Nat.cast_ofNat]
    gcongr
    calc
      _ ≤ ∑ _i : Fin n, ∑ _l : Fin n, C :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) (fun _ _ _ => hC)
      _ = _ := by simp; ring
  have hsum : ∀ p ∈ S, ∫⁻ Z, A p Z ∂ν ≤ ENNReal.ofReal (f p.1 p.2) := by
    rintro ⟨i,l⟩ hil
    have hil' : i ≠ l := (Finset.mem_filter.1 hil).2.ne
    obtain ⟨⟨a,j⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨b,k⟩, rfl⟩ := finProdFinEquiv.surjective l
    simp only [A, f, Equiv.symm_apply_apply]
    split_ifs with h
    · subst k
      exact hw j a b (by intro e; subst b; exact hil' rfl)
    · exact hc j k a b h
  have hD : 0 ≤ D := by unfold D; positivity
  have he : ∀ Z : Config d (2*n), nearMean s r L Z =
      ENNReal.ofReal D * ∑ p ∈ S, A p Z := by
    intro Z
    rw [nearMean, ENNReal.ofReal_mul hD, ENNReal.ofReal_sum_of_nonneg
      (fun (p : Fin (2*n) × Fin (2*n)) _ => show 0 ≤ nearError s r L (Z p.1,Z p.2) from abs_nonneg _)]
  simp_rw [he]
  rw [lintegral_const_mul _ (Finset.measurable_sum S fun p _ => hm p),
    lintegral_finsetSum _ fun p _ => hm p, ENNReal.ofReal_mul hD]
  gcongr
  exact (Finset.sum_le_sum hsum |>.trans (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => hf p.1 p.2)]
    exact ENNReal.ofReal_le_ofReal htotal))

end KineticRiesz.Pro.Round

