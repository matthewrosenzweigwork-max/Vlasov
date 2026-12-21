module
public import KineticRiesz.Pro.PrManyPhysicalMoments
public import KineticRiesz.Pro.PrManyEnergyGate
public import KineticRiesz.Pro.ThMainTrackEnergy
public import KineticRiesz.Impl.LaneA.LemEstPair

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory Set
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA.LemEst
open KineticRiesz.Pro.Class (Vertex)
open scoped ENNReal NNReal
variable {d q n N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}

theorem potential_zero (s : ℝ) : rieszPotential (d := d) s 0 = 0 := by
  unfold rieszPotential
  split_ifs with h
  · simp
  · rw [norm_zero,Real.zero_rpow (neg_ne_zero.2 h),zero_div]

theorem energy_ordered (s : ℝ) (Z : Config d N) :
    particleEnergy s Z =
      (2*(N:ℝ))⁻¹ * ∑ i, ‖(Z i).2‖^2 +
      (1/2:ℝ)*((N:ℝ)^2)⁻¹ * ∑ i, ∑ j, rieszPotential s ((Z i).1-(Z j).1) := by
  let P := fun p : Fin N × Fin N => rieszPotential s ((Z p.1).1-(Z p.2).1)
  have hsym (p : Fin N × Fin N) : P p.swap = P p := by
    simp only [P,Prod.fst_swap,Prod.snd_swap,rieszPotential,norm_sub_rev (Z p.2).1 (Z p.1).1]
  have hz (i : Fin N) : P (i,i) = 0 := by simp [P,potential_zero]
  have hl := KineticRiesz.Impl.LaneB.LemStats.sum_ne_eq_sum_lt P
  simp only [hsym,Finset.sum_add_distrib] at hl
  have hall :
      (∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2), P p) =
       ∑ i, ∑ j, rieszPotential s ((Z i).1-(Z j).1) := by
    rw [Finset.sum_filter,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst j; simp [hz i,P,potential_zero]
    · simp [h,P]
  rw [hall] at hl
  unfold particleEnergy
  change _ + _*(∑ p ∈ unorderedPairs N, P p) = _
  rw [hl]
  simp only [unorderedPairs]
  ring

theorem particleEnergy_relabel (s : ℝ) (Z : Config d N) (σ : Equiv.Perm (Fin N)) :
    particleEnergy s (Z ∘ σ) = particleEnergy s Z := by
  simp only [energy_ordered,Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => ‖(Z i).2‖^2)]
  have hh (i : Fin N) : (∑ j, rieszPotential s ((Z (σ i)).1-(Z (σ j)).1)) =
      ∑ j, rieszPotential s ((Z (σ i)).1-(Z j).1) :=
    Equiv.sum_comp σ (fun j => rieszPotential s ((Z (σ i)).1-(Z j).1))
  simp_rw [hh]
  exact congrArg (fun x : ℝ => (2*(N:ℝ))⁻¹ * (∑ i, ‖(Z i).2‖^2) +
    ((1/2:ℝ)*((N:ℝ)^2)⁻¹)*x)
    (Equiv.sum_comp σ (fun i => ∑ j, rieszPotential s ((Z i).1-(Z j).1)))

theorem weight_sum_of_equiv (e : Fin N ≃ Vertex side) (hN : 0 < N) :
    ∑ i, gridWeight N side i = 1 := by
  have h := Fintype.card_congr e
  rw [Fintype.card_fin,Fintype.card_sigma] at h
  unfold gridWeight
  rw [←Finset.sum_div,← Nat.cast_sum,←h, div_self (by positivity)]

theorem clip_eq_of_abs_le {M x : ℝ} (h : |x| ≤ M) : clip M x = x := by
  unfold clip
  rw [min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

/-- Quantitative control of both signs of the omitted tail, including the log
interaction. The same clipping is used here and in the variance statistic. -/
theorem clip_error_rpow {M p x : ℝ} (hM : 0 < M) (hp : 1 ≤ p) :
    |x - clip M x| ≤ M^(1-p)*|x|^p := by
  by_cases ha : |x| ≤ M
  · rw [clip_eq_of_abs_le ha,sub_self,abs_zero]
    positivity
  have hx : M ≤ |x| := le_of_not_ge ha
  have hsplit : |x - clip M x| ≤ |x| := by
    unfold clip
    rcases le_or_gt x M with hh | hh
    · rw [min_eq_right hh]
      rcases le_or_gt (-M) x with h | h
      · simp [max_eq_right h]
      · rw [max_eq_left h.le, abs_of_nonpos (by linarith : x - -M ≤ 0),
          abs_of_nonpos (by linarith : x ≤ 0)]
        linarith
    · rw [min_eq_left hh.le, max_eq_right (by linarith : -M ≤ M),
        abs_of_nonneg (sub_nonneg.2 hh.le),abs_of_nonneg (hM.le.trans hh.le)]
      linarith
  apply hsplit.trans
  have hpow : M^(p-1) ≤ |x|^(p-1) :=
    Real.rpow_le_rpow hM.le hx (by linarith)
  have hprod : M^(p-1) * |x| ≤ |x|^p := by
    calc
      M^(p-1) * |x| ≤ |x|^(p-1) * |x| := mul_le_mul_of_nonneg_right hpow (abs_nonneg x)
      _ = |x|^(p-1) * |x|^(1:ℝ) := by rw [Real.rpow_one]
      _ = |x|^p := by
        rw [← Real.rpow_add (hM.trans_le hx), show p-1+1 = p by ring]
  rw [show 1-p = -(p-1) by ring,Real.rpow_neg hM.le,inv_mul_eq_div]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hM _)).2 (by simpa [mul_comm] using hprod)

/-- Exact representation of the physical Hamiltonian in grid-pair coordinates.
The right-hand side includes the full same-grid term, with no removed diagonal
term hidden in the identity (the actual frozen potential vanishes at zero). -/
theorem grid_energy_identity (e : Fin N ≃ Vertex side) (Z : Config d N) (s : ℝ) :
    particleEnergy s Z =
      (2*(N:ℝ))⁻¹ * (∑ i : Fin n, ∑ a : GridIdx (side i), ‖(Z (e.symm ⟨i,a⟩)).2‖^2) +
      (1/2:ℝ)*((N:ℝ)^2)⁻¹ * (∑ i : Fin n, ∑ j : Fin n,
        ∑ a : GridIdx (side i), ∑ b : GridIdx (side j),
          rieszPotential s ((Z (e.symm ⟨i,a⟩)).1-(Z (e.symm ⟨j,b⟩)).1)) := by
  rw [energy_ordered, ←Equiv.sum_comp e.symm (fun i => ‖(Z i).2‖^2),Fintype.sum_sigma]
  rw [←Equiv.sum_comp e.symm (fun i => ∑ j,rieszPotential s ((Z i).1-(Z j).1)),Fintype.sum_sigma]
  simp_rw [←Equiv.sum_comp e.symm (fun j => rieszPotential s ((Z (e.symm ⟨_,_⟩)).1-(Z j).1)),
    Fintype.sum_sigma]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_comm

end KineticRiesz.Pro.PrMany
