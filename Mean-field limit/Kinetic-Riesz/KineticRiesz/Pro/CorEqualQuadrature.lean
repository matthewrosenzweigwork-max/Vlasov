module
public import KineticRiesz.Pro.CorEqualStability
public import KineticRiesz.Pro.ClassAcceleration

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Pro.EqualGrid

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Pro.Class KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneA.ThClassStab

variable {d q : ℕ} {hq : 2*q ≤ d} {β A s T : ℝ} {μ : Phase d → ℝ}

theorem grid_quadrature (hs0 : 0 ≤ s) (hs : s < (d:ℝ)-1)
    (hp : 2 ≤ d-q) (hq0 : 0 < q) (hβ : 0 < β) (hAβ : A < β)
    {K : Set (Pos d)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) (L : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ K, ∀ y ∈ K, (∀ l, δ ≤ planeRadius q hq l x) →
      (∀ l, δ ≤ planeRadius q hq l y) → (n:ℝ)^(-A) < gridDist q hq x y →
      ∀ j : Fin n, ‖(Fintype.card (GridIdx (side β n q j)):ℝ)⁻¹ •
        ∑ a : GridIdx (side β n q j), rieszForce s (x-planeRotation q hq (gridAngle a) y) -
          angAvgForce s q hq x y‖ ≤ (n:ℝ)^(-L) := by
  obtain ⟨C,c,hC,hc,h⟩ := ThClassCube.tc17b_cube d q s hq hs0 hs hp hq0 K hK δ hδ
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hcast.eventually (cube_numeric q hC hc hAβ hs0 L),eventually_gt_atTop (0:ℕ)]
    with n hnum hn
  intro x hx y hy hr hr' hD j
  let m := ⌈(n:ℝ)^β⌉₊
  have hm : 0 < m := side_pos (β:=β) hn j ⟨0,hq0⟩
  have hdist : 0 < gridDist q hq x y := lt_of_le_of_lt (Real.rpow_nonneg (Nat.cast_nonneg _) _) hD
  have hmwin := ceil_window hβ.le hn
  change ‖(Fintype.card (GridIdx (fun _ : Fin q => m)):ℝ)⁻¹ •
    ∑ a : GridIdx (fun _ : Fin q => m), rieszForce s (x-planeRotation q hq (gridAngle a) y) -
      angAvgForce s q hq x y‖ ≤ _
  rw [ThClassAliasOp.card_gridIdx]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Nat.cast_pow]
  exact (h x hx y hy hr hr' hdist m hm).trans (hnum m _ hmwin.1 hD.le)

theorem sum_gridWeight {n : ℕ} (hn : 0 < n) :
    ∑ j : Fin n, gridWeight (count β q n) (side β n q) j = 1 := by
  have hw (j : Fin n) : gridWeight (count β q n) (side β n q) j = (n:ℝ)⁻¹ := by
    have hm : (0:ℝ) < (⌈(n:ℝ)^β⌉₊:ℕ) := by
      exact_mod_cast (Nat.ceil_pos.2 (Real.rpow_pos_of_pos (by exact_mod_cast hn) β))
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    unfold gridWeight count
    rw [ThClassAliasOp.card_gridIdx]
    simp only [side,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
    field_simp
  simp_rw [hw]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast hn.ne')

/-- Physical acceleration minus its comparison mean and centered fluctuation.
Uses the actual common-grid field and the angular mean identity. -/
theorem ordinary_quadrature_residual (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ)-1)
    (hp : 2 ≤ d-q) (hq0 : 0 < q) (hβ : 0 < β) (hAβ : A < β)
    {K : Set (Pos d)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) (L : ℝ) :
    ∀ᶠ n : ℕ in atTop,
    ∀ (X : Config d n), (∀ i, (X i).1 ∈ K ∧ ∀ l, δ ≤ planeRadius q hq l (X i).1) →
      (∀ i j, i ≠ j → (n:ℝ)^(-A) < gridDist q hq (X i).1 (X j).1) →
    ∀ (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (t : ℝ) (i : Fin n) (M V : ℝ),
      (∀ j, Measurable (compDens μ Ψ j t)) →
      (∀ j a z, compDens μ Ψ j t (phaseRotation q hq a z) = compDens μ Ψ j t z) →
      (∀ j z, |compDens μ Ψ j t z| ≤ M) →
      (∀ j z, compDens μ Ψ j t z ≠ 0 → ‖z‖ ≤ V) →
      ‖exactAcc s hq β (fun j => (X j).1) i -
        (selfForce s q hq (count β q n) (side β n q i) (X i).1 +
          compField s μ (gridWeight (count β q n) (side β n q)) Ψ t (X i).1) -
        fluct s hq (count β q n) (side β n q) μ Ψ t i (X i) X +
        gridWeight (count β q n) (side β n q) i •
          ∫ y, rieszForce s ((X i).1-y.1) ∂densMeas (compDens μ Ψ i t)‖ ≤ (n:ℝ)^(-L) := by
  filter_upwards [grid_quadrature (hq:=hq) hs0 hs hp hq0 hβ hAβ hK hδ L,
    eventually_gt_atTop (0:ℕ)] with n hQ hn
  intro X hX hsep Ψ t i M V hm hrot hM hV
  have havg (j) := angular_mean (d:=d) (by omega) hq hs0 (by linarith)
    (hm j) (hrot j) (hM j) (hV j) (X i).1
  unfold fluct centeredKernel compField
  simp_rw [havg]
  refine difference_bound (by exact_mod_cast hn) i _ _ (gridWeight (count β q n) (side β n q))
    (fun j => (Fintype.card (GridIdx (side β n q j)) : ℝ)⁻¹ •
      ∑ a : GridIdx (side β n q j), rieszForce s ((X i).1 - planeRotation q hq (gridAngle a) (X j).1))
    (fun j => angAvgForce s q hq (X i).1 (X j).1)
    (fun j => ∫ y, rieszForce s ((X i).1-y.1) ∂densMeas (compDens μ Ψ j t))
    (ThClassFb.gridWeight_nonneg _ _) (sum_gridWeight hn) ?_ (by positivity) ?_
  · simp only [exactAcc,accR,Finset.notMem_empty,and_self,not_false_eq_true,ite_true]
  · intro j hij
    exact hQ _ (hX i).1 _ (hX j).1 (hX i).2 (hX j).2 (hsep i j hij) j

end KineticRiesz.Pro.EqualGrid
