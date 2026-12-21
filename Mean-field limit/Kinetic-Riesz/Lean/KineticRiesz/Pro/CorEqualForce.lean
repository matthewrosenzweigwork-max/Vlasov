module

public import KineticRiesz.Impl.LaneA.ThClassFbStep
public import KineticRiesz.Pro.CorEqualSetup

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Pro.EqualGrid

open MeasureTheory Set Metric Filter Topology KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneA.ThClass KineticRiesz.Impl.LaneA.ThClassFb
open KineticRiesz.Impl.LaneA.ThClassSubmult KineticRiesz.Impl.LaneA.ThClassBetween
open KineticRiesz.Impl.LaneA.ThClassWithinGrid KineticRiesz.Impl.LaneA.ThClassFbSum

variable {d q n m : ℕ}

abbrev cube (_ : Fin n) (_ : Fin q) : ℕ := m

/-- Exact cancellation: on identical grids, the constant-input force of a pair is independent
of the target angle, not merely exponentially close to the continuous average. -/
theorem equal_Qf_zero (hq : 2 * q ≤ d) (s : ℝ) (hm : 0 < m) (X X' : Pos d) :
    Qf hq s (SI := fun _ => m) (fun _ => m) X X'
       ((Fintype.card (GridIdx (fun _ : Fin q => m)) : ℝ)⁻¹ •
         ∑ α' : GridIdx (fun _ : Fin q => m), rieszForce s
           (X - planeRotation q hq (gridAngle α') X')) = 0 :=
  Qf_ordinary_eq hq s (fun _ => hm) (fun _ => rfl) X X'

/-- The lossless common-grid force bound. The constants control within-grid second
differences and ordinary between-grid deformations. No exceptional-index separation
or manufactured forcing term appears. -/
theorem equal_forcebound (hq : 2 * q ≤ d) (hq0 : 0 < q) (s : ℝ) (hs : 0 ≤ s)
    (hsd : s < (d : ℝ) - 1) (hp : 2 ≤ d - q) (K : Set (Pos d)) (hK : IsCompact K)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C c ε D : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ 0 < D ∧
      ∀ {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (X : Fin n → Pos d)
        (hX : ∀ i, X i ∈ K ∧ ∀ l, δ ≤ planeRadius q hq l (X i))
        (y : (i : Fin n) → GridIdx (fun _ : Fin q => m) → Pos d) (ρ : ℝ)
        (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (u : ℝ) (hu : 0 < u)
        (hsep : ∀ i j, i ≠ j → u ≤ gridDist q hq (X i) (X j))
        (hu1 : 1 ≤ c * m * u)
        (hYε : ∑ i, anorm ρ 1 (y i) ≤ ε) (hYD : D * (∑ i, anorm ρ 1 (y i)) ≤ u),
        let N := n * m ^ q
        let sides : Fin n → Fin q → ℕ := fun _ _ => m
        let F : Fin n → Fin n → Pos d := fun i j =>
          (Fintype.card (GridIdx (fun _ : Fin q => m)) : ℝ)⁻¹ •
            ∑ α' : GridIdx (fun _ : Fin q => m), rieszForce s
              (X i - planeRotation q hq (gridAngle α') (X j))
        let Λ : ℝ := 1 + ⨆ i, (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
          gridDist q hq (X i) (X j) ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s) - 1)
        ∑ i, anorm ρ 0 (fun α : GridIdx (fun _ : Fin q => m) => planeRotation q hq (-gridAngle α)
            ((N : ℝ)⁻¹ • ∑ b ∈ (Finset.univ : Finset (Σ _ : Fin n, GridIdx (fun _ : Fin q => m))).erase ⟨i, α⟩,
              rieszForce s (planeRotation q hq (gridAngle α) (X i + y i α) -
                planeRotation q hq (gridAngle b.2) (X b.1 + y b.1 b.2))) -
          (selfForce s q hq N (sides i) (X i) +
            ∑ j ∈ Finset.univ.erase i, gridWeight N sides j • F i j)) ≤
          C * Λ * (∑ i, anorm ρ 0 (y i)) +
          C * ((1 + Real.log m) * (m : ℝ) ^ max (s - q) 0 / n) * (∑ i, anorm ρ 2 (y i)) := by
  obtain ⟨Cw, ε, hCw, hε, hwithin⟩ := within_grid_le hq hq0 s hs K hK δ hδ
  obtain ⟨Cb, c, Cx, hCb, hc, hCx, hbetween⟩ := between_pair_le hq hq0 s hs hsd hp K hK δ hδ
  let low := 2 * 8 ^ q * Cb
  let high := Cw * 2 * 8 ^ q * 2 ^ max (s - q) 0
  refine ⟨max low high, c, ε, 2 * Cx, lt_max_of_lt_left (by dsimp [low]; positivity),
    hc, hε, by positivity, ?_⟩
  intro n m hn hm X hX y ρ hρ0 hρ1 u hu hsep hu1 hYε hYD
  dsimp only
  set sides : Fin n → Fin q → ℕ := fun _ _ => m
  set N := n * m ^ q
  set F : Fin n → Fin n → Pos d := fun i j =>
    (Fintype.card (GridIdx (sides j)) : ℝ)⁻¹ • ∑ α' : GridIdx (sides j),
      rieszForce s (X i - planeRotation q hq (gridAngle α') (X j))
  set a : ℝ := ((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s
  set g : Fin n → Fin n → ℝ := fun i j => gridDist q hq (X i) (X j) ^ (-a - 1)
  have hside : ∀ i l, 0 < sides i l := fun _ _ => hm
  have hNr : (N : ℝ) = n * (m : ℝ) ^ q := by dsimp [N]; push_cast; rfl
  have hN0 : (0 : ℝ) < N := by rw [hNr]; positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hweight (j : Fin n) : gridWeight N sides j = (n : ℝ)⁻¹ := by
    unfold gridWeight
    rw [Fintype.card_pi]
    simp only [sides, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    push_cast
    rw [hNr]
    field_simp
  have hY (k : ℕ) (i : Fin n) : anorm ρ k (y i) ≤ ∑ j, anorm ρ k (y j) :=
    Finset.single_le_sum (fun j _ => anorm_nonneg ρ k (y j)) (Finset.mem_univ i)
  have ht (i : Fin n) : anorm ρ 1 (y i) ≤ ε := (hY 1 i).trans hYε
  have hlow : (n : ℝ) * (m : ℝ) ^ q / 4 ^ q ≤ N := by
    rw [hNr]
    exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  have hWp := within_part hq s hCw hwithin sides hside N m (by omega) hn
    (fun i l => by change m ≤ 2 * m; omega) hlow X hX y ρ hρ0 ht
  have hpair (i j : Fin n) (hj : j ∈ Finset.univ.erase i) :
      anorm ρ 0 (Tf hq s (X i) (X j) (y i) (y j)) ≤
        Cb * g i j * (anorm ρ 0 (y i) + anorm ρ 0 (y j)) := by
    have hij := (Finset.ne_of_mem_erase hj).symm
    have hb := hsep i j hij
    have hb' := hu.trans_le hb
    have hθ : 1 ≤ c * m * gridDist q hq (X i) (X j) :=
      hu1.trans (mul_le_mul_of_nonneg_left hb (by positivity))
    obtain ⟨hp, -⟩ := hbetween (X i) (hX i).1 (X j) (hX j).1 (hX i).2 (hX j).2 hb'
      (sides i) (sides j) m ρ (fun _ => le_rfl) (fun _ => le_rfl) hθ
      (fun _ => by simp [sides, (show 0 ≤ c * m * gridDist q hq (X i) (X j) / 2 by positivity)])
      hρ0 hρ1
    refine hp (y i) (y j) ?_
    have hi := (anorm_mono ρ (Nat.zero_le 1) (y i)).trans (hY 1 i)
    have hj' := (anorm_mono ρ (Nat.zero_le 1) (y j)).trans (hY 1 j)
    exact (calc
      _ ≤ Cx * ((∑ k, anorm ρ 1 (y k)) + ∑ k, anorm ρ 1 (y k)) :=
        mul_le_mul_of_nonneg_left (add_le_add hi hj') hCx.le
      _ = 2 * Cx * (∑ k, anorm ρ 1 (y k)) := by ring
      _ ≤ u := hYD).trans hb
  have hQ (i j : Fin n) : Qf hq s (SI := sides i) (sides j) (X i) (X j) (F i j) = 0 :=
    equal_Qf_zero hq s hm (X i) (X j)
  have hω (j : Fin n) : gridWeight N sides j ≤ 8 ^ q / n := by
    rw [hweight, ← one_div]
    exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) hn0.le
  have hL := lambda_sum_le g (fun i j => by simp only [g]; rw [gridDist_symm])
    (fun i j => Real.rpow_nonneg (gridDist_nonneg q hq _ _) _) (fun j => gridWeight N sides j)
    (fun i => anorm ρ 0 (y i)) (fun i => anorm_nonneg ρ 0 (y i)) hCb.le (by positivity) hω
  have hbetweenSum :
      (∑ i, ∑ j ∈ Finset.univ.erase i, gridWeight N sides j *
        (anorm ρ 0 (Tf hq s (X i) (X j) (y i) (y j)) +
          anorm ρ 0 (Qf hq s (SI := sides i) (sides j) (X i) (X j) (F i j)))) ≤
        ∑ i, ∑ j ∈ Finset.univ.erase i, gridWeight N sides j *
          (Cb * g i j * (anorm ρ 0 (y i) + anorm ρ 0 (y j))) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
    rw [hQ, anorm_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (hpair i j hj) (gridWeight_nonneg N sides j)
  have hmain := wdot_sum_le hq s sides hside N X y F ρ
  refine hmain.trans ((add_le_add hWp (hbetweenSum.trans hL)).trans ?_)
  have hΛ : 0 ≤ 1 + ⨆ i, (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, g i j := by
    have h : 0 ≤ ⨆ i, (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, g i j :=
      Real.iSup_nonneg fun i => mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
        Real.rpow_nonneg (gridDist_nonneg q hq _ _) _)
    linarith
  have h0 : 0 ≤ ∑ i, anorm ρ 0 (y i) := Finset.sum_nonneg fun i _ => anorm_nonneg ρ 0 (y i)
  have h2 : 0 ≤ ∑ i, anorm ρ 2 (y i) := Finset.sum_nonneg fun i _ => anorm_nonneg ρ 2 (y i)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have heps : 0 ≤ (1 + Real.log m) * (m : ℝ) ^ max (s - q) 0 / n := by
    have := Real.log_nonneg hm1
    positivity
  exact (add_comm _ _).le.trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left low high) hΛ) h0)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right low high) heps) h2))

end KineticRiesz.Pro.EqualGrid
