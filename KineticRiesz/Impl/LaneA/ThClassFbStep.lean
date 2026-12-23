module

public import KineticRiesz.Impl.LaneA.ThClassFbPair
public import KineticRiesz.Impl.LaneA.ThClassFbDecomp
public import KineticRiesz.Impl.LaneA.ThClassFbSum

/-!
# th:class TC-18b/c piece 5d-1 (author A): the fixed-`N` estimate (source l.4641-4821)

For one configuration (fixed `N`), with the within-grid bound (`within_grid_le`) and the pair bound
(`between_pair_le`) given as hypotheses on their constants, and explicit numerical side/separation conditions
(supplied in piece 5d-2 from `fb_thresholds`):
`∑_i |ẇ_i|_{ρ,0} ≤ 2·8^q C_b Λ Y₀ + C' ε_n² Y₂ + n 8^q e`, where
`e = C_b u'^{-a} 3q2^q e^{-c m' u'/2}` bounds each quadrature error (zero for two ordinary grids).
-/

set_option autoImplicit false

@[expose] public section

open Finset

namespace KineticRiesz.Impl.LaneA.ThClassFb

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA.ThClass
  KineticRiesz.Impl.LaneA.ThClassSubmult KineticRiesz.Impl.LaneA.ThClassBetween
  KineticRiesz.Impl.LaneA.ThClassWithinGrid KineticRiesz.Impl.LaneA.ThClassFbSum

variable {d q : ℕ}

theorem gridDist_symm (hq : 2 * q ≤ d) (x x' : Pos d) : gridDist q hq x x' = gridDist q hq x' x := by
  unfold gridDist
  congr 2
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

/-- The within-grid part `W_i`. -/
noncomputable def Wf (hq : 2 * q ≤ d) (s : ℝ) {S : Fin q → ℕ} (X : Pos d) (y : GridIdx S → Pos d) :
    GridIdx S → Pos d :=
  fun γ => ∑ β ∈ nzIdx S, (rieszForce s (X + y γ - planeRotation q hq (gridAngle β) (X + y (γ + β))) -
    rieszForce s (X - planeRotation q hq (gridAngle β) X))

/-- The deformation part `T_ij`. -/
noncomputable def Tf (hq : 2 * q ≤ d) (s : ℝ) {SI SJ : Fin q → ℕ} (X X' : Pos d) (yI : GridIdx SI → Pos d)
    (yJ : GridIdx SJ → Pos d) : GridIdx SI → Pos d :=
  fun α => (Fintype.card (GridIdx SJ) : ℝ)⁻¹ • ∑ α' : GridIdx SJ,
    (rieszForce s (X + yI α - planeRotation q hq (gridAngle α' - gridAngle α) (X' + yJ α')) -
      rieszForce s (X - planeRotation q hq (gridAngle α' - gridAngle α) X'))

/-- The quadrature part `Q_ij` against a pair force `v`. -/
noncomputable def Qf (hq : 2 * q ≤ d) (s : ℝ) {SI : Fin q → ℕ} (SJ : Fin q → ℕ) (X X' v : Pos d) :
    GridIdx SI → Pos d :=
  fun α => (Fintype.card (GridIdx SJ) : ℝ)⁻¹ • ∑ α' : GridIdx SJ,
    rieszForce s (X - planeRotation q hq (gridAngle α' - gridAngle α) X') - v

theorem gridWeight_nonneg {n : ℕ} (N : ℕ) (side : Fin n → Fin q → ℕ) (j : Fin n) : 0 ≤ gridWeight N side j := by
  unfold gridWeight; positivity

/-- Triangle inequality on the splitting of `ẇ_i`. -/
theorem wdot_sum_le (hq : 2 * q ≤ d) (s : ℝ) {n : ℕ} (side : Fin n → Fin q → ℕ) (hS : ∀ i l, 0 < side i l)
    (N : ℕ) (X : Fin n → Pos d) (y : (i : Fin n) → GridIdx (side i) → Pos d) (F : Fin n → Fin n → Pos d)
    (ρ : ℝ) :
    ∑ i, anorm ρ 0 (fun α : GridIdx (side i) => planeRotation q hq (-gridAngle α)
        ((N : ℝ)⁻¹ • ∑ b ∈ (Finset.univ : Finset (Σ j, GridIdx (side j))).erase ⟨i, α⟩,
          rieszForce s (planeRotation q hq (gridAngle α) (X i + y i α) -
            planeRotation q hq (gridAngle b.2) (X b.1 + y b.1 b.2))) -
      (selfForce s q hq N (side i) (X i) + ∑ j ∈ Finset.univ.erase i, gridWeight N side j • F i j)) ≤
    ∑ i, (N : ℝ)⁻¹ * anorm ρ 0 (Wf hq s (X i) (y i)) +
      ∑ i, ∑ j ∈ Finset.univ.erase i, gridWeight N side j *
        (anorm ρ 0 (Tf hq s (X i) (X j) (y i) (y j)) + anorm ρ 0 (Qf hq s (SI := side i) (side j) (X i) (X j) (F i j))) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  calc _ = anorm ρ 0 (fun α => (N : ℝ)⁻¹ • Wf hq s (X i) (y i) α +
          ∑ j ∈ Finset.univ.erase i, gridWeight N side j •
            (Tf hq s (X i) (X j) (y i) (y j) α + Qf hq s (side j) (X i) (X j) (F i j) α)) := by
        congr 1; funext α; exact wdot_decomp hq s side hS N X y i α (F i)
    _ ≤ anorm ρ 0 (fun α => (N : ℝ)⁻¹ • Wf hq s (X i) (y i) α) +
          anorm ρ 0 (fun α => ∑ j ∈ Finset.univ.erase i, gridWeight N side j •
            (Tf hq s (X i) (X j) (y i) (y j) α + Qf hq s (side j) (X i) (X j) (F i j) α)) :=
        anorm_add_le _ _ _ _
    _ ≤ _ := by
        refine add_le_add (le_of_eq ?_) ?_
        · rw [anorm_smul, abs_of_nonneg (by positivity)]
        · refine (anorm_sum_le _ _ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [anorm_smul, abs_of_nonneg (gridWeight_nonneg N side j)]
          exact mul_le_mul_of_nonneg_left (anorm_add_le _ _ _ _) (gridWeight_nonneg N side j)

/-- Two ordinary grids (equal sides): no quadrature error. -/
theorem Qf_ordinary_eq (hq : 2 * q ≤ d) (s : ℝ) {SI SJ : Fin q → ℕ} (hJ : ∀ l, 0 < SJ l)
    (h : ∀ l, SI l = SJ l) (X X' : Pos d) :
    Qf hq s (SI := SI) SJ X X' ((Fintype.card (GridIdx SJ) : ℝ)⁻¹ •
      ∑ α' : GridIdx SJ, rieszForce s (X - planeRotation q hq (gridAngle α') X')) = 0 := by
  funext α
  have := sum_rot_shift hq hJ h α (fun O => rieszForce s (X - O X'))
  simp only [Qf, Pi.zero_apply]
  rw [this, sub_self]

/-- Side differences for a pair of distinct grids. -/
theorem side_diff_le {n : ℕ} (side : Fin n → Fin q → ℕ) (m : ℕ) (spec exc : Finset (Fin n))
    {dev devE cm b u' u'' : ℝ} (hord : ∀ i, i ∉ exc → ∀ l, side i l = m)
    (hdev : ∀ i l, |(side i l : ℝ) - m| ≤ dev) (hdevE : ∀ i, i ∉ spec → ∀ l, |(side i l : ℝ) - m| ≤ devE)
    (hcm : 0 ≤ cm) (hE : 2 * devE ≤ cm * u' / 2) (hS : 2 * dev ≤ cm * u'' / 2) (i j : Fin n)
    (hb' : (i ∈ exc ∨ j ∈ exc) → u' ≤ b) (hb'' : (i ∈ spec ∨ j ∈ spec) → u'' ≤ b) (hb0 : 0 ≤ b)
    (l : Fin q) : |(side i l : ℝ) - side j l| ≤ cm * b / 2 := by
  have htri : |(side i l : ℝ) - side j l| ≤ |(side i l : ℝ) - m| + |(side j l : ℝ) - m| := by
    have := abs_sub_le (side i l : ℝ) m (side j l)
    rwa [abs_sub_comm (m : ℝ)] at this
  by_cases hsp : i ∈ spec ∨ j ∈ spec
  · have := hb'' hsp
    have := mul_le_mul_of_nonneg_left this hcm
    linarith [hdev i l, hdev j l]
  · push Not at hsp
    by_cases hex : i ∈ exc ∨ j ∈ exc
    · have := hb' hex
      have := mul_le_mul_of_nonneg_left this hcm
      linarith [hdevE i hsp.1 l, hdevE j hsp.2 l]
    · push Not at hex
      rw [hord i hex.1 l, hord j hex.2 l, sub_self, abs_zero]
      positivity

/-- The quadrature error of a non-ordinary pair, in terms of the separation threshold `u'`. -/
theorem quad_numeric (q : ℕ) {Cb cm a b u' : ℝ} (hCb : 0 ≤ Cb) (hcm : 0 ≤ cm) (ha : 0 ≤ a) (hu' : 0 < u')
    (hb : u' ≤ b) (hr0 : Real.exp (-(cm * u' / 2)) ≤ 1 / 4) :
    Cb * b ^ (-a) * ((1 + 2 * Real.exp (-(cm * b / 2)) / (1 - Real.exp (-(cm * b / 2)))) ^ q - 1) ≤
      Cb * u' ^ (-a) * (3 * q * 2 ^ q * Real.exp (-(cm * u' / 2))) := by
  have hrr : Real.exp (-(cm * b / 2)) ≤ Real.exp (-(cm * u' / 2)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have := mul_le_mul_of_nonneg_left hb hcm
    linarith
  have hr0' : 0 ≤ Real.exp (-(cm * b / 2)) := (Real.exp_pos _).le
  have hr4 : Real.exp (-(cm * b / 2)) ≤ 1 / 4 := hrr.trans hr0
  have hQ := quad_ratio_le q hr0' hr4
  have hQ0 : 0 ≤ (1 + 2 * Real.exp (-(cm * b / 2)) / (1 - Real.exp (-(cm * b / 2)))) ^ q - 1 := by
    have h1 : 0 < 1 - Real.exp (-(cm * b / 2)) := by linarith
    have : (1 : ℝ) ≤ (1 + 2 * Real.exp (-(cm * b / 2)) / (1 - Real.exp (-(cm * b / 2)))) ^ q :=
      one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    linarith
  have hpow : b ^ (-a) ≤ u' ^ (-a) := Real.rpow_le_rpow_of_nonpos hu' hb (neg_nonpos.2 ha)
  refine mul_le_mul (mul_le_mul_of_nonneg_left hpow hCb) ?_ hQ0 (by positivity)
  exact hQ.trans (mul_le_mul_of_nonneg_left hrr (by positivity))

/-- One pair `i ≠ j`: the deformation and quadrature parts. -/
theorem pair_step (hq : 2 * q ≤ d) (s : ℝ) {K : Set (Pos d)} {δ : ℝ} {Cb cb Cx : ℝ} (hCb : 0 < Cb)
    (hcb : 0 < cb) (hCx : 0 < Cx)
    (hbetween : ∀ X ∈ K, ∀ X' ∈ K, (∀ l, δ ≤ planeRadius q hq l X) → (∀ l, δ ≤ planeRadius q hq l X') →
      0 < gridDist q hq X X' →
      ∀ (sideI sideJ : Fin q → ℕ) (m : ℕ) (ρ : ℝ), (∀ l, m ≤ sideI l) → (∀ l, m ≤ sideJ l) →
      1 ≤ cb * m * gridDist q hq X X' →
      (∀ l, |(sideI l : ℝ) - sideJ l| ≤ cb * m * gridDist q hq X X' / 2) → 0 ≤ ρ → ρ ≤ 1 →
      (∀ (yI : GridIdx sideI → Pos d) (yJ : GridIdx sideJ → Pos d),
        Cx * (anorm ρ 0 yI + anorm ρ 0 yJ) ≤ gridDist q hq X X' →
        anorm ρ 0 (fun α : GridIdx sideI => (Fintype.card (GridIdx sideJ) : ℝ)⁻¹ •
          ∑ α' : GridIdx sideJ,
            (rieszForce s (X + yI α - planeRotation q hq (gridAngle α' - gridAngle α) (X' + yJ α')) -
              rieszForce s (X - planeRotation q hq (gridAngle α' - gridAngle α) X'))) ≤
          Cb * gridDist q hq X X' ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s) - 1) *
            (anorm ρ 0 yI + anorm ρ 0 yJ)) ∧
      anorm ρ 0 (fun α : GridIdx sideI => (Fintype.card (GridIdx sideJ) : ℝ)⁻¹ •
          ∑ α' : GridIdx sideJ, rieszForce s (X - planeRotation q hq (gridAngle α' - gridAngle α) X') -
          angAvgForce s q hq X X') ≤
        Cb * gridDist q hq X X' ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) *
          ((1 + 2 * Real.exp (-(cb * m * gridDist q hq X X' / 2)) /
              (1 - Real.exp (-(cb * m * gridDist q hq X X' / 2)))) ^ q - 1))
    {n : ℕ} (side : Fin n → Fin q → ℕ) (hS : ∀ i l, 0 < side i l) (m m' : ℕ)
    (spec exc : Finset (Fin n)) (hord : ∀ i, i ∉ exc → ∀ l, side i l = m)
    {dev devE : ℝ} (hdev : ∀ i l, |(side i l : ℝ) - m| ≤ dev)
    (hdevE : ∀ i, i ∉ spec → ∀ l, |(side i l : ℝ) - m| ≤ devE) (hsideL : ∀ i l, m' ≤ side i l)
    (X : Fin n → Pos d) (hX : ∀ i, X i ∈ K ∧ ∀ l, δ ≤ planeRadius q hq l (X i))
    (y : (i : Fin n) → GridIdx (side i) → Pos d) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {u u' u'' t : ℝ} (hu0 : 0 < u) (hu'0 : 0 < u')
    (hsepA : ∀ i j, i ≠ j → u ≤ gridDist q hq (X i) (X j))
    (hsepA' : ∀ i j, i ≠ j → (i ∈ exc ∨ j ∈ exc) → u' ≤ gridDist q hq (X i) (X j))
    (hsepA'' : ∀ i j, i ≠ j → (i ∈ spec ∨ j ∈ spec) → u'' ≤ gridDist q hq (X i) (X j))
    (hu1 : 1 ≤ cb * m' * u) (hE : 2 * devE ≤ cb * m' * u' / 2) (hSp : 2 * dev ≤ cb * m' * u'' / 2)
    (hY0 : ∀ i, anorm ρ 0 (y i) ≤ t) (htx : Cx * (t + t) ≤ u)
    (hr0 : Real.exp (-(cb * m' * u' / 2)) ≤ 1 / 4) (i j : Fin n) (hij : i ≠ j) :
    anorm ρ 0 (Tf hq s (X i) (X j) (y i) (y j)) +
        anorm ρ 0 (Qf hq s (SI := side i) (side j) (X i) (X j)
          (if i ∉ exc ∧ j ∉ exc then
            (Fintype.card (GridIdx (side j)) : ℝ)⁻¹ •
              ∑ α' : GridIdx (side j), rieszForce s (X i - planeRotation q hq (gridAngle α') (X j))
          else angAvgForce s q hq (X i) (X j))) ≤
      Cb * gridDist q hq (X i) (X j) ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s) - 1) *
          (anorm ρ 0 (y i) + anorm ρ 0 (y j)) +
        Cb * u' ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) *
          (3 * q * 2 ^ q * Real.exp (-(cb * m' * u' / 2))) := by
  have ha : 0 ≤ ((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s :=
    add_nonneg (by positivity) (le_max_right _ _)
  have hb : u ≤ gridDist q hq (X i) (X j) := hsepA i j hij
  have hb0 : 0 < gridDist q hq (X i) (X j) := lt_of_lt_of_le hu0 hb
  have hcm : 0 ≤ cb * (m' : ℝ) := by positivity
  have h1 : 1 ≤ cb * m' * gridDist q hq (X i) (X j) := hu1.trans (mul_le_mul_of_nonneg_left hb hcm)
  have hdiff : ∀ l, |(side i l : ℝ) - side j l| ≤ cb * m' * gridDist q hq (X i) (X j) / 2 :=
    side_diff_le side m spec exc hord hdev hdevE hcm hE hSp i j (hsepA' i j hij) (hsepA'' i j hij) hb0.le
  obtain ⟨hT, hQ⟩ := hbetween (X i) (hX i).1 (X j) (hX j).1 (hX i).2 (hX j).2 hb0 (side i) (side j) m' ρ
    (hsideL i) (hsideL j) h1 hdiff hρ0 hρ1
  have hyx : Cx * (anorm ρ 0 (y i) + anorm ρ 0 (y j)) ≤ gridDist q hq (X i) (X j) :=
    calc Cx * (anorm ρ 0 (y i) + anorm ρ 0 (y j)) ≤ Cx * (t + t) :=
          mul_le_mul_of_nonneg_left (add_le_add (hY0 i) (hY0 j)) hCx.le
      _ ≤ u := htx
      _ ≤ _ := hb
  refine add_le_add (hT (y i) (y j) hyx) ?_
  by_cases hord2 : i ∉ exc ∧ j ∉ exc
  · rw [ite_eq_left hord2, Qf_ordinary_eq hq s (hS j) (fun l => by rw [hord i hord2.1, hord j hord2.2]), anorm_zero]
    have := Real.rpow_pos_of_pos hu'0 (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s))
    positivity
  · rw [ite_eq_right hord2]
    have hexc : i ∈ exc ∨ j ∈ exc := by
      by_contra hh; push Not at hh; exact hord2 hh
    exact hQ.trans (quad_numeric q hCb.le hcm ha hu'0 (hsepA' i j hij hexc) hr0)

/-- The within-grid parts, summed. -/
theorem within_part (hq : 2 * q ≤ d) (s : ℝ) {K : Set (Pos d)} {δ : ℝ} {Cwg εwg : ℝ} (hCwg : 0 ≤ Cwg)
    (hwithin : ∀ (S : Fin q → ℕ) (M : ℕ), (∀ l, 0 < S l) → (∀ l, S l ≤ M) →
      ∀ X ∈ K, (∀ l, δ ≤ planeRadius q hq l X) → ∀ ρ : ℝ, 0 ≤ ρ → ∀ y : GridIdx S → Pos d,
      anorm ρ 1 y ≤ εwg →
      anorm ρ 0 (fun γ => ∑ β ∈ nzIdx S,
          (rieszForce s (X + y γ - planeRotation q hq (gridAngle β) (X + y (γ + β))) -
            rieszForce s (X - planeRotation q hq (gridAngle β) X))) ≤
        Cwg * (1 + Real.log M) * (M : ℝ) ^ (s + max ((q : ℝ) - s) 0) * anorm ρ 2 y)
    {n : ℕ} (side : Fin n → Fin q → ℕ) (hS : ∀ i l, 0 < side i l) (N m : ℕ) (hm : 1 ≤ m) (hn : 0 < n)
    (hside : ∀ i l, side i l ≤ 2 * m) (hN : (n : ℝ) * (m : ℝ) ^ q / 4 ^ q ≤ N)
    (X : Fin n → Pos d) (hX : ∀ i, X i ∈ K ∧ ∀ l, δ ≤ planeRadius q hq l (X i))
    (y : (i : Fin n) → GridIdx (side i) → Pos d) (ρ : ℝ) (hρ : 0 ≤ ρ) (hy : ∀ i, anorm ρ 1 (y i) ≤ εwg) :
    ∑ i, (N : ℝ)⁻¹ * anorm ρ 0 (Wf hq s (X i) (y i)) ≤
      Cwg * 2 * 8 ^ q * 2 ^ max (s - q) 0 * ((1 + Real.log m) * (m : ℝ) ^ max (s - q) 0 / n) *
        ∑ i, anorm ρ 2 (y i) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : anorm ρ 0 (Wf hq s (X i) (y i)) ≤
      Cwg * (1 + Real.log ((2 * m : ℕ) : ℝ)) * ((2 * m : ℕ) : ℝ) ^ (s + max ((q : ℝ) - s) 0) *
        anorm ρ 2 (y i) :=
    hwithin (side i) (2 * m) (hS i) (hside i) (X i) (hX i).1 (hX i).2 ρ hρ (y i) (hy i)
  push_cast at h
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hnum := within_numeric_le (s := s) q hCwg hm1 hnr hN
  have hN0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  have hA2 := anorm_nonneg ρ 2 (y i)
  calc (N : ℝ)⁻¹ * anorm ρ 0 (Wf hq s (X i) (y i))
      ≤ (N : ℝ)⁻¹ * (Cwg * (1 + Real.log (2 * m)) * (2 * m) ^ (s + max ((q : ℝ) - s) 0) * anorm ρ 2 (y i)) :=
        mul_le_mul_of_nonneg_left h hN0
    _ = (N : ℝ)⁻¹ * (Cwg * (1 + Real.log (2 * m)) * (2 * m) ^ (s + max ((q : ℝ) - s) 0)) * anorm ρ 2 (y i) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hnum hA2

/-- **The fixed-`N` estimate.** -/
theorem fb_fixed (hq : 2 * q ≤ d) (s : ℝ) {K : Set (Pos d)} {δ : ℝ} {Cwg εwg Cb cb Cx : ℝ} (hCwg : 0 ≤ Cwg)
    (hCb : 0 < Cb) (hcb : 0 < cb) (hCx : 0 < Cx)
    (hwithin : ∀ (S : Fin q → ℕ) (M : ℕ), (∀ l, 0 < S l) → (∀ l, S l ≤ M) →
      ∀ X ∈ K, (∀ l, δ ≤ planeRadius q hq l X) → ∀ ρ : ℝ, 0 ≤ ρ → ∀ y : GridIdx S → Pos d,
      anorm ρ 1 y ≤ εwg →
      anorm ρ 0 (fun γ => ∑ β ∈ nzIdx S,
          (rieszForce s (X + y γ - planeRotation q hq (gridAngle β) (X + y (γ + β))) -
            rieszForce s (X - planeRotation q hq (gridAngle β) X))) ≤
        Cwg * (1 + Real.log M) * (M : ℝ) ^ (s + max ((q : ℝ) - s) 0) * anorm ρ 2 y)
    (hbetween : ∀ X ∈ K, ∀ X' ∈ K, (∀ l, δ ≤ planeRadius q hq l X) → (∀ l, δ ≤ planeRadius q hq l X') →
      0 < gridDist q hq X X' →
      ∀ (sideI sideJ : Fin q → ℕ) (m : ℕ) (ρ : ℝ), (∀ l, m ≤ sideI l) → (∀ l, m ≤ sideJ l) →
      1 ≤ cb * m * gridDist q hq X X' →
      (∀ l, |(sideI l : ℝ) - sideJ l| ≤ cb * m * gridDist q hq X X' / 2) → 0 ≤ ρ → ρ ≤ 1 →
      (∀ (yI : GridIdx sideI → Pos d) (yJ : GridIdx sideJ → Pos d),
        Cx * (anorm ρ 0 yI + anorm ρ 0 yJ) ≤ gridDist q hq X X' →
        anorm ρ 0 (fun α : GridIdx sideI => (Fintype.card (GridIdx sideJ) : ℝ)⁻¹ •
          ∑ α' : GridIdx sideJ,
            (rieszForce s (X + yI α - planeRotation q hq (gridAngle α' - gridAngle α) (X' + yJ α')) -
              rieszForce s (X - planeRotation q hq (gridAngle α' - gridAngle α) X'))) ≤
          Cb * gridDist q hq X X' ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s) - 1) *
            (anorm ρ 0 yI + anorm ρ 0 yJ)) ∧
      anorm ρ 0 (fun α : GridIdx sideI => (Fintype.card (GridIdx sideJ) : ℝ)⁻¹ •
          ∑ α' : GridIdx sideJ, rieszForce s (X - planeRotation q hq (gridAngle α' - gridAngle α) X') -
          angAvgForce s q hq X X') ≤
        Cb * gridDist q hq X X' ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) *
          ((1 + 2 * Real.exp (-(cb * m * gridDist q hq X X' / 2)) /
              (1 - Real.exp (-(cb * m * gridDist q hq X X' / 2)))) ^ q - 1))
    {n : ℕ} (side : Fin n → Fin q → ℕ) (hS : ∀ i l, 0 < side i l) (N : ℕ)
    (hsum : (∑ i, ∏ l, side i l) = N) (hn : 0 < n) (m m' : ℕ) (hm2 : 2 ≤ m)
    (hm'lo : (m : ℝ) / 4 ≤ m') (hm'hi : (m' : ℝ) ≤ m / 2)
    (spec exc : Finset (Fin n)) (hord : ∀ i, i ∉ exc → ∀ l, side i l = m)
    {dev devE : ℝ} (hdev : ∀ i l, |(side i l : ℝ) - m| ≤ dev)
    (hdevE : ∀ i, i ∉ spec → ∀ l, |(side i l : ℝ) - m| ≤ devE) (hdev4 : dev ≤ m / 4)
    (X : Fin n → Pos d) (hX : ∀ i, X i ∈ K ∧ ∀ l, δ ≤ planeRadius q hq l (X i))
    (y : (i : Fin n) → GridIdx (side i) → Pos d) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {u u' u'' t : ℝ} (hu0 : 0 < u) (hu'0 : 0 < u')
    (hsepA : ∀ i j, i ≠ j → u ≤ gridDist q hq (X i) (X j))
    (hsepA' : ∀ i j, i ≠ j → (i ∈ exc ∨ j ∈ exc) → u' ≤ gridDist q hq (X i) (X j))
    (hsepA'' : ∀ i j, i ≠ j → (i ∈ spec ∨ j ∈ spec) → u'' ≤ gridDist q hq (X i) (X j))
    (hu1 : 1 ≤ cb * m' * u) (hE : 2 * devE ≤ cb * m' * u' / 2) (hSp : 2 * dev ≤ cb * m' * u'' / 2)
    (hY1 : ∑ i, anorm ρ 1 (y i) ≤ t) (ht : t ≤ εwg) (htx : Cx * (t + t) ≤ u)
    (hr0 : Real.exp (-(cb * m' * u' / 2)) ≤ 1 / 4) :
    ∑ i, anorm ρ 0 (fun α : GridIdx (side i) => planeRotation q hq (-gridAngle α)
        ((N : ℝ)⁻¹ • ∑ b ∈ (Finset.univ : Finset (Σ j, GridIdx (side j))).erase ⟨i, α⟩,
          rieszForce s (planeRotation q hq (gridAngle α) (X i + y i α) -
            planeRotation q hq (gridAngle b.2) (X b.1 + y b.1 b.2))) -
      (selfForce s q hq N (side i) (X i) + ∑ j ∈ Finset.univ.erase i, gridWeight N side j •
        (if i ∉ exc ∧ j ∉ exc then
            (Fintype.card (GridIdx (side j)) : ℝ)⁻¹ •
              ∑ α' : GridIdx (side j), rieszForce s (X i - planeRotation q hq (gridAngle α') (X j))
          else angAvgForce s q hq (X i) (X j)))) ≤
      2 * 8 ^ q * Cb * (1 + ⨆ i, (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
          gridDist q hq (X i) (X j) ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s) - 1)) *
          ∑ i, anorm ρ 0 (y i) +
        Cwg * 2 * 8 ^ q * 2 ^ max (s - q) 0 * ((1 + Real.log m) * (m : ℝ) ^ max (s - q) 0 / n) *
          ∑ i, anorm ρ 2 (y i) +
        n * 8 ^ q * (Cb * u' ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) *
          (3 * q * 2 ^ q * Real.exp (-(cb * m' * u' / 2)))) := by
  have hm2r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hm0 : (0 : ℝ) < m := by linarith
  have hng : (0 : ℝ) < n := by exact_mod_cast hn
  have hsideU : ∀ i l, side i l ≤ 2 * m := fun i l => by
    have := (abs_le.1 (hdev i l)).2
    have h : (side i l : ℝ) ≤ 2 * m := by linarith
    exact_mod_cast h
  have hsideL : ∀ i l, m' ≤ side i l := fun i l => by
    have := (abs_le.1 (hdev i l)).1
    have h : (m' : ℝ) ≤ side i l := by linarith
    exact_mod_cast h
  have hcard : ∀ j, (Fintype.card (GridIdx (side j)) : ℝ) = ∏ l, (side j l : ℝ) := fun j => by
    rw [Fintype.card_pi]; push_cast; simp only [Fintype.card_fin]
  have hNr : (N : ℝ) = ∑ i, ∏ l, (side i l : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) hsum
    push_cast at h
    exact h.symm
  have hm4 : (0 : ℝ) ≤ m / 4 := by positivity
  have hNlo : (n : ℝ) * (m : ℝ) ^ q / 4 ^ q ≤ N := by
    rw [hNr]
    calc (n : ℝ) * (m : ℝ) ^ q / 4 ^ q = ∑ _i : Fin n, ∏ _l : Fin q, ((m : ℝ) / 4) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, div_pow]; ring
      _ ≤ ∑ i, ∏ l, (side i l : ℝ) := by
          refine Finset.sum_le_sum fun i _ => Finset.prod_le_prod₀ (fun _ _ => hm4) fun l _ => ?_
          have : ((m' : ℕ) : ℝ) ≤ side i l := by exact_mod_cast hsideL i l
          linarith
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNlo
  have hω0 : ∀ j, 0 ≤ gridWeight N side j := gridWeight_nonneg N side
  have hω : ∀ j, gridWeight N side j ≤ 8 ^ q / n := fun j => by
    unfold gridWeight
    rw [div_le_div_iff₀ hN0 hng]
    have hc : (Fintype.card (GridIdx (side j)) : ℝ) ≤ (2 * m) ^ q := by
      rw [hcard j]
      calc ∏ l, (side j l : ℝ) ≤ ∏ _l : Fin q, (2 * (m : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun l _ => by exact_mod_cast hsideU j l
        _ = (2 * m) ^ q := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hN' : (n : ℝ) * m ^ q ≤ 4 ^ q * N := by
      rw [div_le_iff₀ (by positivity)] at hNlo; linarith
    have h8 : (8 : ℝ) ^ q = 2 ^ q * 4 ^ q := by rw [← mul_pow]; norm_num
    calc (Fintype.card (GridIdx (side j)) : ℝ) * n ≤ (2 * m) ^ q * n :=
          mul_le_mul_of_nonneg_right hc hng.le
      _ = 2 ^ q * (n * m ^ q) := by rw [mul_pow]; ring
      _ ≤ 2 ^ q * (4 ^ q * N) := mul_le_mul_of_nonneg_left hN' (by positivity)
      _ = 8 ^ q * N := by rw [h8]; ring
  have hY1i : ∀ i, anorm ρ 1 (y i) ≤ t := fun i =>
    (Finset.single_le_sum (fun i _ => anorm_nonneg ρ 1 (y i)) (Finset.mem_univ i)).trans hY1
  have hY0i : ∀ i, anorm ρ 0 (y i) ≤ t := fun i => (anorm_mono ρ (Nat.zero_le 1) (y i)).trans (hY1i i)
  have hWp := within_part hq s hCwg hwithin side hS N m (by omega) hn hsideU hNlo X hX y ρ hρ0
    (fun i => (hY1i i).trans ht)
  set a : ℝ := ((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s with ha
  set e : ℝ := Cb * u' ^ (-a) * (3 * q * 2 ^ q * Real.exp (-(cb * m' * u' / 2))) with he
  have he0 : 0 ≤ e := by
    have := Real.rpow_pos_of_pos hu'0 (-a)
    positivity
  set Fij : Fin n → Fin n → Pos d := fun i j =>
    if i ∉ exc ∧ j ∉ exc then
      (Fintype.card (GridIdx (side j)) : ℝ)⁻¹ •
        ∑ α' : GridIdx (side j), rieszForce s (X i - planeRotation q hq (gridAngle α') (X j))
    else angAvgForce s q hq (X i) (X j) with hFij
  set g : Fin n → Fin n → ℝ := fun i j => gridDist q hq (X i) (X j) ^ (-a - 1) with hg
  have hP : ∀ i, ∀ j ∈ Finset.univ.erase i,
      gridWeight N side j * (anorm ρ 0 (Tf hq s (X i) (X j) (y i) (y j)) +
        anorm ρ 0 (Qf hq s (SI := side i) (side j) (X i) (X j) (Fij i j))) ≤
      gridWeight N side j * (Cb * g i j * (anorm ρ 0 (y i) + anorm ρ 0 (y j))) +
        gridWeight N side j * e := fun i j hj => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (pair_step hq s hCb hcb hCx hbetween side hS m m' spec exc hord hdev hdevE
      hsideL X hX y ρ hρ0 hρ1 hu0 hu'0 hsepA hsepA' hsepA'' hu1 hE hSp hY0i htx hr0 i j
      (Finset.ne_of_mem_erase hj).symm) (hω0 j)
  have hL := lambda_sum_le g (fun i j => by simp only [hg]; rw [gridDist_symm])
    (fun i j => Real.rpow_nonneg (gridDist_nonneg q hq _ _) _) (fun j => gridWeight N side j)
    (fun i => anorm ρ 0 (y i)) (fun i => anorm_nonneg ρ 0 (y i)) hCb.le (by positivity) hω
  have hPS := pair_sum_le (fun j => gridWeight N side j) (fun _ _ => e) (by positivity) he0 hω hω0
    (fun _ _ => le_rfl)
  have hsum2 : ∑ i, ∑ j ∈ Finset.univ.erase i, gridWeight N side j *
        (anorm ρ 0 (Tf hq s (X i) (X j) (y i) (y j)) +
          anorm ρ 0 (Qf hq s (SI := side i) (side j) (X i) (X j) (Fij i j))) ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i, gridWeight N side j * (Cb * g i j * (anorm ρ 0 (y i) + anorm ρ 0 (y j))) +
        ∑ i, ∑ j ∈ Finset.univ.erase i, gridWeight N side j * e := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j hj => hP i j hj
  have hmain := wdot_sum_le hq s side hS N X y Fij ρ
  simp only [hg] at hL
  linarith

end KineticRiesz.Impl.LaneA.ThClassFb
