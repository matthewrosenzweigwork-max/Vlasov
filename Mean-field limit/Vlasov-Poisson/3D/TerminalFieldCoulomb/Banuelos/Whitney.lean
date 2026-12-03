import Mathlib

/-!
# Whitney (dyadic) decomposition of an open set (geometric core of `b_cz_decomposition`)

Source: the Whitney-cube property used in the proof of Bañuelos Thm 7.2 (p.120, "by the proof of
Corollary 5.10": `diam Q_k ≈ dist(Q_k, F)`), recorded as SOURCE_GAP because it is a property of the
proof, not of the stated corollary. This file proves that property outright.

For `Ω ⊆ ℝⁿ` open with `Ωᶜ ≠ ∅` (`ℝⁿ` carries the sup metric, `Fin n → ℝ`), there is a countable
family `𝒬` of half-open dyadic cubes `Q` of side `2^j` such that
* `⋃ 𝒬 = Ω`, and distinct members are disjoint (so interiors are disjoint);
* `diam Q ≤ 2^j ≤ dist(y, Ωᶜ) < 4·2^j` for every `y ∈ Q`, i.e. `diam Q ≤ dist(Q,Ωᶜ) ≤ 4 diam Q`-type
  Whitney comparability (constants for the sup metric; a Euclidean norm changes them by `√n`).

This is NOT the full Calderón–Zygmund decomposition (no maximal function, no weak (1,1) bound,
no averages); see the handback for what remains.
-/

namespace TerminalFieldCoulomb.Banuelos

open Set Metric

variable {n : ℕ}

/-- Half-open dyadic cube of side `2^j` and integer index `k`. -/
def dyadicCube (j : ℤ) (k : Fin n → ℤ) : Set (Fin n → ℝ) := {y | ∀ i, ⌊y i / (2:ℝ) ^ j⌋ = k i}

/-- The dyadic cube of side `2^j` containing `x`. -/
def cubeAt (j : ℤ) (x : Fin n → ℝ) : Set (Fin n → ℝ) := dyadicCube j (fun i => ⌊x i / (2:ℝ) ^ j⌋)

theorem mem_cubeAt_self (j : ℤ) (x : Fin n → ℝ) : x ∈ cubeAt j x := fun _ => rfl

theorem cubeAt_eq_of_mem {j : ℤ} {x y : Fin n → ℝ} (h : y ∈ cubeAt j x) : cubeAt j y = cubeAt j x := by
  have h' : ∀ i, ⌊y i / (2:ℝ) ^ j⌋ = ⌊x i / (2:ℝ) ^ j⌋ := h
  ext z
  simp only [cubeAt, dyadicCube, mem_setOf_eq, h']

theorem floor_div_pow_eq {a b : ℝ} (m : ℕ) (h : ⌊a⌋ = ⌊b⌋) : ⌊a / (2:ℝ) ^ m⌋ = ⌊b / (2:ℝ) ^ m⌋ := by
  have e : ∀ c : ℝ, ⌊c / (2:ℝ) ^ m⌋ = ⌊c⌋ / ((2 ^ m : ℕ) : ℤ) := by
    intro c
    have := Int.floor_div_natCast c (2 ^ m)
    simpa using this
  rw [e, e, h]

/-- Dyadic cubes are nested: a smaller cube through `y` lies in the larger cube through `y`. -/
theorem cubeAt_mono {j j' : ℤ} (hjj : j' ≤ j) (y : Fin n → ℝ) : cubeAt j' y ⊆ cubeAt j y := by
  intro z hz
  have hz' : ∀ i, ⌊z i / (2:ℝ) ^ j'⌋ = ⌊y i / (2:ℝ) ^ j'⌋ := hz
  intro i
  obtain ⟨m, hm⟩ : ∃ m : ℕ, j = j' + m := ⟨(j - j').toNat, by omega⟩
  have e : ∀ c : ℝ, c / (2:ℝ) ^ j = (c / (2:ℝ) ^ j') / (2:ℝ) ^ m := by
    intro c
    rw [hm, zpow_add₀ (by norm_num), zpow_natCast]; field_simp
  show ⌊z i / (2:ℝ) ^ j⌋ = ⌊y i / (2:ℝ) ^ j⌋
  rw [e, e]
  exact floor_div_pow_eq m (hz' i)

theorem dist_lt_of_mem_cubeAt {j : ℤ} {x y z : Fin n → ℝ} (hy : y ∈ cubeAt j x) (hz : z ∈ cubeAt j x) :
    dist y z < (2:ℝ) ^ j := by
  have hy' : ∀ i, ⌊y i / (2:ℝ) ^ j⌋ = ⌊x i / (2:ℝ) ^ j⌋ := hy
  have hz' : ∀ i, ⌊z i / (2:ℝ) ^ j⌋ = ⌊x i / (2:ℝ) ^ j⌋ := hz
  have hpos : (0:ℝ) < (2:ℝ) ^ j := zpow_pos (by norm_num) _
  rw [dist_pi_lt_iff hpos]
  intro i
  have := Int.abs_sub_lt_one_of_floor_eq_floor ((hy' i).trans (hz' i).symm)
  rw [← sub_div, abs_div, abs_of_pos hpos, div_lt_one hpos] at this
  rw [Real.dist_eq]
  exact this

/-- Admissible cube: `diam Q ≤ dist(Q, Ωᶜ)` (in the sup metric `diam Q = 2^j`). -/
def AdmAt (Ω : Set (Fin n → ℝ)) (j : ℤ) (x : Fin n → ℝ) : Prop :=
  ∀ y ∈ cubeAt j x, (2:ℝ) ^ j ≤ infDist y Ωᶜ

variable {Ω : Set (Fin n → ℝ)}

theorem AdmAt.mono {j j' : ℤ} {x : Fin n → ℝ} (h : AdmAt Ω j x) (hjj : j' ≤ j) (y : Fin n → ℝ)
    (hy : y ∈ cubeAt j x) : AdmAt Ω j' y := by
  intro z hz
  have : z ∈ cubeAt j x := by
    rw [← cubeAt_eq_of_mem hy]; exact cubeAt_mono hjj y hz
  exact (zpow_le_zpow_right₀ (by norm_num) hjj).trans (h z this)

theorem AdmAt.congr {j : ℤ} {x y : Fin n → ℝ} (h : AdmAt Ω j y) (hxy : cubeAt j x = cubeAt j y) :
    AdmAt Ω j x := by
  intro z hz; rw [hxy] at hz; exact h z hz

theorem exists_adm (hΩ : IsOpen Ω) (hne : Ωᶜ.Nonempty) {x : Fin n → ℝ} (hx : x ∈ Ω) :
    ∃ j, AdmAt Ω j x := by
  have hd : 0 < infDist x Ωᶜ := (hΩ.isClosed_compl.notMem_iff_infDist_pos hne).1 (by simpa using hx)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (half_pos hd) (by norm_num : (1/2 : ℝ) < 1)
  refine ⟨-(m : ℤ), fun y hy => ?_⟩
  have h2 : (2:ℝ) ^ (-(m:ℤ)) = (1/2) ^ m := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  have hxy : dist x y < (2:ℝ) ^ (-(m:ℤ)) := by
    rw [dist_comm]; exact dist_lt_of_mem_cubeAt hy (mem_cubeAt_self _ _)
  have := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := Ωᶜ)
  rw [h2] at hxy ⊢
  linarith

/-- Two maximal admissible cubes through a common point have comparable levels. -/
theorem level_le_of_mem {j j' : ℤ} {x x' y : Fin n → ℝ} (hadm : AdmAt Ω j x)
    (hnot' : ¬ AdmAt Ω (j' + 1) x') (hy : y ∈ cubeAt j x) (hy' : y ∈ cubeAt j' x') : j ≤ j' := by
  by_contra hcon
  push_neg at hcon
  have h1 : AdmAt Ω (j' + 1) y := hadm.mono (by omega) y hy
  apply hnot'
  have hx' : x' ∈ cubeAt (j' + 1) y := by
    have : x' ∈ cubeAt j' y := by rw [cubeAt_eq_of_mem hy']; exact mem_cubeAt_self _ _
    exact cubeAt_mono (by omega) y this
  exact h1.congr (cubeAt_eq_of_mem hx')

/-- **Whitney decomposition** of an open `Ω ≠ univ` into maximal dyadic cubes. -/
theorem whitney_decomposition (hΩ : IsOpen Ω) (hne : Ωᶜ.Nonempty) :
    ∃ 𝒬 : Set (Set (Fin n → ℝ)), 𝒬.Countable ∧ ⋃₀ 𝒬 = Ω ∧ 𝒬.PairwiseDisjoint id ∧
      ∀ Q ∈ 𝒬, ∃ j : ℤ, (∃ k, Q = dyadicCube j k) ∧ (∀ y ∈ Q, ∀ z ∈ Q, dist y z < (2:ℝ) ^ j) ∧
        ∀ y ∈ Q, (2:ℝ) ^ j ≤ infDist y Ωᶜ ∧ infDist y Ωᶜ < 4 * (2:ℝ) ^ j := by
  classical
  let 𝒬 : Set (Set (Fin n → ℝ)) := {Q | ∃ j x, Q = cubeAt j x ∧ AdmAt Ω j x ∧ ¬ AdmAt Ω (j + 1) x}
  have hbd : ∀ x : Fin n → ℝ, ∃ B : ℤ, ∀ j, AdmAt Ω j x → j ≤ B := by
    intro x
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (infDist x Ωᶜ) (by norm_num : (1:ℝ) < 2)
    refine ⟨N, fun j hj => ?_⟩
    have h1 := hj x (mem_cubeAt_self j x)
    by_contra hcon
    push_neg at hcon
    have : (2:ℝ) ^ (N:ℤ) < 2 ^ j := zpow_lt_zpow_right₀ (by norm_num) hcon
    rw [zpow_natCast] at this
    linarith
  have key : ∀ x ∈ Ω, ∃ j, AdmAt Ω j x ∧ ¬ AdmAt Ω (j + 1) x := by
    intro x hx
    obtain ⟨B, hB⟩ := hbd x
    obtain ⟨j, hj, hmax⟩ := Int.exists_greatest_of_bdd ⟨B, hB⟩ (exists_adm hΩ hne hx)
    exact ⟨j, hj, fun h => by have := hmax _ h; omega⟩
  refine ⟨𝒬, ?_, ?_, ?_, ?_⟩
  · refine (countable_range (fun p : ℤ × (Fin n → ℤ) => dyadicCube p.1 p.2)).mono ?_
    rintro Q ⟨j, x, rfl, -, -⟩
    exact ⟨(j, fun i => ⌊x i / (2:ℝ) ^ j⌋), rfl⟩
  · ext y
    constructor
    · rintro ⟨Q, ⟨j, x, rfl, hadm, -⟩, hy⟩
      by_contra hyΩ
      have h1 := hadm y hy
      rw [infDist_zero_of_mem (show y ∈ Ωᶜ from hyΩ)] at h1
      exact absurd h1 (not_le.2 (zpow_pos (by norm_num) _))
    · intro hy
      obtain ⟨j, hj, hnot⟩ := key y hy
      exact ⟨cubeAt j y, ⟨j, y, rfl, hj, hnot⟩, mem_cubeAt_self j y⟩
  · intro Q hQ Q' hQ' hQQ'
    obtain ⟨j, x, rfl, hadm, hnot⟩ := hQ
    obtain ⟨j', x', rfl, hadm', hnot'⟩ := hQ'
    rw [Function.onFun, Set.disjoint_left]
    intro y hy hy'
    apply hQQ'
    have e1 := level_le_of_mem hadm hnot' hy hy'
    have e2 := level_le_of_mem hadm' hnot hy' hy
    have : j = j' := le_antisymm e1 e2
    subst this
    show cubeAt j x = cubeAt j x'
    rw [← cubeAt_eq_of_mem hy, ← cubeAt_eq_of_mem hy']
  · rintro Q ⟨j, x, rfl, hadm, hnot⟩
    refine ⟨j, ⟨_, rfl⟩, fun y hy z hz => dist_lt_of_mem_cubeAt hy hz, fun y hy => ⟨hadm y hy, ?_⟩⟩
    unfold AdmAt at hnot
    push_neg at hnot
    obtain ⟨y', hy', hlt⟩ := hnot
    have hyy : y ∈ cubeAt (j + 1) x := cubeAt_mono (show j ≤ j + 1 by omega) x hy
    have hd := dist_lt_of_mem_cubeAt hyy hy'
    have := Metric.infDist_le_infDist_add_dist (x := y) (y := y') (s := Ωᶜ)
    have h4 : (4:ℝ) * 2 ^ j = 2 ^ (j + 1) + 2 ^ (j + 1) := by
      rw [zpow_add_one₀ (by norm_num)]; ring
    linarith

end TerminalFieldCoulomb.Banuelos
