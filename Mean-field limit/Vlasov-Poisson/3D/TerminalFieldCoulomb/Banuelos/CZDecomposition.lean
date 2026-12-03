import Mathlib
import TerminalFieldCoulomb.Banuelos.Whitney
import TerminalFieldCoulomb.Banuelos.MaximalFunction
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
/-!
# Calderón–Zygmund decomposition on `ℝⁿ` (supporting estimate `b_cz_decomposition`)

Combines the Hardy–Littlewood maximal function (`MaximalFunction`, weak `(1,1)` by Vitali,
Lebesgue differentiation) with the Whitney decomposition (`Whitney`, sup metric).  Main export:
`cz_decomposition` (`Ω = {Mf > α}` open, `Ωᶜ` closed, `|f| ≤ α` a.e. on `Ωᶜ`,
`m(Ω) ≤ 4ⁿ α⁻¹ ‖f‖₁`, Whitney dyadic cubes `Q_k` with cube averages `≤ 10ⁿ α`, good part `g`
(cube averages on `Ω`, `f` on `Ωᶜ`) with `‖g‖_∞ ≤ 10ⁿ α`, `‖g‖₁ ≤ ‖f‖₁`,
`‖g‖₂² ≤ 10ⁿ α ‖f‖₁`, bad part `b = f - g` with `∫_{Q_k} b = 0`, `‖b‖₁ ≤ 2‖f‖₁`).
Constants are for the sup-norm cubes of `Fin n → ℝ`; a Euclidean transfer changes them by `√n`.
-/

namespace TerminalFieldCoulomb.Banuelos
variable {n : ℕ}

theorem dyadicCube_eq_pi (j : ℤ) (k : Fin n → ℤ) :
    dyadicCube j k = Set.pi univ (fun i => Ico ((k i : ℝ) * 2 ^ j) (((k i : ℝ) + 1) * 2 ^ j)) := by
  have hpos : (0:ℝ) < 2 ^ j := zpow_pos (by norm_num) _
  ext y
  simp only [dyadicCube, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico]
  refine forall_congr' fun i => ?_
  rw [Int.floor_eq_iff, ← mul_le_mul_iff_of_pos_right hpos, ← mul_lt_mul_iff_of_pos_right hpos]
  rw [div_mul_cancel₀ _ hpos.ne']

theorem measurableSet_dyadicCube (j : ℤ) (k : Fin n → ℤ) : MeasurableSet (dyadicCube j k) := by
  rw [dyadicCube_eq_pi]
  exact MeasurableSet.univ_pi fun i => measurableSet_Ico

theorem volume_dyadicCube (j : ℤ) (k : Fin n → ℤ) :
    volume (dyadicCube j k) = ENNReal.ofReal (2 ^ j) ^ n := by
  rw [dyadicCube_eq_pi, volume_pi_pi]
  simp only [Real.volume_Ico]
  have : ∀ i : Fin n, ((k i : ℝ) + 1) * 2 ^ j - (k i : ℝ) * 2 ^ j = 2 ^ j := fun i => by ring
  simp [this]


theorem dyadicCube_nonempty (j : ℤ) (k : Fin n → ℤ) : (dyadicCube j k).Nonempty := by
  rw [dyadicCube_eq_pi]
  have hpos : (0:ℝ) < 2 ^ j := zpow_pos (by norm_num) _
  refine ⟨fun i => (k i : ℝ) * 2 ^ j, ?_⟩
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico]
  intro i
  exact ⟨le_rfl, by nlinarith⟩

theorem dyadicCube_subset_closedBall {Ω : Set (Fin n → ℝ)} (hne : Ωᶜ.Nonempty) (j : ℤ) (k : Fin n → ℤ)
    (hW : ∀ y ∈ dyadicCube j k, infDist y Ωᶜ < 4 * (2:ℝ) ^ j) :
    ∃ z ∈ Ωᶜ, dyadicCube j k ⊆ closedBall z (5 * (2:ℝ) ^ j) := by
  obtain ⟨y, hy⟩ := dyadicCube_nonempty j k
  obtain ⟨z, hz, hyz⟩ := (Metric.infDist_lt_iff hne).1 (hW y hy)
  refine ⟨z, hz, fun y' hy' => ?_⟩
  have hc : cubeAt j y = dyadicCube j k := by
    ext w; simp only [cubeAt, dyadicCube, Set.mem_setOf_eq]
    exact forall_congr' fun i => by rw [hy i]
  have h1 : dist y' y < (2:ℝ) ^ j := dist_lt_of_mem_cubeAt (x := y) (hc ▸ hy') (hc ▸ hy)
  rw [mem_closedBall]
  calc dist y' z ≤ dist y' y + dist y z := dist_triangle _ _ _
    _ ≤ 5 * (2:ℝ) ^ j := by linarith

theorem lintegral_dyadicCube_le {Ω : Set (Fin n → ℝ)} (hne : Ωᶜ.Nonempty) (j : ℤ) (k : Fin n → ℤ)
    (hW : ∀ y ∈ dyadicCube j k, infDist y Ωᶜ < 4 * (2:ℝ) ^ j) (u : (Fin n → ℝ) → ℝ≥0∞) {α : ℝ≥0∞}
    (hmax : ∀ z ∈ Ωᶜ, maxFn volume u z ≤ α) :
    ∫⁻ y in dyadicCube j k, u y ≤ α * (10 ^ n * volume (dyadicCube j k)) := by
  obtain ⟨z, hz, hsub⟩ := dyadicCube_subset_closedBall hne j k hW
  have hpos : (0:ℝ) < 2 ^ j := zpow_pos (by norm_num) _
  have h0 : volume (closedBall z (5 * (2:ℝ) ^ j)) ≠ 0 := (measure_closedBall_pos volume _ (by positivity)).ne'
  have h1 : volume (closedBall z (5 * (2:ℝ) ^ j)) ≠ ∞ := measure_closedBall_lt_top.ne
  have hM' : (volume (closedBall z (5 * (2:ℝ) ^ j)))⁻¹ * ∫⁻ y in closedBall z (5 * (2:ℝ) ^ j), u y ≤ α :=
    (le_iSup₂ (f := fun r (_ : r ∈ Ioi (0:ℝ)) => (volume (closedBall z r))⁻¹ * ∫⁻ y in closedBall z r, u y)
      (5 * (2:ℝ) ^ j) (by simp only [mem_Ioi]; positivity)).trans (hmax z hz)
  have hJ : ∫⁻ y in closedBall z (5 * (2:ℝ) ^ j), u y ≤ α * volume (closedBall z (5 * (2:ℝ) ^ j)) := by
    calc ∫⁻ y in closedBall z (5 * (2:ℝ) ^ j), u y
        = volume (closedBall z (5 * (2:ℝ) ^ j)) *
          ((volume (closedBall z (5 * (2:ℝ) ^ j)))⁻¹ * ∫⁻ y in closedBall z (5 * (2:ℝ) ^ j), u y) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel h0 h1, one_mul]
      _ ≤ volume (closedBall z (5 * (2:ℝ) ^ j)) * α := by gcongr
      _ = _ := mul_comm _ _
  have hvol : volume (closedBall z (5 * (2:ℝ) ^ j)) = 10 ^ n * volume (dyadicCube j k) := by
    rw [Real.volume_pi_closedBall _ (by positivity), volume_dyadicCube]
    simp only [Fintype.card_fin]
    rw [show 2 * (5 * (2:ℝ) ^ j) = 10 * 2 ^ j by ring, mul_pow,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
    simp [ENNReal.ofReal_pow hpos.le]
  calc ∫⁻ y in dyadicCube j k, u y ≤ ∫⁻ y in closedBall z (5 * (2:ℝ) ^ j), u y := lintegral_mono_set hsub
    _ ≤ _ := hJ.trans (by rw [hvol])


theorem enorm_setAverage_mul_le {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace E] (μ : Measure E) {f : E → F} {s : Set E} (hs : μ s ≠ 0) (hs' : μ s ≠ ∞) :
    ‖⨍ y in s, f y ∂μ‖ₑ * μ s ≤ ∫⁻ y in s, ‖f y‖ₑ ∂μ := by
  rw [setAverage_eq, enorm_smul]
  have h1 : ‖(μ.real s)⁻¹‖ₑ = (μ s)⁻¹ := by
    rw [enorm_inv (by simpa [Measure.real, ENNReal.toReal_eq_zero_iff, hs'] using hs)]
    simp [Measure.real, ← ofReal_norm, ENNReal.ofReal_toReal hs']
  rw [h1, mul_comm _ (μ s), ← mul_assoc, mul_comm (μ s) (μ s)⁻¹, ENNReal.inv_mul_cancel hs hs', one_mul]
  exact enorm_integral_le_lintegral_enorm _

section GoodBad

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

open Classical in
/-- The family member containing `x` (junk value `∅` if none). -/
noncomputable def czCube (𝒬 : Set (Set (Fin n → ℝ))) (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  if h : ∃ Q ∈ 𝒬, x ∈ Q then Classical.choose h else ∅

open Classical in
/-- The good part: averages on the cubes of `𝒬`, `f` elsewhere. -/
noncomputable def czGood (𝒬 : Set (Set (Fin n → ℝ))) (Ω : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → F)
    (x : Fin n → ℝ) : F :=
  if x ∈ Ω then ⨍ y in czCube 𝒬 x, f y else f x

theorem czCube_eq {𝒬 : Set (Set (Fin n → ℝ))} (hdisj : 𝒬.PairwiseDisjoint id) {Q : Set (Fin n → ℝ)}
    (hQ : Q ∈ 𝒬) {x : Fin n → ℝ} (hx : x ∈ Q) : czCube 𝒬 x = Q := by
  have h : ∃ Q ∈ 𝒬, x ∈ Q := ⟨Q, hQ, hx⟩
  rw [czCube, dif_pos h]
  obtain ⟨h1, h2⟩ := Classical.choose_spec h
  by_contra hne
  exact (Set.disjoint_left.1 (hdisj h1 hQ hne)) h2 hx

theorem czGood_of_mem {𝒬 : Set (Set (Fin n → ℝ))} {Ω : Set (Fin n → ℝ)} (hU : ⋃₀ 𝒬 = Ω)
    (hdisj : 𝒬.PairwiseDisjoint id) (f : (Fin n → ℝ) → F) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ 𝒬)
    {x : Fin n → ℝ} (hx : x ∈ Q) : czGood 𝒬 Ω f x = ⨍ y in Q, f y := by
  have : x ∈ Ω := hU ▸ ⟨Q, hQ, hx⟩
  rw [czGood, if_pos this, czCube_eq hdisj hQ hx]

theorem czGood_of_notMem {𝒬 : Set (Set (Fin n → ℝ))} {Ω : Set (Fin n → ℝ)} (f : (Fin n → ℝ) → F)
    {x : Fin n → ℝ} (hx : x ∉ Ω) : czGood 𝒬 Ω f x = f x := by
  rw [czGood, if_neg hx]

end GoodBad

section GoodBad2

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem volume_cube_ne {Q : Set (Fin n → ℝ)} (hQ : ∃ j k, Q = dyadicCube j k) :
    MeasurableSet Q ∧ volume Q ≠ 0 ∧ volume Q ≠ ∞ := by
  obtain ⟨j, k, rfl⟩ := hQ
  refine ⟨measurableSet_dyadicCube j k, ?_, ?_⟩
  · rw [volume_dyadicCube]
    exact pow_ne_zero _ (by simpa using zpow_pos (by norm_num : (0:ℝ) < 2) j)
  · rw [volume_dyadicCube]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

variable {𝒬 : Set (Set (Fin n → ℝ))} {Ω : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → F}

theorem czGood_integral_zero (hf : Integrable f volume) (hU : ⋃₀ 𝒬 = Ω) (hdisj : 𝒬.PairwiseDisjoint id)
    (hcube : ∀ Q ∈ 𝒬, ∃ j k, Q = dyadicCube j k) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ 𝒬) :
    ∫ y in Q, (f y - czGood 𝒬 Ω f y) = 0 := by
  obtain ⟨hm, h0, h1⟩ := volume_cube_ne (hcube Q hQ)
  have hint : IntegrableOn f Q volume := hf.integrableOn
  have hfin : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact h1.lt_top⟩
  have hcongr : ∫ y in Q, (f y - czGood 𝒬 Ω f y) = ∫ y in Q, (f y - ⨍ z in Q, f z) :=
    setIntegral_congr_fun hm fun x hx => by simp only [czGood_of_mem hU hdisj f hQ hx]
  have hne : (volume.real Q) ≠ 0 := by
    simpa [Measure.real, ENNReal.toReal_eq_zero_iff, h1] using h0
  rw [hcongr, integral_sub hint (integrable_const _), setIntegral_const, setAverage_eq, smul_smul,
    mul_inv_cancel₀ hne, one_smul, sub_self]


theorem czGood_enorm_le (hU : ⋃₀ 𝒬 = Ω) (hdisj : 𝒬.PairwiseDisjoint id)
    (hcube : ∀ Q ∈ 𝒬, ∃ j k, Q = dyadicCube j k) {A c : ℝ≥0∞}
    (havg : ∀ Q ∈ 𝒬, ∫⁻ y in Q, ‖f y‖ₑ ≤ A * (c * volume Q)) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ 𝒬)
    {x : Fin n → ℝ} (hx : x ∈ Q) : ‖czGood 𝒬 Ω f x‖ₑ ≤ A * c := by
  obtain ⟨hm, h0, h1⟩ := volume_cube_ne (hcube Q hQ)
  rw [czGood_of_mem hU hdisj f hQ hx]
  have h := (enorm_setAverage_mul_le volume (f := f) h0 h1).trans (havg Q hQ)
  have e : A * (c * volume Q) = A * c * volume Q := by ring
  rw [e] at h
  exact (ENNReal.mul_le_mul_iff_left h0 h1).1 h

theorem lintegral_czGood_le (hΩ : MeasurableSet Ω) (hcount : 𝒬.Countable) (hU : ⋃₀ 𝒬 = Ω)
    (hdisj : 𝒬.PairwiseDisjoint id) (hcube : ∀ Q ∈ 𝒬, ∃ j k, Q = dyadicCube j k) :
    ∫⁻ x, ‖czGood 𝒬 Ω f x‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ := by
  rw [← lintegral_add_compl _ hΩ, ← lintegral_add_compl (fun x => ‖f x‖ₑ) hΩ]
  have hc : ∫⁻ x in Ωᶜ, ‖czGood 𝒬 Ω f x‖ₑ = ∫⁻ x in Ωᶜ, ‖f x‖ₑ :=
    setLIntegral_congr_fun hΩ.compl fun x hx => by rw [czGood_of_notMem f hx]
  rw [hc]
  refine add_le_add ?_ le_rfl
  have key : ∀ h : (Fin n → ℝ) → ℝ≥0∞, ∫⁻ x in Ω, h x = ∑' Q : 𝒬, ∫⁻ x in (Q : Set (Fin n → ℝ)), h x :=
    fun h => by
      rw [← hU, sUnion_eq_biUnion, lintegral_biUnion hcount
        (fun Q hQ => (volume_cube_ne (hcube Q hQ)).1) hdisj]
  rw [key, key]
  refine ENNReal.tsum_le_tsum fun Q => ?_
  obtain ⟨hm, h0, h1⟩ := volume_cube_ne (hcube Q Q.2)
  calc ∫⁻ x in (Q : Set (Fin n → ℝ)), ‖czGood 𝒬 Ω f x‖ₑ
      = ∫⁻ x in (Q : Set (Fin n → ℝ)), ‖⨍ y in (Q : Set (Fin n → ℝ)), f y‖ₑ :=
        setLIntegral_congr_fun hm fun x hx => by rw [czGood_of_mem hU hdisj f Q.2 hx]
    _ = ‖⨍ y in (Q : Set (Fin n → ℝ)), f y‖ₑ * volume (Q : Set (Fin n → ℝ)) := setLIntegral_const _ _
    _ ≤ _ := enorm_setAverage_mul_le volume h0 h1


theorem czGood_aestronglyMeasurable (hf : AEStronglyMeasurable f volume) (hΩ : MeasurableSet Ω)
    (hcount : 𝒬.Countable) (hU : ⋃₀ 𝒬 = Ω) (hdisj : 𝒬.PairwiseDisjoint id)
    (hcube : ∀ Q ∈ 𝒬, ∃ j k, Q = dyadicCube j k) :
    AEStronglyMeasurable (czGood 𝒬 Ω f) volume := by
  have hunion : (volume : Measure (Fin n → ℝ)) = volume.restrict Ω + volume.restrict Ωᶜ :=
    (Measure.restrict_add_restrict_compl hΩ).symm
  rw [hunion, aestronglyMeasurable_add_measure_iff]
  refine ⟨?_, ?_⟩
  · have h2 : volume.restrict Ω = volume.restrict (⋃ Q : 𝒬, (Q : Set (Fin n → ℝ))) := by
      rw [← sUnion_eq_iUnion, hU]
    haveI := hcount.to_subtype
    rw [h2, aestronglyMeasurable_iUnion_iff]
    rintro ⟨Q, hQ⟩
    refine (aestronglyMeasurable_const (b := ⨍ y in Q, f y)).congr ?_
    refine (ae_restrict_iff' (volume_cube_ne (hcube Q hQ)).1).2 (Eventually.of_forall fun x hx => ?_)
    exact (czGood_of_mem hU hdisj f hQ hx).symm
  · refine (hf.restrict).congr ?_
    refine (ae_restrict_iff' hΩ.compl).2 (Eventually.of_forall fun x hx => ?_)
    exact (czGood_of_notMem f hx).symm


/-- **Calderón–Zygmund decomposition** (supporting estimate `b_cz_decomposition`, Bañuelos Thm 5.7, Cor 5.8,
Cor 5.10 with the Whitney property of the proof), on `ℝⁿ` (sup metric), `n ≥ 1`, for `f ∈ L¹`
with values in a real Banach space and `α > 0`.
`Ω = {M f > α}` (`M` the closed-ball maximal function of `‖f‖`), `F = Ωᶜ`; `𝒬` is the Whitney
family of dyadic cubes of `Ω`; `g` = averages on the cubes, `f` on `F`; `b = f - g`. -/
theorem cz_decomposition (hn : 0 < n) {f : (Fin n → ℝ) → F} (hf : Integrable f volume)
    {α : ℝ} (hα : 0 < α) :
    ∃ (Ω : Set (Fin n → ℝ)) (𝒬 : Set (Set (Fin n → ℝ))) (g b : (Fin n → ℝ) → F),
      IsOpen Ω ∧ Ωᶜ.Nonempty ∧
      (∀ᵐ x, x ∉ Ω → ‖f x‖ₑ ≤ ENNReal.ofReal α) ∧
      volume Ω ≤ 4 ^ n * (ENNReal.ofReal α)⁻¹ * ∫⁻ y, ‖f y‖ₑ ∧
      𝒬.Countable ∧ ⋃₀ 𝒬 = Ω ∧ 𝒬.PairwiseDisjoint id ∧
      (∀ Q ∈ 𝒬, ∃ (j : ℤ) (k : Fin n → ℤ), Q = dyadicCube j k ∧
        (∀ y ∈ Q, (2:ℝ) ^ j ≤ Metric.infDist y Ωᶜ ∧ Metric.infDist y Ωᶜ < 4 * (2:ℝ) ^ j) ∧
        ∫⁻ y in Q, ‖f y‖ₑ ≤ ENNReal.ofReal α * (10 ^ n * volume Q)) ∧
      (∀ x, f x = g x + b x) ∧
      (∀ Q ∈ 𝒬, (∀ x ∈ Q, g x = ⨍ y in Q, f y) ∧ ∫ y in Q, b y = 0) ∧
      (∀ x, x ∉ Ω → g x = f x ∧ b x = 0) ∧
      AEStronglyMeasurable g volume ∧
      (∀ᵐ x, ‖g x‖ₑ ≤ 10 ^ n * ENNReal.ofReal α) ∧
      ∫⁻ x, ‖g x‖ₑ ≤ ∫⁻ y, ‖f y‖ₑ ∧
      ∫⁻ x, ‖g x‖ₑ ^ 2 ≤ 10 ^ n * ENNReal.ofReal α * ∫⁻ y, ‖f y‖ₑ ∧
      ∫⁻ x, ‖b x‖ₑ ≤ 2 * ∫⁻ y, ‖f y‖ₑ := by
  set u : (Fin n → ℝ) → ℝ≥0∞ := fun y => ‖f y‖ₑ with hu
  set Ω : Set (Fin n → ℝ) := {x | ENNReal.ofReal α < maxFn volume u x} with hΩdef
  have hΩopen : IsOpen Ω := isOpen_lt_maxFn u _
  have hIf : ∫⁻ y, ‖f y‖ₑ ≠ ∞ := hf.2.ne
  have hfr : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
  have hvol : volume Ω ≤ 4 ^ n * (ENNReal.ofReal α)⁻¹ * ∫⁻ y, ‖f y‖ₑ := by
    have := maxFn_weak_one_one (μ := volume) (u := u) (by rw [hfr]; exact hn) hIf
      (ENNReal.ofReal_pos.2 hα) ENNReal.ofReal_ne_top
    rwa [hfr] at this
  have hne : Ωᶜ.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at h
    have h1 : volume (Set.univ : Set (Fin n → ℝ)) = ⊤ := by
      haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      exact measure_univ_of_isAddLeftInvariant volume
    rw [h] at hvol
    rw [h1] at hvol
    have : (4:ℝ≥0∞) ^ n * (ENNReal.ofReal α)⁻¹ * ∫⁻ y, ‖f y‖ₑ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
        (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hα).ne')) hIf
    exact this (top_le_iff.1 hvol)
  have hae : ∀ᵐ x, x ∉ Ω → ‖f x‖ₑ ≤ ENNReal.ofReal α := by
    filter_upwards [ae_enorm_le_of_maxFn_le (μ := volume) hf (ENNReal.ofReal_ne_top (r := α))] with x hx hxΩ
    exact hx (not_lt.1 hxΩ)
  have hmax : ∀ z ∈ Ωᶜ, maxFn volume u z ≤ ENNReal.ofReal α := fun z hz => not_lt.1 hz
  obtain ⟨𝒬, hcount, hU, hdisj, hW⟩ := whitney_decomposition hΩopen hne
  have hcube : ∀ Q ∈ 𝒬, ∃ (j : ℤ) (k : Fin n → ℤ), Q = dyadicCube j k ∧
        (∀ y ∈ Q, (2:ℝ) ^ j ≤ Metric.infDist y Ωᶜ ∧ Metric.infDist y Ωᶜ < 4 * (2:ℝ) ^ j) := by
    intro Q hQ
    obtain ⟨j, ⟨k, hk⟩, -, hW'⟩ := hW Q hQ
    exact ⟨j, k, hk, hW'⟩
  have havg : ∀ Q ∈ 𝒬, ∫⁻ y in Q, ‖f y‖ₑ ≤ ENNReal.ofReal α * (10 ^ n * volume Q) := by
    intro Q hQ
    obtain ⟨j, k, rfl, hW'⟩ := hcube Q hQ
    exact lintegral_dyadicCube_le hne j k (fun y hy => (hW' y hy).2) u hmax
  have hcube' : ∀ Q ∈ 𝒬, ∃ j k, Q = dyadicCube j k := fun Q hQ => by
    obtain ⟨j, k, hk, -⟩ := hcube Q hQ; exact ⟨j, k, hk⟩
  have hΩm : MeasurableSet Ω := hΩopen.measurableSet
  set g := czGood 𝒬 Ω f with hg
  have hgnorm : ∀ᵐ x, ‖g x‖ₑ ≤ 10 ^ n * ENNReal.ofReal α := by
    filter_upwards [hae] with x hx
    by_cases hxΩ : x ∈ Ω
    · obtain ⟨Q, hQ, hxQ⟩ : x ∈ ⋃₀ 𝒬 := hU ▸ hxΩ
      have := czGood_enorm_le hU hdisj hcube' havg hQ hxQ
      rwa [mul_comm] at this
    · rw [hg, czGood_of_notMem f hxΩ]
      exact (hx hxΩ).trans (le_mul_of_one_le_left bot_le (one_le_pow₀ (by norm_num)))
  have hgL1 : ∫⁻ x, ‖g x‖ₑ ≤ ∫⁻ y, ‖f y‖ₑ := lintegral_czGood_le hΩm hcount hU hdisj hcube'
  refine ⟨Ω, 𝒬, g, fun x => f x - g x, hΩopen, hne, hae, hvol, hcount, hU, hdisj,
    (fun Q hQ => let ⟨j, k, hk, hW'⟩ := hcube Q hQ; ⟨j, k, hk, hW', havg Q hQ⟩), ?_, ?_, ?_,
    czGood_aestronglyMeasurable hf.aestronglyMeasurable hΩm hcount hU hdisj hcube', hgnorm, hgL1, ?_, ?_⟩
  · intro x; simp
  · intro Q hQ
    exact ⟨fun x hx => czGood_of_mem hU hdisj f hQ hx, czGood_integral_zero hf hU hdisj hcube' hQ⟩
  · intro x hx; simp [hg, czGood_of_notMem f hx]
  · calc ∫⁻ x, ‖g x‖ₑ ^ 2 ≤ ∫⁻ x, (10 ^ n * ENNReal.ofReal α) * ‖g x‖ₑ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hgnorm] with x hx
          rw [pow_two]; gcongr
      _ = (10 ^ n * ENNReal.ofReal α) * ∫⁻ x, ‖g x‖ₑ := by
          rw [lintegral_const_mul'' _ ?_]
          exact (czGood_aestronglyMeasurable hf.aestronglyMeasurable hΩm hcount hU hdisj hcube').enorm
      _ ≤ _ := by gcongr
  · calc ∫⁻ x, ‖f x - g x‖ₑ ≤ ∫⁻ x, (‖f x‖ₑ + ‖g x‖ₑ) := lintegral_mono fun x => enorm_sub_le
      _ = (∫⁻ x, ‖f x‖ₑ) + ∫⁻ x, ‖g x‖ₑ := by
          exact lintegral_add_right' _
            (czGood_aestronglyMeasurable hf.aestronglyMeasurable hΩm hcount hU hdisj hcube').enorm
      _ ≤ _ := by rw [two_mul]; exact add_le_add le_rfl hgL1

end GoodBad2

end TerminalFieldCoulomb.Banuelos
