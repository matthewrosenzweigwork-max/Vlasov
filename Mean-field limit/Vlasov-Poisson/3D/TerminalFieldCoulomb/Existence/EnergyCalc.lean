import Mathlib
import HRS.Stochastic.Ito
import TerminalFieldCoulomb.Existence.Smooth

/-!
# Deterministic calculus of the energy (supporting estimate `energy_identity`, analytic part)

`H(x, v) = ∑ᵢ |vᵢ|²/2 + (2N)⁻¹ ∑ᵢ ∑ⱼ |xᵢ - xⱼ|⁻¹` is `C²` on the collision-free set;
its derivative along the drift vanishes (oddness of `K`, the corresponding source passage), and the Itô correction
`½ ∑ₖ D²H[σₖ, σₖ]` equals `3Nν`.
-/

namespace TerminalFieldCoulomb.Existence

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

section C12

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A time-independent function that is `C²` on an open set is `C^{1,2}` there. -/
theorem isC12On_of_contDiffOn (T : ℝ) {U : Set E} (hU : IsOpen U) {g : E → ℝ}
    (hg : ContDiffOn ℝ 2 g U) : HRS.IsC12On T U (fun _ x => g x) := by
  have hat : ∀ x ∈ U, ContDiffAt ℝ 2 g x := fun x hx => hg.contDiffAt (hU.mem_nhds hx)
  have hd1 : ContDiffOn ℝ 1 (fderiv ℝ g) U := hg.fderiv_of_isOpen hU (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hg.continuousOn.comp continuousOn_snd fun p hp => hp.2
  · intro t _ x hx
    exact ((hat x hx).differentiableAt (by norm_num)).hasFDerivAt
  · intro t _ x hx
    exact (((hat x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  · exact (hg.continuousOn_fderiv_of_isOpen hU (by norm_num)).comp continuousOn_snd
      fun p hp => hp.2
  · exact (hd1.continuousOn_fderiv_of_isOpen hU le_rfl).comp continuousOn_snd fun p hp => hp.2
  · intro x _ t _
    simp only [derivWithin_fun_const, Pi.zero_apply]
    exact hasDerivWithinAt_const _ _ _
  · simp only [derivWithin_fun_const, Pi.zero_apply]
    exact continuousOn_const

/-- Directional derivative read off from a line. -/
theorem fderiv_apply_of_line {g : E → ℝ} {y d : E} (hg : DifferentiableAt ℝ g y) {a : ℝ}
    (h : HasDerivAt (fun r : ℝ => g (y + r • d)) a 0) : fderiv ℝ g y d = a := by
  have hl : HasDerivAt (fun r : ℝ => y + r • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add y
  have hg' : HasFDerivAt g (fderiv ℝ g y) (y + (0 : ℝ) • d) := by
    simpa using hg.hasFDerivAt
  exact (hg'.comp_hasDerivAt (0 : ℝ) hl).unique h

end C12

/-- The explicit first derivative of the energy. -/
noncomputable def dEnergy (N : ℕ) (y d : PS N) : ℝ :=
  ∑ i, inner ℝ (y.2 i) (d.2 i) + (2 * (N : ℝ))⁻¹ *
    ∑ i, ∑ j, (-inner ℝ (y.1 i - y.1 j) (d.1 i - d.1 j) * (‖y.1 i - y.1 j‖ ^ 3)⁻¹)

theorem hasDerivAt_norm_inv_line {a b : Space} (ha : a ≠ 0) :
    HasDerivAt (fun r : ℝ => ‖a + r • b‖⁻¹) (-inner ℝ a b * (‖a‖ ^ 3)⁻¹) 0 := by
  have h1 : HasDerivAt (fun r : ℝ => a + r • b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  have h2 := h1.norm_sq
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have h3 := h2.sqrt (by simpa using pow_ne_zero 2 hna)
  have h4 := h3.inv (by simpa [Real.sqrt_sq (norm_nonneg _)] using hna)
  have e : (fun r : ℝ => ‖a + r • b‖⁻¹) = (fun r => √(‖a + r • b‖ ^ 2))⁻¹ := by
    funext r; simp [Real.sqrt_sq (norm_nonneg _)]
  rw [e]
  convert h4 using 1
  simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _)]
  field_simp

theorem hasDerivAt_energy_line {N : ℕ} {y : PS N} (hy : y ∈ noColl N) (d : PS N) :
    HasDerivAt (fun r : ℝ => energy N (y + r • d)) (dEnergy N y d) 0 := by
  unfold energy dEnergy
  refine HasDerivAt.add ?_ (HasDerivAt.const_mul _ ?_)
  · refine HasDerivAt.fun_sum fun i _ => ?_
    have h1 : HasDerivAt (fun r : ℝ => y.2 i + r • d.2 i) (d.2 i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (d.2 i)).const_add (y.2 i)
    have := h1.norm_sq.div_const 2
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
    convert this using 1
    simp
  · refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    have e : (fun r : ℝ => ‖(y + r • d).1 i - (y + r • d).1 j‖⁻¹) =
        fun r : ℝ => ‖(y.1 i - y.1 j) + r • (d.1 i - d.1 j)‖⁻¹ := by
      funext r
      congr 2
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_sub]
      abel
    rw [e]
    by_cases hij : i = j
    · subst hij
      simp only [sub_self, smul_zero, add_zero, norm_zero, inv_zero, inner_zero_left, neg_zero,
        zero_mul]
      exact hasDerivAt_const _ _
    · exact hasDerivAt_norm_inv_line (sub_ne_zero.2 (hy i j hij))

theorem contDiffAt_energy {N : ℕ} {y : PS N} (hy : y ∈ noColl N) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (energy N) y := by
  unfold energy
  refine ContDiffAt.add ?_ (ContDiffAt.mul contDiffAt_const ?_)
  · refine ContDiffAt.sum fun i _ => ?_
    have : ContDiffAt ℝ n (fun y : PS N => y.2 i) y :=
      (contDiffAt_apply ℝ Space i y.2).comp y contDiffAt_snd
    exact (this.norm_sq ℝ).div_const 2
  · refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      simp only [sub_self, norm_zero, inv_zero]
      exact contDiffAt_const
    · have hl : ContDiffAt ℝ n (fun y : PS N => y.1 i - y.1 j) y :=
        ((contDiffAt_apply ℝ Space i y.1).comp y contDiffAt_fst).sub
          ((contDiffAt_apply ℝ Space j y.1).comp y contDiffAt_fst)
      have hne : y.1 i - y.1 j ≠ 0 := sub_ne_zero.2 (hy i j hij)
      exact (hl.norm ℝ hne).inv (norm_ne_zero_iff.2 hne)

theorem contDiffOn_energy (N : ℕ) {n : WithTop ℕ∞} : ContDiffOn ℝ n (energy N) (noColl N) :=
  fun _ hy => (contDiffAt_energy hy).contDiffWithinAt

theorem isC12On_energy (N : ℕ) (T : ℝ) : HRS.IsC12On T (noColl N) (fun _ y => energy N y) :=
  isC12On_of_contDiffOn T (isOpen_noColl N) (contDiffOn_energy N)

theorem fderiv_energy_apply {N : ℕ} {y : PS N} (hy : y ∈ noColl N) (d : PS N) :
    fderiv ℝ (energy N) y d = dEnergy N y d :=
  fderiv_apply_of_line ((contDiffAt_energy (n := 1) hy).differentiableAt one_ne_zero)
    (hasDerivAt_energy_line hy d)

/-- Oddness of `K`: the energy is conserved by the drift (the corresponding source passage, `F_i = 0`). -/
theorem dEnergy_drift (N : ℕ) (t : ℝ) (y : PS N) : dEnergy N y (drift N t y) = 0 := by
  unfold dEnergy drift
  simp only [pairForce_eq_sum, coulombForce, inner_smul_right, inner_sum]
  set c : Fin N → Fin N → ℝ := fun i j => (‖y.1 i - y.1 j‖ ^ 3)⁻¹ with hc
  have hsym : ∀ i j, c j i = c i j := fun i j => by simp only [hc, norm_sub_rev]
  set S : ℝ := ∑ i, ∑ j, c i j * inner ℝ (y.1 i - y.1 j) (y.2 i) with hS
  have h1 : ∑ i, inner ℝ (y.2 i) ((N : ℝ)⁻¹ • ∑ j, c i j • (y.1 i - y.1 j)) = (N : ℝ)⁻¹ * S := by
    simp only [inner_smul_right, inner_sum, hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm]
  have h2 : ∑ i, ∑ j, c i j * inner ℝ (y.1 i - y.1 j) (y.2 j) = -S := by
    rw [Finset.sum_comm, hS, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsym, ← neg_sub (y.1 j) (y.1 i), inner_neg_left]
    ring
  have h3 : ∑ i, ∑ j, (-inner ℝ (y.1 i - y.1 j) (y.2 i - y.2 j) * c i j) = -(S - -S) := by
    rw [← h2, hS, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sub_right]
    ring
  have h1' : ∑ i, inner ℝ (y.2 i) ((N : ℝ)⁻¹ • ∑ j, (‖y.1 i - y.1 j‖ ^ 3)⁻¹ • (y.1 i - y.1 j)) =
      (N : ℝ)⁻¹ * S := h1
  simp only [inner_smul_right, inner_sum] at h1'
  rw [h1', h3, mul_inv]
  ring

theorem dEnergy_of_fst_zero {N : ℕ} (y d : PS N) (hd : d.1 = 0) :
    dEnergy N y d = ∑ i, inner ℝ (y.2 i) (d.2 i) := by
  simp [dEnergy, hd]

theorem noiseVec_fst (N : ℕ) (ν : ℝ) (k : Fin N × Fin 3) : (noiseVec N ν k).1 = 0 := rfl

theorem sum_norm_sq_noiseVec {N : ℕ} {ν : ℝ} (hν : 0 ≤ ν) (k : Fin N × Fin 3) :
    ∑ i, ‖(noiseVec N ν k).2 i‖ ^ 2 = 2 * ν := by
  rw [Finset.sum_eq_single k.1]
  · simp only [noiseVec, Pi.single_eq_same, norm_smul, PiLp.norm_single, norm_one,
      mul_one, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (by linarith)]
  · intro j _ hj
    simp [noiseVec, hj]
  · simp

/-- The Itô correction of the energy in one noise direction. -/
theorem fderiv_fderiv_energy_noise {N : ℕ} {ν : ℝ} (hν : 0 ≤ ν) {y : PS N} (hy : y ∈ noColl N)
    (k : Fin N × Fin 3) :
    fderiv ℝ (fderiv ℝ (energy N)) y (noiseVec N ν k) (noiseVec N ν k) = 2 * ν := by
  set σ := noiseVec N ν k with hσ
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (energy N)) y :=
    ((contDiffAt_energy (n := 2) hy).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  have hG : HasFDerivAt (fun y' => fderiv ℝ (energy N) y' σ)
      ((fderiv ℝ (energy N) y).comp (0 : PS N →L[ℝ] PS N) +
        (fderiv ℝ (fderiv ℝ (energy N)) y).flip σ) y :=
    hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const σ y)
  have hmem : ∀ r : ℝ, y + r • σ ∈ noColl N := by
    intro r i j hij
    simpa [hσ, noiseVec] using hy i j hij
  have hline : HasDerivAt (fun r : ℝ => fderiv ℝ (energy N) (y + r • σ) σ) (2 * ν) 0 := by
    have e : (fun r : ℝ => fderiv ℝ (energy N) (y + r • σ) σ) =
        fun r => (∑ i, inner ℝ (y.2 i) (σ.2 i)) + r * (2 * ν) := by
      funext r
      rw [fderiv_energy_apply (hmem r), dEnergy_of_fst_zero _ _ (noiseVec_fst N ν k),
        ← sum_norm_sq_noiseVec hν k, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, inner_add_left,
        inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real, hσ]
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (2 * ν)).const_add
      (∑ i, inner ℝ (y.2 i) (σ.2 i))
  have := fderiv_apply_of_line hG.differentiableAt hline
  rw [hG.fderiv] at this
  simpa using this

theorem sum_fderiv_fderiv_energy_noise {N : ℕ} {ν : ℝ} (hν : 0 ≤ ν) {y : PS N}
    (hy : y ∈ noColl N) :
    (1 / 2 : ℝ) * ∑ k, fderiv ℝ (fderiv ℝ (energy N)) y (noiseVec N ν k) (noiseVec N ν k) =
      3 * N * ν := by
  simp only [fderiv_fderiv_energy_noise hν hy, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-! ### Sublevel sets of the energy -/

theorem potential_nonneg {N : ℕ} (y : PS N) :
    0 ≤ (2 * (N : ℝ))⁻¹ * ∑ i, ∑ j, ‖y.1 i - y.1 j‖⁻¹ := by positivity

theorem kinetic_le_energy {N : ℕ} (y : PS N) (i : Fin N) : ‖y.2 i‖ ^ 2 / 2 ≤ energy N y := by
  unfold energy
  have h1 : ‖y.2 i‖ ^ 2 / 2 ≤ ∑ i, ‖y.2 i‖ ^ 2 / 2 :=
    Finset.single_le_sum (f := fun i => ‖y.2 i‖ ^ 2 / 2) (fun _ _ => by positivity)
      (Finset.mem_univ i)
  linarith [potential_nonneg y]

theorem energy_nonneg {N : ℕ} (y : PS N) : 0 ≤ energy N y := by
  unfold energy
  have : 0 ≤ ∑ i, ‖y.2 i‖ ^ 2 / 2 := Finset.sum_nonneg fun _ _ => by positivity
  linarith [potential_nonneg y]

theorem pair_le_energy {N : ℕ} (y : PS N) (i j : Fin N) :
    (2 * (N : ℝ))⁻¹ * ‖y.1 i - y.1 j‖⁻¹ ≤ energy N y := by
  unfold energy
  have h0 : 0 ≤ ∑ i, ‖y.2 i‖ ^ 2 / 2 := Finset.sum_nonneg fun _ _ => by positivity
  have h1 : ‖y.1 i - y.1 j‖⁻¹ ≤ ∑ i, ∑ j, ‖y.1 i - y.1 j‖⁻¹ := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, ‖y.1 i - y.1 j‖⁻¹)
      (fun _ _ => by positivity) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j => ‖y.1 i - y.1 j‖⁻¹) (fun _ _ => by positivity)
      (Finset.mem_univ j)
  have h2 : (2 * (N : ℝ))⁻¹ * ‖y.1 i - y.1 j‖⁻¹ ≤ (2 * (N : ℝ))⁻¹ * ∑ i, ∑ j, ‖y.1 i - y.1 j‖⁻¹ :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

theorem norm_snd_le_of_energy_le {N : ℕ} {y : PS N} {M : ℝ} (h : energy N y ≤ M) :
    ‖y.2‖ ≤ Real.sqrt (2 * M) := by
  have hM : 0 ≤ M := (energy_nonneg y).trans h
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  refine Real.le_sqrt_of_sq_le ?_
  have := kinetic_le_energy y i
  linarith

theorem dist_ge_of_energy_le {N : ℕ} {y : PS N} {M : ℝ} (hM : 0 < M) (hy : y ∈ noColl N)
    (h : energy N y ≤ M) {i j : Fin N} (hij : i ≠ j) :
    (2 * (N : ℝ) * M)⁻¹ ≤ ‖y.1 i - y.1 j‖ := by
  have hN : (0 : ℝ) < N := by
    have : 0 < N := Fin.pos i
    exact_mod_cast this
  have hpos : 0 < ‖y.1 i - y.1 j‖ := norm_pos_iff.2 (sub_ne_zero.2 (hy i j hij))
  have h1 := (pair_le_energy y i j).trans h
  rw [inv_le_comm₀ (by positivity) hpos]
  rw [mul_comm, ← le_div_iff₀ (by positivity)] at h1
  calc ‖y.1 i - y.1 j‖⁻¹ ≤ M / (2 * (N : ℝ))⁻¹ := h1
    _ = 2 * N * M := by field_simp

/-- The compact energy-position sublevel set. -/
def sublevelK (N : ℕ) (M R : ℝ) : Set (PS N) :=
  {y | ‖y.1‖ ≤ R ∧ ‖y.2‖ ≤ Real.sqrt (2 * M) ∧
    (∀ i j, i ≠ j → (2 * (N : ℝ) * M)⁻¹ ≤ ‖y.1 i - y.1 j‖) ∧ energy N y ≤ M}

/-- The open energy-position sublevel set. -/
def sublevelO (N : ℕ) (M R : ℝ) : Set (PS N) :=
  {y | y ∈ noColl N ∧ energy N y < M ∧ ‖y.1‖ < R}

theorem mem_noColl_of_dist_ge {N : ℕ} {M : ℝ} (hM : 0 < M) {y : PS N}
    (h : ∀ i j, i ≠ j → (2 * (N : ℝ) * M)⁻¹ ≤ ‖y.1 i - y.1 j‖) : y ∈ noColl N := by
  intro i j hij heq
  have hN : (0 : ℝ) < N := by
    have : 0 < N := Fin.pos i
    exact_mod_cast this
  have := h i j hij
  rw [heq, sub_self, norm_zero] at this
  have : (0 : ℝ) < (2 * (N : ℝ) * M)⁻¹ := by positivity
  linarith

theorem sublevelK_subset_noColl {N : ℕ} {M R : ℝ} (hM : 0 < M) : sublevelK N M R ⊆ noColl N :=
  fun _ hy => mem_noColl_of_dist_ge hM hy.2.2.1

theorem sublevelO_subset_K {N : ℕ} {M R : ℝ} (hM : 0 < M) : sublevelO N M R ⊆ sublevelK N M R :=
  fun _ hy => ⟨hy.2.2.le, norm_snd_le_of_energy_le hy.2.1.le,
    fun _ _ hij => dist_ge_of_energy_le hM hy.1 hy.2.1.le hij, hy.2.1.le⟩

theorem continuousOn_energy (N : ℕ) : ContinuousOn (energy N) (noColl N) :=
  (contDiffOn_energy N (n := 0)).continuousOn

theorem isOpen_sublevelO (N : ℕ) (M R : ℝ) : IsOpen (sublevelO N M R) := by
  have h1 : IsOpen (noColl N ∩ energy N ⁻¹' Iio M) :=
    (continuousOn_energy N).isOpen_inter_preimage (isOpen_noColl N) isOpen_Iio
  have h2 : IsOpen {y : PS N | ‖y.1‖ < R} :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have : sublevelO N M R = (noColl N ∩ energy N ⁻¹' Iio M) ∩ {y : PS N | ‖y.1‖ < R} := by
    ext y
    simp only [sublevelO, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio,
      and_assoc]
  rw [this]; exact h1.inter h2

theorem isCompact_sublevelK (N : ℕ) {M : ℝ} (hM : 0 < M) (R : ℝ) :
    IsCompact (sublevelK N M R) := by
  set C : Set (PS N) := {y | ‖y.1‖ ≤ R ∧ ‖y.2‖ ≤ Real.sqrt (2 * M) ∧
    (∀ i j, i ≠ j → (2 * (N : ℝ) * M)⁻¹ ≤ ‖y.1 i - y.1 j‖)} with hC
  have hCc : IsClosed C := by
    refine (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isClosed_le (continuous_norm.comp continuous_snd) continuous_const).inter ?_)
    have : {y : PS N | ∀ i j, i ≠ j → (2 * (N : ℝ) * M)⁻¹ ≤ ‖y.1 i - y.1 j‖} =
        ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {y : PS N | (2 * (N : ℝ) * M)⁻¹ ≤ ‖y.1 i - y.1 j‖} := by
      ext y; simp
    show IsClosed {y : PS N | ∀ i j, i ≠ j → (2 * (N : ℝ) * M)⁻¹ ≤ ‖y.1 i - y.1 j‖}
    rw [this]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const (((continuous_apply i).comp continuous_fst).sub
        ((continuous_apply j).comp continuous_fst)).norm
  have hCU : C ⊆ noColl N := fun _ hy => mem_noColl_of_dist_ge hM hy.2.2
  have hKc : IsClosed (sublevelK N M R) := by
    have := (continuousOn_energy N).mono hCU |>.preimage_isClosed_of_isClosed hCc (isClosed_Iic (a := M))
    convert this using 1
    ext y; simp [sublevelK, hC, and_assoc]
  refine Metric.isCompact_of_isClosed_isBounded hKc ?_
  refine (Metric.isBounded_closedBall (x := (0 : PS N)) (r := max R (Real.sqrt (2 * M)))).subset ?_
  intro y hy
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le_max hy.1 hy.2.1

end TerminalFieldCoulomb.Existence
