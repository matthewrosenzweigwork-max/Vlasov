import Mathlib
import HRS.Stochastic.SDE
import TerminalFieldCoulomb.Hierarchy.EnergyIdentity
import TerminalFieldCoulomb.Hierarchy.AuxLocal
import TerminalFieldCoulomb.Existence.NonExplosion
import TerminalFieldCoulomb.Existence.Wellposed
import TerminalFieldCoulomb.Prescribed.FlowMarginal

/-!
# Global collision-free existence for `eq:aux` (supporting estimate `wellposed_full`, auxiliary variant;
manuscript the corresponding source passage)

Source (the corresponding source passage). "Uniform boundedness of `Fᵢ`, optional stopping, and Gronwall give
`P(sup_{s≤T} H > U) ≤ C_T (1 + E H(0))/U`. Local pathwise uniqueness holds off diagonals. Finite
energy bounds velocities and hence positions on `[0,T]`, and excludes a collision because `G`
diverges there. This proves global collision-free strong existence for both systems."

Formal content (general HRS layer only).
* Energy sublevel sets for a general pair potential `G ≥ 0` (off `0`) with `G → ∞` at `0`
  (`energySublevelK` compact inside the collision-free set; collision exclusion through
  `tendsto_potentialLocal_atTop` for `G = g_L`).
* `measure_pairEnergy_event_le`: for the force drift with `|Fᵢ| ≤ C_F` on `[0,T]`, optional
  stopping in the energy identity `energy_identity` gives
  `P(H(0) ≤ M₀, |X(0)| ≤ R₀, τ ≤ T) ≤ (M₀ + (3ν + C_F √(2NM)) T)/M` (the drift of `H` is at most
  `3ν + C_F max|Vᵢ|` in the sublevel `{H < M}`; no Gronwall step is needed for this crude form).
* `ae_lifetime_eq_top_forceDrift`: hence the maximal collision-free lifetime is a.s. infinite.
* `exists_noColl_modification` (advisory A15(d)): an a.s. collision-free adapted initial datum
  can be modified on a null set to be collision-free everywhere.
* `aux_lifetime_eq_top`, `aux_exists_global`: the auxiliary system `eq:aux` (`G = g_L`,
  `Fᵢ = E(s,Xᵢ) + cᵢ`, `|cᵢ| ≤ 2b(s)`) for any `C¹`-type prescribed field that is bounded on
  bounded time intervals (the source's "uniform boundedness of `Fᵢ`");
  `aux_exists_global_vpField`: the instance `E = clampField 1 f T` (advisory A4), boundedness
  discharged by `Prescribed.vpField_isC1SpaceField`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {G : Space → ℝ} {KG : Space → Space} {N : ℕ}

/-! ### Elementary energy bounds -/

theorem pairPot_nonneg (hG0 : ∀ x : Space, x ≠ 0 → 0 ≤ G x) {y : PS N} (hy : y ∈ noColl N) :
    0 ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, G (y.1 i - y.1 j) :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj =>
    hG0 _ (sub_ne_zero.2 (hy i j (Finset.mem_Ioi.1 hj).ne)))

theorem pairEnergy_nonneg (hG0 : ∀ x : Space, x ≠ 0 → 0 ≤ G x) {y : PS N} (hy : y ∈ noColl N) :
    0 ≤ pairEnergy G N y := by
  unfold pairEnergy
  have h1 : 0 ≤ (N : ℝ)⁻¹ * ∑ i, ‖y.2 i‖ ^ 2 / 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  linarith [pairPot_nonneg hG0 hy]

theorem kinetic_le_pairEnergy (hG0 : ∀ x : Space, x ≠ 0 → 0 ≤ G x) {y : PS N}
    (hy : y ∈ noColl N) (i : Fin N) : (N : ℝ)⁻¹ * (‖y.2 i‖ ^ 2 / 2) ≤ pairEnergy G N y := by
  unfold pairEnergy
  have h1 : ‖y.2 i‖ ^ 2 / 2 ≤ ∑ i, ‖y.2 i‖ ^ 2 / 2 :=
    Finset.single_le_sum (f := fun i => ‖y.2 i‖ ^ 2 / 2) (fun _ _ => by positivity)
      (Finset.mem_univ i)
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (Nat.cast_nonneg N : (0 : ℝ) ≤ N))
  linarith [pairPot_nonneg hG0 hy]

theorem pair_le_pairEnergy (hG0 : ∀ x : Space, x ≠ 0 → 0 ≤ G x) {y : PS N} (hy : y ∈ noColl N)
    {i j : Fin N} (hij : i < j) : ((N : ℝ) ^ 2)⁻¹ * G (y.1 i - y.1 j) ≤ pairEnergy G N y := by
  unfold pairEnergy
  have h0 : 0 ≤ (N : ℝ)⁻¹ * ∑ i, ‖y.2 i‖ ^ 2 / 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hnn : ∀ i, ∀ j ∈ Finset.Ioi i, 0 ≤ G (y.1 i - y.1 j) := fun i j hj =>
    hG0 _ (sub_ne_zero.2 (hy i j (Finset.mem_Ioi.1 hj).ne))
  have h1 : G (y.1 i - y.1 j) ≤ ∑ i, ∑ j ∈ Finset.Ioi i, G (y.1 i - y.1 j) := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.Ioi i, G (y.1 i - y.1 j))
      (fun i _ => Finset.sum_nonneg (hnn i)) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j => G (y.1 i - y.1 j)) (hnn i) (Finset.mem_Ioi.2 hij)
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ((N : ℝ) ^ 2)⁻¹)
  linarith

theorem norm_snd_le_of_pairEnergy_le (hG0 : ∀ x : Space, x ≠ 0 → 0 ≤ G x) {y : PS N}
    (hy : y ∈ noColl N) {M : ℝ} (h : pairEnergy G N y ≤ M) :
    ‖y.2‖ ≤ Real.sqrt (2 * N * M) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.le_sqrt_of_sq_le ?_
  have hN : (0 : ℝ) < N := by exact_mod_cast Fin.pos i
  have h1 := (kinetic_le_pairEnergy hG0 hy i).trans h
  rw [inv_mul_le_iff₀ hN] at h1
  linarith

/-- `G → ∞` at the origin yields a separation radius for each level. -/
theorem exists_sep_of_tendsto (hGinf : Tendsto G (𝓝[≠] 0) atTop) (C : ℝ) :
    ∃ δ > 0, ∀ x : Space, x ≠ 0 → ‖x‖ < δ → C < G x := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    (hGinf.eventually (eventually_gt_atTop C)))
  exact ⟨δ, hδ, fun x hx hxδ => h (by simpa using hxδ) hx⟩

/-- **Collision exclusion by finite energy**: in `{H ≤ M}` all pair distances are `≥ δ`. -/
theorem sep_of_pairEnergy_le (hG0 : ∀ x : Space, x ≠ 0 → 0 ≤ G x) {δ M : ℝ}
    (hδ : ∀ x : Space, x ≠ 0 → ‖x‖ < δ → (N : ℝ) ^ 2 * M < G x) {y : PS N}
    (hy : y ∈ noColl N) (h : pairEnergy G N y ≤ M) {i j : Fin N} (hij : i ≠ j) :
    δ ≤ ‖y.1 i - y.1 j‖ := by
  wlog hlt : i < j generalizing i j
  · rw [norm_sub_rev]
    exact this hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  by_contra hc
  have hG := hδ _ (sub_ne_zero.2 (hy i j hij)) (not_le.1 hc)
  have h1 := (pair_le_pairEnergy hG0 hy hlt).trans h
  have hN : (0 : ℝ) < N := by exact_mod_cast Fin.pos i
  rw [inv_mul_le_iff₀ (by positivity)] at h1
  linarith

/-! ### Energy sublevel sets -/

/-- The compact energy–position sublevel set (separation radius `δ`). -/
def energySublevelK (G : Space → ℝ) (N : ℕ) (M R δ : ℝ) : Set (PS N) :=
  {y | ‖y.1‖ ≤ R ∧ ‖y.2‖ ≤ Real.sqrt (2 * N * M) ∧
    (∀ i j, i ≠ j → δ ≤ ‖y.1 i - y.1 j‖) ∧ pairEnergy G N y ≤ M}

/-- The open energy–position sublevel set. -/
def energySublevelO (G : Space → ℝ) (N : ℕ) (M R : ℝ) : Set (PS N) :=
  {y | y ∈ noColl N ∧ pairEnergy G N y < M ∧ ‖y.1‖ < R}

theorem mem_noColl_of_sep {δ : ℝ} (hδ : 0 < δ) {y : PS N}
    (h : ∀ i j, i ≠ j → δ ≤ ‖y.1 i - y.1 j‖) : y ∈ noColl N := by
  intro i j hij heq
  have := h i j hij
  rw [heq, sub_self, norm_zero] at this
  linarith

theorem energySublevelK_subset_noColl {M R δ : ℝ} (hδ : 0 < δ) :
    energySublevelK G N M R δ ⊆ noColl N :=
  fun _ hy => mem_noColl_of_sep hδ hy.2.2.1

theorem energySublevelO_subset_K (hG0 : ∀ x : Space, x ≠ 0 → 0 ≤ G x) {M R δ : ℝ}
    (hδ : ∀ x : Space, x ≠ 0 → ‖x‖ < δ → (N : ℝ) ^ 2 * M < G x) :
    energySublevelO G N M R ⊆ energySublevelK G N M R δ :=
  fun _ hy => ⟨hy.2.2.le, norm_snd_le_of_pairEnergy_le hG0 hy.1 hy.2.1.le,
    fun _ _ hij => sep_of_pairEnergy_le hG0 hδ hy.1 hy.2.1.le hij, hy.2.1.le⟩

theorem continuousOn_pairEnergy (hG : IsPairPotential G KG) :
    ContinuousOn (pairEnergy G N) (noColl N) :=
  fun _ hy => (contDiffAt_pairEnergy hG hy).continuousAt.continuousWithinAt

theorem isOpen_energySublevelO (hG : IsPairPotential G KG) (M R : ℝ) :
    IsOpen (energySublevelO G N M R) := by
  have h1 : IsOpen (noColl N ∩ pairEnergy G N ⁻¹' Iio M) :=
    (continuousOn_pairEnergy hG).isOpen_inter_preimage (isOpen_noColl N) isOpen_Iio
  have h2 : IsOpen {y : PS N | ‖y.1‖ < R} :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have : energySublevelO G N M R = (noColl N ∩ pairEnergy G N ⁻¹' Iio M) ∩ {y : PS N | ‖y.1‖ < R} := by
    ext y
    simp only [energySublevelO, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_Iio, and_assoc]
  rw [this]
  exact h1.inter h2

theorem isCompact_energySublevelK (hG : IsPairPotential G KG) {M R δ : ℝ} (hδ : 0 < δ) :
    IsCompact (energySublevelK G N M R δ) := by
  set C : Set (PS N) := {y | ‖y.1‖ ≤ R ∧ ‖y.2‖ ≤ Real.sqrt (2 * N * M) ∧
    (∀ i j, i ≠ j → δ ≤ ‖y.1 i - y.1 j‖)} with hC
  have hCc : IsClosed C := by
    refine (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isClosed_le (continuous_norm.comp continuous_snd) continuous_const).inter ?_)
    have : {y : PS N | ∀ i j, i ≠ j → δ ≤ ‖y.1 i - y.1 j‖} =
        ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {y : PS N | δ ≤ ‖y.1 i - y.1 j‖} := by
      ext y; simp
    show IsClosed {y : PS N | ∀ i j, i ≠ j → δ ≤ ‖y.1 i - y.1 j‖}
    rw [this]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const (((continuous_apply i).comp continuous_fst).sub
        ((continuous_apply j).comp continuous_fst)).norm
  have hCU : C ⊆ noColl N := fun _ hy => mem_noColl_of_sep hδ hy.2.2
  have hKc : IsClosed (energySublevelK G N M R δ) := by
    have := ((continuousOn_pairEnergy hG).mono hCU).preimage_isClosed_of_isClosed hCc
      (isClosed_Iic (a := M))
    convert this using 1
    ext y
    simp [energySublevelK, hC, and_assoc]
  refine Metric.isCompact_of_isClosed_isBounded hKc ?_
  refine (Metric.isBounded_closedBall (x := (0 : PS N))
    (r := max R (Real.sqrt (2 * N * M)))).subset ?_
  intro y hy
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le_max hy.1 hy.2.1

/-- The drift of `H` in the sublevel: `N⁻¹ ∑ᵢ ⟪vᵢ, Fᵢ⟫ ≤ C_F ‖v‖`. -/
theorem inner_sum_le {y : PS N} {V CF : ℝ} (hy : ‖y.2‖ ≤ V) {F : Cfg N}
    (hF : ∀ i, ‖F i‖ ≤ CF) (hN : N ≠ 0) : (N : ℝ)⁻¹ * ∑ i, ⟪y.2 i, F i⟫ ≤ CF * V := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have h1 : ∑ i, ⟪y.2 i, F i⟫ ≤ ∑ _i : Fin N, CF * V := by
    refine Finset.sum_le_sum fun i _ => (real_inner_le_norm _ _).trans ?_
    have h2 := (norm_le_pi_norm y.2 i).trans hy
    have h3 := hF i
    have h4 := norm_nonneg (F i)
    have h5 := norm_nonneg (y.2 i)
    nlinarith
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  calc (N : ℝ)⁻¹ * ∑ i, ⟪y.2 i, F i⟫ ≤ (N : ℝ)⁻¹ * (N * (CF * V)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = CF * V := by field_simp

/-! ### Optional stopping in the energy identity -/

theorem measurable_pairEnergy (hGm : Measurable G) (N : ℕ) : Measurable (pairEnergy G N) := by
  unfold pairEnergy
  refine (measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)).add
    (measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_))
  · exact (((measurable_pi_apply i).comp measurable_snd).norm.pow_const 2).div_const 2
  · exact hGm.comp (((measurable_pi_apply i).comp measurable_fst).sub
      ((measurable_pi_apply j).comp measurable_fst))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ mΩ} {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}

omit [IsProbabilityMeasure P] in
/-- **Collision-free modification of an a.s. collision-free initial datum** (advisory A15(d)):
`aux_exists_maximal` needs `Y₀ ω ∈ noColl N` for every `ω`; replace `Y₀` by a fixed
collision-free point off the collision-free set (a null set), keeping adaptedness. -/
theorem exists_noColl_modification {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀)
    (hae : ∀ᵐ ω ∂P, Y₀ ω ∈ noColl N) :
    ∃ Y₀' : Ω → PS N, (∀ t : ℝ, Measurable[ℱ t] Y₀') ∧ (∀ ω, Y₀' ω ∈ noColl N) ∧
      ∀ᵐ ω ∂P, Y₀' ω = Y₀ ω := by
  classical
  refine ⟨fun ω => if Y₀ ω ∈ noColl N then Y₀ ω else refPoint N, fun t =>
    Measurable.ite (hY₀ t (isOpen_noColl N).measurableSet) (hY₀ t) measurable_const,
    fun ω => ?_, ?_⟩
  · by_cases h : Y₀ ω ∈ noColl N
    · simp [h]
    · simp [h, refPoint_mem N]
  · filter_upwards [hae] with ω h
    simp [h]

/-- **Energy-level bound by optional stopping** (the corresponding source passage). For the force drift `(v, N⁻¹∑K_G + F)`
with `|Fᵢ| ≤ C_F` on `[0,T]` and a pair potential `G ≥ 0` (off `0`) diverging at `0`, the
maximal collision-free lifetime `τ` satisfies, on the initial event `{H(0) ≤ M₀, |X(0)| ≤ R₀}`,
`P(τ ≤ T) ≤ (M₀ + (3ν + C_F √(2NM)) T)/M` for every level `M > M₀`. -/
theorem measure_pairEnergy_event_le (hW : HRS.IsBrownianFiltration P ℱ W) (hN : N ≠ 0)
    {ν : ℝ} (hν : 0 ≤ ν) (hG : IsPairPotential G KG) (hGm : Measurable G)
    (hG0 : ∀ x : Space, x ≠ 0 → 0 ≤ G x) (hGinf : Tendsto G (𝓝[≠] 0) atTop)
    {F : ℝ → PS N → Cfg N} (hbL : HRS.IsLocLipschitzDrift (noColl N) (forceDrift KG N F))
    {T CF : ℝ} (hT : 0 ≤ T) (hCF : 0 ≤ CF) (hFb : ∀ s ∈ Icc 0 T, ∀ y i, ‖F s y i‖ ≤ CF)
    {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) (hY₀U : ∀ ω, Y₀ ω ∈ noColl N)
    {τ : Ω → WithTop ℝ}
    (hmax : ∀ (τ' : Ω → WithTop ℝ) (Y' : ℝ → Ω → PS N),
      HRS.IsAdditiveSDESolution P ℱ W (forceDrift KG N F) (noiseVec N ν) Y₀ τ' Y' →
      (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' ω → Y' t ω ∈ noColl N) →
      ∀ᵐ ω ∂P, τ' ω ≤ τ ω)
    {M₀ R₀ M : ℝ} (hM₀ : 0 ≤ M₀) (hM : M₀ < M) :
    P ({ω | pairEnergy G N (Y₀ ω) ≤ M₀ ∧ ‖(Y₀ ω).1‖ ≤ R₀} ∩ {ω | τ ω ≤ (T : WithTop ℝ)}) ≤
      ENNReal.ofReal ((M₀ + (3 * ν + CF * Real.sqrt (2 * N * M)) * T) / M) := by
  classical
  have hMpos : 0 < M := lt_of_le_of_lt hM₀ hM
  set V := Real.sqrt (2 * N * M) with hV
  have hV0 : 0 ≤ V := Real.sqrt_nonneg _
  set D := 3 * ν + CF * V with hD
  have hD0 : 0 ≤ D := by positivity
  obtain ⟨δ, hδ, hδG⟩ := exists_sep_of_tendsto hGinf ((N : ℝ) ^ 2 * M)
  set R : ℝ := R₀ + T * V + 1 with hR
  set O := energySublevelO G N M R with hO
  set K := energySublevelK G N M R δ with hKdef
  have hK : IsCompact K := isCompact_energySublevelK hG hδ
  have hKU : K ⊆ noColl N := energySublevelK_subset_noColl hδ
  have hOK : O ⊆ K := energySublevelO_subset_K hG0 hδG
  have hOo : IsOpen O := isOpen_energySublevelO hG M R
  obtain ⟨b', hb', hb'eq⟩ := HRS.exists_trunc_drift (noColl N) (isOpen_noColl N) _ hbL hK hKU
  set Z : ℝ → Ω → PS N := fun t ω => HRS.picardLim b' (noiseVec N ν) (fun s => W s ω) (Y₀ ω) t
    with hZdef
  have hZm : ∀ t, Measurable[ℱ t] (Z t) := fun t =>
    HRS.measurable_picardLim hW b' hb' (noiseVec N ν) hY₀ t
  have hZc : ∀ ω, Continuous fun t => Z t ω := fun ω =>
    HRS.continuous_picardLim b' hb' (noiseVec N ν) (hW.cont ω) (Y₀ ω)
  have hZsol : ∀ ω, HRS.IsPathSolution b' (noiseVec N ν) (fun s => W s ω) (Y₀ ω) ⊤
      (fun t => Z t ω) :=
    fun ω => HRS.isPathSolution_picardLim b' hb' (noiseVec N ν) (hW.cont ω) (hW.zero ω) (Y₀ ω)
  have hZ0 : ∀ ω, Z 0 ω = Y₀ ω := fun ω => (hZsol ω).1
  set ρ : Ω → WithTop ℝ := HRS.exitTime Z O 0 with hρdef
  have hρ : IsStoppingTime ℱ ρ := HRS.isStoppingTime_exitTime ℱ Z hZm hZc hOo 0
  have hρ0 : ∀ ω, (0 : WithTop ℝ) ≤ ρ ω := fun ω => le_hittingAfter (u := Z) (s := Oᶜ) (n := 0) ω
  have hF1 : ∀ ω (t : ℝ), 0 ≤ t → (t : WithTop ℝ) < ρ ω → Z t ω ∈ O :=
    fun ω t ht htρ => HRS.mem_of_lt_exitTime Z O 0 ω t ht htρ
  have hF2 : ∀ ω, Y₀ ω ∈ O → ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) ≤ ρ ω → Z t ω ∈ K := by
    intro ω h0 t ht htρ
    rcases lt_or_eq_of_le htρ with hlt | heq
    · exact hOK (hF1 ω t ht hlt)
    · rcases eq_or_lt_of_le ht with h0t | h0t
      · subst h0t; rw [hZ0]; exact hOK h0
      · have hev : ∀ᶠ s in 𝓝[<] t, Z s ω ∈ K := by
          filter_upwards [Ioo_mem_nhdsLT h0t] with s hs
          exact hOK (hF1 ω s hs.1.le (lt_of_lt_of_le (WithTop.coe_lt_coe.2 hs.2) htρ))
        exact hK.isClosed.mem_of_tendsto
          ((hZc ω).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
  -- position bound
  have hF3 : ∀ ω, ‖(Y₀ ω).1‖ ≤ R₀ → Y₀ ω ∈ O → ∀ t : ℝ, 0 ≤ t → t ≤ T →
      (t : WithTop ℝ) ≤ ρ ω → ‖(Z t ω).1‖ < R := by
    intro ω hx h0 t ht htT htρ
    obtain ⟨_, hint, heq⟩ := (hZsol ω).2 t ht (WithTop.coe_lt_top _)
    have hfst : (Z t ω).1 = (Y₀ ω).1 + ∫ s in Icc 0 t, (b' s (Z s ω)).1 := by
      have := congrArg Prod.fst heq
      simp only [Prod.fst_add, integral_noise_fst, add_zero] at this
      rw [fst_integral hint] at this
      exact this
    have hbound : ∀ s ∈ Icc 0 t, ‖(b' s (Z s ω)).1‖ ≤ V := by
      intro s hs
      have hsK : Z s ω ∈ K := hF2 ω h0 s hs.1 (le_trans (WithTop.coe_le_coe.2 hs.2) htρ)
      rw [hb'eq s hs.1 _ hsK]
      exact hsK.2.1
    have hI : ‖∫ s in Icc 0 t, (b' s (Z s ω)).1‖ ≤ V * t := by
      have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc 0 t)
        (by simp) hbound
      simpa [Real.volume_real_Icc_of_le ht] using this
    rw [hfst]
    calc ‖(Y₀ ω).1 + ∫ s in Icc 0 t, (b' s (Z s ω)).1‖ ≤ R₀ + V * t :=
          (norm_add_le _ _).trans (add_le_add hx hI)
      _ ≤ R₀ + T * V := by nlinarith
      _ < R := by linarith
  -- at a finite exit time before `T` the energy has reached `M`
  have hF4 : ∀ ω, ‖(Y₀ ω).1‖ ≤ R₀ → Y₀ ω ∈ O → ∀ c : ℝ, ρ ω = c → c ≤ T →
      M ≤ pairEnergy G N (Z c ω) := by
    intro ω hx h0 c hc hcT
    have hc0 : 0 ≤ c := by
      have := hρ0 ω; rw [hc] at this; exact_mod_cast this
    have hnot : Z c ω ∉ O := HRS.notMem_of_exitTime_eq Z O hOo 0 ω (hZc ω) c hc
    have hKc : Z c ω ∈ K := hF2 ω h0 c hc0 hc.ge
    have hpos := hF3 ω hx h0 c hc0 hcT hc.ge
    by_contra hlt
    exact hnot ⟨hKU hKc, not_le.1 hlt, hpos⟩
  -- maximality: `ρ ≤ τ` a.s.
  have hsolρ : HRS.IsAdditiveSDESolution P ℱ W (forceDrift KG N F) (noiseVec N ν) Y₀ ρ Z := by
    refine ⟨hZm, hZ0, fun ω t _ _ => (hZc ω).continuousOn,
      Eventually.of_forall fun ω t ht htρ => ?_⟩
    obtain ⟨_, hint, heq⟩ := (hZsol ω).2 t ht (WithTop.coe_lt_top _)
    have hEq : EqOn (fun s => b' s (Z s ω)) (fun s => forceDrift KG N F s (Z s ω)) (Icc 0 t) := by
      intro s hs
      exact hb'eq s hs.1 _ (hOK (hF1 ω s hs.1 (lt_of_le_of_lt (WithTop.coe_le_coe.2 hs.2) htρ)))
    refine ⟨hint.congr_fun hEq measurableSet_Icc, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Icc hEq]
    simpa [HRS.ofNNRealTime] using heq
  have hρτ : ∀ᵐ ω ∂P, ρ ω ≤ τ ω :=
    hmax ρ Z hsolρ (Eventually.of_forall fun ω t ht htρ => hKU (hOK (hF1 ω t ht htρ)))
  -- the truncated global solution as an Itô process
  set bproc : ℝ → Ω → PS N := fun s ω => b' (max s 0) (Z s ω) with hbprocdef
  have hbm : ∀ t, Measurable[ℱ t] (bproc t) := fun t =>
    (hb'.continuous_slice t).measurable.comp (hZm t)
  have hbc : ∀ ω, Continuous fun s => bproc s ω := fun ω =>
    HRS.continuous_bpos_comp b' hb' (hZc ω)
  have hbprog : IsProgressive ℱ bproc :=
    (StronglyAdapted.isStronglyProgressive_of_continuous
      (fun t => (hbm t).stronglyMeasurable) hbc).isProgressive
  have hb : HRS.IsProgressiveLocL1 P ℱ bproc :=
    ⟨hbprog, fun _ => Eventually.of_forall fun ω => (hbc ω).integrableOn_Icc⟩
  have hΦ : HRS.IsProgressiveLocL2E P ℱ (fun (_ : ℝ) (_ : Ω) => noiseVec N ν) := by
    refine ⟨isProgressive_const ℱ _, fun _ => ae_of_all _ fun ω => ?_⟩
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (by simp) (by simp)
  set X := HRS.itoProcess P ℱ W Y₀ bproc (fun _ _ => noiseVec N ν) with hXdef
  have hXZ : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → X t ω = Z t ω := by
    filter_upwards [HRS.localItoIntegralE_const hW (noiseVec N ν)] with ω hω t ht
    obtain ⟨_, _, heq⟩ := (hZsol ω).2 t ht (WithTop.coe_lt_top _)
    simp only [hXdef, HRS.itoProcess, hω t]
    rw [show Z t ω = (fun t => Z t ω) t from rfl, heq]
    congr 2
    · refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      simp only [hbprocdef, max_eq_left hs.1]
  -- the initial event and the stopping time `ρA`
  set A : Set Ω := {ω | pairEnergy G N (Y₀ ω) ≤ M₀ ∧ ‖(Y₀ ω).1‖ ≤ R₀} with hAdef
  have hAm : ∀ t, MeasurableSet[ℱ t] A := fun t =>
    (measurableSet_le ((measurable_pairEnergy hGm N).comp (hY₀ t)) measurable_const).inter
      (measurableSet_le ((measurable_fst.norm).comp (hY₀ t)) measurable_const)
  have hAO : ∀ ω ∈ A, Y₀ ω ∈ O := by
    intro ω hω
    refine ⟨hY₀U ω, lt_of_le_of_lt hω.1 hM, ?_⟩
    have := mul_nonneg hT hV0
    linarith [hω.2]
  set ρA : Ω → WithTop ℝ := fun ω => if ω ∈ Aᶜ then (((-1 : ℝ)) : WithTop ℝ) else ρ ω
    with hρAdef
  have hρA : IsStoppingTime ℱ ρA := by
    convert HRS.isStoppingTime_modify hρ (fun t => (hAm t).compl) (-1)
  have hρA_in : ∀ ω ∈ A, ρA ω = ρ ω := fun ω hω => by simp [hρAdef, hω]
  have hρA_out : ∀ ω ∉ A, ρA ω = ((-1 : ℝ) : WithTop ℝ) := fun ω hω => by simp [hρAdef, hω]
  have hXK : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, (t : WithTop ℝ) ≤ ρA ω → X t ω ∈ K := by
    filter_upwards [hXZ] with ω hω t ht hle
    rw [hω t ht.1]
    by_cases hA : ω ∈ A
    · rw [hρA_in ω hA] at hle
      exact hF2 ω (hAO ω hA) t ht.1 hle
    · rw [hρA_out ω hA] at hle
      have := WithTop.coe_le_coe.1 hle
      linarith [ht.1]
  have hbX : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, (t : WithTop ℝ) ≤ ρA ω →
      bproc t ω = forceDrift KG N F t (X t ω) := by
    filter_upwards [hXZ, hXK] with ω hω hk t ht hle
    have hZK : Z t ω ∈ K := by rw [← hω t ht.1]; exact hk t ht hle
    rw [hω t ht.1]
    simp only [hbprocdef, max_eq_left ht.1]
    exact hb'eq t ht.1 _ hZK
  -- the energy identity (`energy_identity`, wired to the solution)
  have hito := energy_identity hW hT hG hN hν F hK hKU Y₀ hY₀ bproc hb ρA hρA hXK hbX
  dsimp only at hito
  set Ψ := HRS.itoIntegrand T K (fun _ y => pairEnergy G N y) X (fun _ _ => noiseVec N ν)
    with hΨdef
  set Mart := HRS.localItoIntegral P ℱ W (HRS.stopIntegrand Ψ ρA) with hMartdef
  -- `H(Z_t) ≤ H(Z_0) + D t + M_t` up to `ρ`, on `A`
  have hI : ∀ᵐ ω ∂P, ω ∈ A → ∀ t : ℝ, 0 ≤ t → t ≤ T → (t : WithTop ℝ) ≤ ρ ω →
      pairEnergy G N (Z t ω) ≤ pairEnergy G N (Y₀ ω) + D * t + Mart t ω := by
    filter_upwards [hito, hXZ] with ω h1 h2 hA t ht htT htρ
    obtain ⟨hint, he⟩ := h1 t ⟨ht, htT⟩ (by rw [hρA_in ω hA]; exact htρ)
    rw [← hXdef, h2 t ht] at he
    rw [he]
    have hle : ∫ s in Icc 0 t, (3 * ν + (N : ℝ)⁻¹ * ∑ i, ⟪(X s ω).2 i, F s (X s ω) i⟫) ≤
        ∫ _s in Icc 0 t, D := by
      refine setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Icc
        fun s hs => ?_
      have hsK : Z s ω ∈ K :=
        hF2 ω (hAO ω hA) s hs.1 (le_trans (WithTop.coe_le_coe.2 hs.2) htρ)
      rw [h2 s hs.1]
      have := inner_sum_le (y := Z s ω) hsK.2.1 (F := F s (Z s ω))
        (fun i => hFb s ⟨hs.1, hs.2.trans htT⟩ _ i) hN
      linarith
    rw [setIntegral_const, Real.volume_real_Icc_of_le ht, smul_eq_mul, sub_zero] at hle
    linarith
  -- the stopped martingale term
  have hXprog : IsProgressive ℱ X := HRS.isProgressive_itoProcess Y₀ hY₀ bproc hbprog _
  have hXc : ∀ᵐ ω ∂P, Continuous fun t => X t ω := HRS.continuous_itoProcess Y₀ bproc hb _
  have hΨloc : HRS.IsProgressiveLocL2 P ℱ Ψ :=
    HRS.isProgressiveLocL2_itoIntegrand K hK.isClosed (noColl N) hKU _
      (isC12On_pairEnergy hG T) X hXprog hXc _ hΦ
  have hS := HRS.localItoIntegral_stopIntegrand hW hΨloc hρA
  have hψ : HRS.IsProgressiveL2 P ℱ
      (HRS.stopIntegrand (fun s ω k => ‖(fun (_ : ℝ) (_ : Ω) => noiseVec N ν) s ω k‖) ρA) :=
    (HRS.IsProgressiveL2.const P ℱ (fun k => ‖noiseVec N ν k‖)).stopIntegrand hρA
  have hL2 : HRS.IsProgressiveL2 P ℱ (HRS.stopIntegrand Ψ ρA) :=
    HRS.isProgressiveL2_stop_itoIntegrand (isC12On_pairEnergy hG T) hK hKU hXprog hΦ.prog hρA hψ
  have hLeq := HRS.localItoIntegral_eq_itoIntegral hW hL2
  have hMint : Integrable (HRS.itoIntegral P ℱ W (HRS.stopIntegrand Ψ ρA) T) P :=
    (HRS.memLp_two_itoIntegral hW hL2 T).integrable one_le_two
  have hMmean : ∫ ω, HRS.itoIntegral P ℱ W (HRS.stopIntegrand Ψ ρA) T ω ∂P = 0 :=
    HRS.integral_itoIntegral hW hL2 T
  -- pointwise inequality `M 1_{A ∩ {ρ ≤ T}} ≤ (M₀ + D T) + M_T`
  set B : Set Ω := A ∩ {ω | ρ ω ≤ (T : WithTop ℝ)} with hBdef
  have hBm : MeasurableSet B := (ℱ.le 0 _ (hAm 0)).inter (ℱ.le T _ (hρ T))
  have hPI : ∀ᵐ ω ∂P, B.indicator (fun _ => M) ω ≤
      (M₀ + D * T) + HRS.itoIntegral P ℱ W (HRS.stopIntegrand Ψ ρA) T ω := by
    filter_upwards [hI, hS, hLeq] with ω h1 h2 h3
    rw [← h3 T]
    by_cases hA : ω ∈ A
    · have hρAω := hρA_in ω hA
      by_cases hρT : ρ ω ≤ (T : WithTop ℝ)
      · obtain ⟨c, hc⟩ : ∃ c : ℝ, ρ ω = c :=
          ⟨(ρ ω).untop (ne_top_of_le_ne_top WithTop.coe_ne_top hρT), by simp⟩
        have hcT : c ≤ T := by rw [hc] at hρT; exact_mod_cast hρT
        have hc0' : 0 ≤ c := by have := hρ0 ω; rw [hc] at this; exact_mod_cast this
        have hB : ω ∈ B := ⟨hA, hρT⟩
        rw [Set.indicator_of_mem hB]
        have e1 := h1 hA c hc0' hcT hc.ge
        have e2 : Mart c ω = Mart T ω := by
          simp only [hMartdef]
          rw [h2 c, h2 T, HRS.stoppedProcess_apply_coe (hρAω.trans hc),
            HRS.stoppedProcess_apply_coe (hρAω.trans hc), min_self, min_eq_right hcT]
        have hE := hF4 ω hA.2 (hAO ω hA) c hc hcT
        have h3c : D * c ≤ D * T := mul_le_mul_of_nonneg_left hcT hD0
        linarith [hA.1]
      · have hB : ω ∉ B := fun h => hρT h.2
        rw [Set.indicator_of_notMem hB]
        have e1 := h1 hA T hT le_rfl (le_of_lt (not_le.1 hρT))
        have hZU : Z T ω ∈ noColl N :=
          hKU (hF2 ω (hAO ω hA) T hT (le_of_lt (not_le.1 hρT)))
        have := pairEnergy_nonneg hG0 hZU
        linarith [hA.1]
    · have hB : ω ∉ B := fun h => hA h.1
      rw [Set.indicator_of_notMem hB, h2 T, HRS.stoppedProcess_apply_coe (hρA_out ω hA),
        HRS.localItoIntegral_of_nonpos P ℱ W _ (by simp)]
      have : 0 ≤ D * T := mul_nonneg hD0 hT
      linarith
  have hint2 : Integrable (fun ω => (M₀ + D * T) +
      HRS.itoIntegral P ℱ W (HRS.stopIntegrand Ψ ρA) T ω) P := (integrable_const _).add hMint
  have hineq := integral_mono_ae (f := B.indicator (fun _ => M))
    ((integrable_const M).indicator hBm) hint2 hPI
  rw [integral_indicator_const _ hBm, integral_add (integrable_const _) hMint, hMmean,
    integral_const] at hineq
  simp only [probReal_univ, smul_eq_mul, one_mul, add_zero] at hineq
  have hBle : P.real B ≤ (M₀ + D * T) / M := by
    rw [le_div_iff₀ hMpos]; linarith
  calc P ({ω | pairEnergy G N (Y₀ ω) ≤ M₀ ∧ ‖(Y₀ ω).1‖ ≤ R₀} ∩ {ω | τ ω ≤ (T : WithTop ℝ)})
      ≤ P B := by
        refine measure_mono_ae ?_
        filter_upwards [hρτ] with ω hω hmem
        exact ⟨hmem.1, le_trans hω hmem.2⟩
    _ = ENNReal.ofReal (P.real B) := (ofReal_measureReal (measure_ne_top P B)).symm
    _ ≤ ENNReal.ofReal ((M₀ + D * T) / M) := ENNReal.ofReal_le_ofReal hBle

/-- **Non-explosion / non-collision for the force drift**: with `G ≥ 0` (off `0`) diverging at
`0` and `Fᵢ` bounded on bounded time intervals, the maximal collision-free lifetime is a.s.
infinite. -/
theorem ae_lifetime_eq_top_forceDrift (hW : HRS.IsBrownianFiltration P ℱ W) (hN : N ≠ 0)
    {ν : ℝ} (hν : 0 ≤ ν) (hG : IsPairPotential G KG) (hGm : Measurable G)
    (hG0 : ∀ x : Space, x ≠ 0 → 0 ≤ G x) (hGinf : Tendsto G (𝓝[≠] 0) atTop)
    {F : ℝ → PS N → Cfg N} (hbL : HRS.IsLocLipschitzDrift (noColl N) (forceDrift KG N F))
    (hFb : ∀ T : ℝ, ∃ CF, 0 ≤ CF ∧ ∀ s ∈ Icc 0 T, ∀ y i, ‖F s y i‖ ≤ CF)
    {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) (hY₀U : ∀ ω, Y₀ ω ∈ noColl N)
    {τ : Ω → WithTop ℝ}
    (hmax : ∀ (τ' : Ω → WithTop ℝ) (Y' : ℝ → Ω → PS N),
      HRS.IsAdditiveSDESolution P ℱ W (forceDrift KG N F) (noiseVec N ν) Y₀ τ' Y' →
      (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' ω → Y' t ω ∈ noColl N) →
      ∀ᵐ ω ∂P, τ' ω ≤ τ ω) :
    ∀ᵐ ω ∂P, τ ω = ⊤ := by
  have key : ∀ M₀ R₀ T : ℕ, P ({ω | pairEnergy G N (Y₀ ω) ≤ M₀ ∧ ‖(Y₀ ω).1‖ ≤ R₀} ∩
      {ω | τ ω ≤ ((T : ℝ) : WithTop ℝ)}) = 0 := by
    intro M₀ R₀ T
    obtain ⟨CF, hCF, hF⟩ := hFb T
    have ha : 0 ≤ (M₀ : ℝ) + 3 * ν * T := by positivity
    have hc : 0 ≤ CF * Real.sqrt (2 * N) * T := by positivity
    have hb : ∀ n : ℕ, P ({ω | pairEnergy G N (Y₀ ω) ≤ M₀ ∧ ‖(Y₀ ω).1‖ ≤ R₀} ∩
        {ω | τ ω ≤ ((T : ℝ) : WithTop ℝ)}) ≤ ENNReal.ofReal
          (((M₀ : ℝ) + 3 * ν * T + CF * Real.sqrt (2 * N) * T) / ((M₀ : ℝ) + n + 1)) := by
      intro n
      have hm1 : (1 : ℝ) ≤ (M₀ : ℝ) + n + 1 := by
        linarith [(Nat.cast_nonneg M₀ : (0 : ℝ) ≤ M₀), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have hlt : (M₀ : ℝ) < ((M₀ : ℝ) + n + 1) ^ 2 := by
        nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      refine (measure_pairEnergy_event_le hW hN hν hG hGm hG0 hGinf hbL (T := T)
        (Nat.cast_nonneg _) hCF hF hY₀ hY₀U hmax (Nat.cast_nonneg _) hlt).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hs : Real.sqrt (2 * N * ((M₀ : ℝ) + n + 1) ^ 2) =
          Real.sqrt (2 * N) * ((M₀ : ℝ) + n + 1) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
      rw [hs, div_le_div_iff₀ (by positivity) (by positivity)]
      set m : ℝ := (M₀ : ℝ) + n + 1 with hm
      set A : ℝ := (M₀ : ℝ) + 3 * ν * T with hA
      set c : ℝ := CF * Real.sqrt (2 * N) * T with hcdef
      have e : ((M₀ : ℝ) + (3 * ν + CF * (Real.sqrt (2 * N) * m)) * T) = A + c * m := by
        rw [hA, hcdef]; ring
      rw [e]
      have hmm : m ≤ m ^ 2 := by nlinarith [hm1]
      have h1 : A * m ≤ A * m ^ 2 := mul_le_mul_of_nonneg_left hmm ha
      have h2 : (A + c) * m ^ 2 = A * m ^ 2 + c * m * m := by ring
      have h3 : (A + c * m) * m = A * m + c * m * m := by ring
      rw [h2, h3]
      linarith
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal
        (((M₀ : ℝ) + 3 * ν * T + CF * Real.sqrt (2 * N) * T) / ((M₀ : ℝ) + n + 1)))
        atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop ?_)
      refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
      linarith [(Nat.cast_nonneg M₀ : (0 : ℝ) ≤ M₀)]
    exact le_antisymm (ge_of_tendsto' hlim hb) bot_le
  rw [ae_iff]
  refine measure_mono_null (t := ⋃ M₀ : ℕ, ⋃ R₀ : ℕ, ⋃ T : ℕ,
    {ω | pairEnergy G N (Y₀ ω) ≤ M₀ ∧ ‖(Y₀ ω).1‖ ≤ R₀} ∩ {ω | τ ω ≤ ((T : ℝ) : WithTop ℝ)}) ?_
    (measure_iUnion_null fun M₀ => measure_iUnion_null fun R₀ => measure_iUnion_null fun T =>
      key M₀ R₀ T)
  intro ω hω
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 hω
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨⌈pairEnergy G N (Y₀ ω)⌉₊, ⌈‖(Y₀ ω).1‖⌉₊, ⌈c⌉₊, ⟨Nat.le_ceil _, Nat.le_ceil _⟩, ?_⟩
  rw [← hc]
  exact WithTop.coe_le_coe.2 (Nat.le_ceil c)

/-! ### The auxiliary system `eq:aux` -/

variable {ψ : Space → ℝ} {ξ : ℝ → ℝ} {a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}

theorem measurable_potentialLocal (hψ : IsRadialMollifier ψ) (ha : 0 < a) :
    Measurable (potentialLocal ψ a) := by
  unfold potentialLocal coulombPotential
  exact measurable_norm.inv.sub (hψ.contDiff_potentialSmooth ha).continuous.measurable

/-- `|Fᵢ| = |E(s,Xᵢ) + cᵢ| ≤ sup_{[0,T]}|E| + 2 sup_{[0,T]} b` (the corresponding source passage, the corresponding source passage). -/
theorem exists_bound_auxForcing (hξ : IsClipProfile ξ) (hb : Continuous b)
    (hbpos : ∀ s, 0 < b s) (hEb : ∀ T : ℝ, ∃ C, ∀ s ∈ Icc 0 T, ∀ x, ‖E s x‖ ≤ C) (T : ℝ) :
    ∃ CF, 0 ≤ CF ∧ ∀ s ∈ Icc 0 T, ∀ (y : PS N) (i : Fin N),
      ‖E s (y.1 i) + clipTerm ψ ξ a b E N s y.1 i‖ ≤ CF := by
  obtain ⟨C, hC⟩ := hEb T
  obtain ⟨B, hB⟩ := (isCompact_Icc.image hb).bddAbove
  refine ⟨max C 0 + 2 * max B 0, by positivity, fun s hs y i => ?_⟩
  have h1 := hC s hs (y.1 i)
  have h2 := norm_clipTerm_le (ψ := ψ) hξ (hbpos s) E a N y.1 i
  have h3 : b s ≤ B := hB ⟨s, hs, rfl⟩
  calc ‖E s (y.1 i) + clipTerm ψ ξ a b E N s y.1 i‖
      ≤ ‖E s (y.1 i)‖ + ‖clipTerm ψ ξ a b E N s y.1 i‖ := norm_add_le _ _
    _ ≤ max C 0 + 2 * max B 0 := by
        linarith [le_max_left C 0, le_max_left B 0]

/-- **Non-explosion / non-collision for `eq:aux`** (the corresponding source passage): the maximal collision-free
lifetime of the auxiliary system is a.s. infinite, for `N ≥ 1`, `ν ≥ 0`, `a > 0`, a continuous
positive threshold `b`, and a prescribed field bounded on bounded time intervals. -/
theorem aux_lifetime_eq_top (hW : HRS.IsBrownianFiltration P ℱ W) (hN : N ≠ 0)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (ha : 0 < a) (hb : Continuous b)
    (hbpos : ∀ s, 0 < b s) (hE : IsLipSpaceField E)
    (hEb : ∀ T : ℝ, ∃ C, ∀ s ∈ Icc 0 T, ∀ x, ‖E s x‖ ≤ C) {ν : ℝ} (hν : 0 ≤ ν)
    {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) (hY₀U : ∀ ω, Y₀ ω ∈ noColl N)
    {τ : Ω → WithTop ℝ}
    (hmax : ∀ (τ' : Ω → WithTop ℝ) (Y' : ℝ → Ω → PS N),
      HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b E N) (noiseVec N ν) Y₀ τ' Y' →
      (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ' ω → Y' t ω ∈ noColl N) →
      ∀ᵐ ω ∂P, τ' ω ≤ τ ω) :
    ∀ᵐ ω ∂P, τ ω = ⊤ := by
  have hL := isLocLipschitzDrift_auxDrift hψ hξ ha hb hbpos hE N
  rw [auxDrift_eq_forceDrift] at hL hmax
  exact ae_lifetime_eq_top_forceDrift hW hN hν (isPairPotential_local hψ ha)
    (measurable_potentialLocal hψ ha) (fun x hx => hψ.potentialLocal_nonneg ha hx)
    (hψ.tendsto_potentialLocal_atTop ha) hL
    (exists_bound_auxForcing hξ hb hbpos hEb) hY₀ hY₀U hmax

/-- **Global collision-free strong existence for `eq:aux`** (the corresponding source passage): the maximal solution exists,
is collision-free before its lifetime, and its lifetime is a.s. infinite (every `N`; for `N = 0`
by the exit alternative). Pathwise uniqueness is `aux_pathwise_unique`. -/
theorem aux_exists_global (hW : HRS.IsBrownianFiltration P ℱ W) (hψ : IsRadialMollifier ψ)
    (hξ : IsClipProfile ξ) (ha : 0 < a) (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    (hE : IsLipSpaceField E) (hEb : ∀ T : ℝ, ∃ C, ∀ s ∈ Icc 0 T, ∀ x, ‖E s x‖ ≤ C)
    {ν : ℝ} (hν : 0 ≤ ν) (Y₀ : Ω → PS N) (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀)
    (hY₀U : ∀ ω, Y₀ ω ∈ noColl N) :
    ∃ (τ : Ω → WithTop ℝ) (Y : ℝ → Ω → PS N), IsStoppingTime ℱ τ ∧ (∀ᵐ ω ∂P, τ ω = ⊤) ∧
      HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b E N) (noiseVec N ν) Y₀ τ Y ∧
      (∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N) := by
  obtain ⟨τ, Y, hτ, hτpos, hsol, hYU, hexit, hmax⟩ :=
    aux_exists_maximal hW hψ hξ ha hb hbpos hE ν Y₀ hY₀ hY₀U
  refine ⟨τ, Y, hτ, ?_, hsol, hYU⟩
  rcases eq_or_ne N 0 with rfl | hN
  · refine Eventually.of_forall fun ω => ?_
    by_contra hne
    obtain ⟨t, -, -, ht⟩ := hexit ω (lt_top_iff_ne_top.2 hne) univ
      (Set.subsingleton_of_subsingleton.isCompact) (fun _ _ i => i.elim0) 0 (hτpos ω)
    exact ht trivial
  · exact aux_lifetime_eq_top hW hN hψ hξ ha hb hbpos hE hEb hν hY₀ hY₀U hmax

/-- **Instance: the prescribed VP field** `E = clampField 1 f T` (advisory A4). Boundedness of
`E` is discharged by `Prescribed.vpField_isC1SpaceField`. -/
theorem aux_exists_global_vpField (hW : HRS.IsBrownianFiltration P ℱ W) {T : ℝ} (hT : 0 ≤ T)
    {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ} (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f) (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ)
    (ha : 0 < a) (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {ν : ℝ} (hν : 0 ≤ ν)
    (Y₀ : Ω → PS N) (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) (hY₀U : ∀ ω, Y₀ ω ∈ noColl N) :
    ∃ (τ : Ω → WithTop ℝ) (Y : ℝ → Ω → PS N), IsStoppingTime ℱ τ ∧ (∀ᵐ ω ∂P, τ ω = ⊤) ∧
      HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ a b (clampField 1 f T) N) (noiseVec N ν)
        Y₀ τ Y ∧
      (∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N) := by
  obtain ⟨DE, hDE, -, ⟨M, -, hM⟩, -⟩ := Prescribed.vpField_isC1SpaceField hT hf hfs
  exact aux_exists_global hW hψ hξ ha hb hbpos hDE.toIsLipSpaceField
    (fun _ => ⟨M, fun s _ x => hM s x⟩) hν Y₀ hY₀ hY₀U

end TerminalFieldCoulomb.Hierarchy
