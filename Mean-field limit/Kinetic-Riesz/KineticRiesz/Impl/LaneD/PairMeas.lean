module

public import KineticRiesz.Impl.LaneD.PairForward
public import KineticRiesz.Impl.LaneD.PairScale

/-!
# th:failure (i), I1-pos step F2 (part of Fi3b): continuity of the central phase on a compact set

Author: worker-D. Reviewer: worker-B. Plan: Workers/D/I1POS_PLAN.txt (session 13, F2); route PRD-55.

On the compact parameter set `Kk` (`p ∈ Kp`, `η ∈ [a,b] ⊂ (0,1)`, orthonormal `(A,B)`, `u₀ ∈ Ku`),
`k ↦ q = (p, n₋, n₊, u₀)` is continuous and injective, hence a closed embedding of the compact
space `Kk`; `centralOne ∘ qParam` is Lipschitz on `Kk` (F1). So `centralOne` is continuous on
`Q' = qParam '' Kk`, and it is a.e. measurable for every measure carried by `Q'`.

* `centralOne_qParam`: `centralOne (qParam k) = w 0 0` for the `N = 1` orbit of `k`;
* `continuousOn_centralOne`, `aemeasurable_centralOne`;
* `central_inverse_lip_Q`: Lipschitz left inverse on `Q'` (L4 restated on `q`).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.PairMeas

open MeasureTheory Set Metric Topology KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneD.PairSection KineticRiesz.Impl.LaneD.PairInverse
open KineticRiesz.Impl.LaneD.PairForward KineticRiesz.Impl.LaneD.PairScale

/-- The compact parameter set. -/
@[expose] def kSet (d : ℕ) (Kp Ku : Set ℝ) (a b : ℝ) : Set (PairParam d) :=
  (Kp ×ˢ (Icc a b ×ˢ (sphere (0 : Pos d) 1 ×ˢ (sphere (0 : Pos d) 1 ×ˢ Ku)))) ∩
    {k | inner ℝ k.2.2.1 k.2.2.2.1 = (0 : ℝ)}

variable {d : ℕ} {s lam : ℝ}

theorem isCompact_kSet {Kp Ku : Set ℝ} (hKp : IsCompact Kp) (hKu : IsCompact Ku) (a b : ℝ) :
    IsCompact (kSet d Kp Ku a b) :=
  (hKp.prod (isCompact_Icc.prod ((isCompact_sphere _ _).prod
    ((isCompact_sphere _ _).prod hKu)))).inter_right
    (isClosed_eq (by fun_prop) continuous_const)

theorem mem_kSet {Kp Ku : Set ℝ} {a b : ℝ} {k : PairParam d} :
    k ∈ kSet d Kp Ku a b ↔ k.1 ∈ Kp ∧ k.2.1 ∈ Icc a b ∧ ‖k.2.2.1‖ = 1 ∧ ‖k.2.2.2.1‖ = 1 ∧
      k.2.2.2.2 ∈ Ku ∧ inner ℝ k.2.2.1 k.2.2.2.1 = (0 : ℝ) := by
  simp only [kSet, mem_inter_iff, mem_prod, mem_sphere_zero_iff_norm, mem_ofPred_eq]
  tauto

theorem domain_of_mem_kSet (hs : 0 < s) {Kp Ku : Set ℝ} (hKp : Kp ⊆ Ioi 0) {a b : ℝ} (ha : 0 < a)
    (hb : b < 1) {k : PairParam d} (hk : k ∈ kSet d Kp Ku a b) : IsPairParamDomain s k := by
  obtain ⟨hp, he, hA, hB, -, hAB⟩ := mem_kSet.1 hk
  exact ⟨hKp hp, fun _ => ⟨ha.trans_le he.1, he.2.trans_lt hb⟩, fun h => absurd h hs.ne', hA, hB,
    hAB⟩

/-- Bounds of the box from the compact sets (N4: only the text's `Kp ⊆ Ioi 0`, compactness). -/
theorem exists_box {Kp Ku : Set ℝ} (hKp : IsCompact Kp) (hKp0 : Kp ⊆ Ioi 0) (hKu : IsCompact Ku) :
    ∃ pmin pmax U : ℝ, 0 < pmin ∧ Kp ⊆ Icc pmin pmax ∧ ∀ u ∈ Ku, |u| ≤ U := by
  obtain ⟨pmax, hpmax⟩ := hKp.bddAbove
  obtain ⟨U, hU⟩ := hKu.isBounded.exists_norm_le
  rcases Kp.eq_empty_or_nonempty with h | h
  · exact ⟨1, pmax, U, one_pos, by simp [h], fun u hu => by simpa using hU u hu⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := hKp.exists_isMinOn h continuousOn_id
    exact ⟨x₀, pmax, U, hKp0 hx₀, fun x hx => ⟨hmin hx, hpmax hx⟩,
      fun u hu => by simpa using hU u hu⟩

/-- The `N = 1` central phase at `q = qParam k` is the time-`0` phase of the orbit of `k`. -/
theorem centralOne_qParam (hs : 0 < s) (hlam : 0 < lam) {k : PairParam d}
    (hk : IsPairParamDomain s k) :
    ∃ w, IsPairOrbit s lam 1 k w ∧ centralOne d s lam (qParam s k) = w 0 0 := by
  obtain ⟨w, hw⟩ := exists_isPairOrbit hs.le hlam one_pos k hk
  have hex : ∃ z : Config d 2, ∃ k' : PairParam d, IsPairParamDomain s k' ∧
      k'.1 = (qParam s k).1 ∧ pairNMinus s k' = (qParam s k).2.1 ∧
      pairNPlus s k' = (qParam s k).2.2.1 ∧ k'.2.2.2.2 = (qParam s k).2.2.2 ∧
      ∃ w, IsPairOrbit s lam 1 k' w ∧ w 0 = z :=
    ⟨w 0, k, hk, rfl, rfl, rfl, rfl, w, hw, rfl⟩
  obtain ⟨k', hk', h1, hm, hp, hu, w', hw', hz⟩ := Classical.choose_spec hex
  have hkk : k' = k := PairUnique.pairParam_eq hs.le hk' hk h1 hm hp hu
  subst hkk
  refine ⟨w', hw', ?_⟩
  simp only [centralOne, hex, ↓reduceDIte]
  rw [← hz]

/-- `centralOne` is continuous on `Q' = qParam '' Kk`. -/
theorem continuousOn_centralOne (hs : 0 < s) (hlam : 0 < lam) {Kp Ku : Set ℝ}
    (hKp : IsCompact Kp) (hKp0 : Kp ⊆ Ioi 0) (hKu : IsCompact Ku) {a b : ℝ} (ha : 0 < a)
    (hb : b < 1) :
    ContinuousOn (centralOne d s lam) (qParam s '' kSet d Kp Ku a b) := by
  obtain ⟨pmin, pmax, U, hpmin, hKpI, hKuU⟩ := exists_box hKp hKp0 hKu
  obtain ⟨Lf, hLf⟩ := central_fwd_lip (d := d) (lam := lam) (N := 1) hs hlam one_pos
    (pmax := pmax) (U := U) hpmin ha hb
  set K := kSet d Kp Ku a b
  have hK := isCompact_kSet (d := d) hKp hKu a b
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  set e : K → ℝ × Pos d × Pos d × ℝ := fun k => qParam s k.1
  have hlipq : ∀ k k' : K, dist (e k) (e k') ≤
      (2 * (Real.pi / 2 / (a * (1 - b) ^ 2)) + 2) * dist k k' := fun k k' => by
    obtain ⟨-, he, hA, hB, -, -⟩ := mem_kSet.1 k.2
    obtain ⟨-, he', -, -, -, -⟩ := mem_kSet.1 k'.2
    exact qParam_lip hs ha hb he he' hA hB
  have he : Continuous e :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (2 * (Real.pi / 2 / (a * (1 - b) ^ 2)) + 2))
      fun k k' => (hlipq k k').trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)).continuous
  have hinj : Function.Injective e := fun k k' h => by
    have hk := domain_of_mem_kSet hs hKp0 ha hb k.2
    have hk' := domain_of_mem_kSet hs hKp0 ha hb k'.2
    simp only [e, qParam, Prod.mk.injEq] at h
    exact Subtype.ext (PairUnique.pairParam_eq hs.le hk hk' h.1 h.2.1 h.2.2.1 h.2.2.2)
  have hemb := (he.isClosedEmbedding hinj).isInducing
  have himg : e '' univ = qParam s '' K := by
    ext q; simp [e]
  rw [← himg, hemb.continuousOn_image_iff, continuousOn_univ]
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal Lf) fun k k' => ?_).continuous
  have hk := domain_of_mem_kSet hs hKp0 ha hb k.2
  have hk' := domain_of_mem_kSet hs hKp0 ha hb k'.2
  obtain ⟨hp, he1, -, -, hu, -⟩ := mem_kSet.1 k.2
  obtain ⟨hp', he1', -, -, hu', -⟩ := mem_kSet.1 k'.2
  obtain ⟨w, hw, hcw⟩ := centralOne_qParam hs hlam hk
  obtain ⟨w', hw', hcw'⟩ := centralOne_qParam hs hlam hk'
  have := hLf k.1 k'.1 w w' hk hk' hw hw' (hKpI hp) he1 (hKuU _ hu) (hKpI hp') he1' (hKuU _ hu')
  simp only [Function.comp_apply, e, hcw, hcw']
  exact this.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal Lf) dist_nonneg)

theorem continuousOn_qParam (hs : 0 < s) {Kp Ku : Set ℝ} {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ContinuousOn (qParam (d := d) s) (kSet d Kp Ku a b) := by
  have hL : LipschitzOnWith (Real.toNNReal (2 * (Real.pi / 2 / (a * (1 - b) ^ 2)) + 2))
      (qParam (d := d) s) (kSet d Kp Ku a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun k hk k' hk' => ?_
    obtain ⟨-, he, hA, hB, -, -⟩ := mem_kSet.1 hk
    obtain ⟨-, he', -, -, -, -⟩ := mem_kSet.1 hk'
    exact (qParam_lip hs ha hb he he' hA hB).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
  exact hL.continuousOn

theorem isCompact_Q (hs : 0 < s) {Kp Ku : Set ℝ} (hKp : IsCompact Kp) (hKu : IsCompact Ku)
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) : IsCompact (qParam (d := d) s '' kSet d Kp Ku a b) :=
  (isCompact_kSet hKp hKu a b).image_of_continuousOn (continuousOn_qParam hs ha hb)

/-- `centralOne` is a.e. measurable for every measure carried by `Q'`. -/
theorem aemeasurable_centralOne (hs : 0 < s) (hlam : 0 < lam) {Kp Ku : Set ℝ}
    (hKp : IsCompact Kp) (hKp0 : Kp ⊆ Ioi 0) (hKu : IsCompact Ku) {a b : ℝ} (ha : 0 < a)
    (hb : b < 1) {μ : Measure (ℝ × Pos d × Pos d × ℝ)}
    (hμ : ∀ᵐ q ∂μ, q ∈ qParam s '' kSet d Kp Ku a b) :
    AEMeasurable (centralOne d s lam) μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem hμ]
  exact (continuousOn_centralOne hs hlam hKp hKp0 hKu ha hb).aemeasurable
    (isCompact_Q hs hKp hKu ha hb).isClosed.measurableSet

/-- L4 on `Q'`: `|q - q'| ≤ L |centralOne q - centralOne q'|`. -/
theorem central_inverse_lip_Q (hs : 0 < s) (hlam : 0 < lam) {Kp Ku : Set ℝ}
    (hKp : IsCompact Kp) (hKp0 : Kp ⊆ Ioi 0) (hKu : IsCompact Ku) {a b : ℝ} (ha : 0 < a)
    (hb : b < 1) :
    ∃ L : ℝ, ∀ q ∈ qParam (d := d) s '' kSet d Kp Ku a b, ∀ q' ∈ qParam s '' kSet d Kp Ku a b,
      dist q q' ≤ L * dist (centralOne d s lam q) (centralOne d s lam q') := by
  obtain ⟨pmin, pmax, U, hpmin, hKpI, hKuU⟩ := exists_box hKp hKp0 hKu
  obtain ⟨L, hL⟩ := central_inverse_lip (d := d) (lam := lam) (N := 1) hs hlam one_pos
    (pmax := pmax) (U := U) hpmin ha hb
  refine ⟨L, ?_⟩
  rintro _ ⟨k, hkK, rfl⟩ _ ⟨k', hkK', rfl⟩
  have hk := domain_of_mem_kSet hs hKp0 ha hb hkK
  have hk' := domain_of_mem_kSet hs hKp0 ha hb hkK'
  obtain ⟨hp, he, -, -, hu, -⟩ := mem_kSet.1 hkK
  obtain ⟨hp', he', -, -, hu', -⟩ := mem_kSet.1 hkK'
  obtain ⟨w, hw, hcw⟩ := centralOne_qParam hs hlam hk
  obtain ⟨w', hw', hcw'⟩ := centralOne_qParam hs hlam hk'
  rw [hcw, hcw']
  exact hL k k' w w' hk hk' hw hw' (hKpI hp) he (hKuU _ hu) (hKpI hp') he' (hKuU _ hu')

end KineticRiesz.Impl.LaneD.PairMeas
