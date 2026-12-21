module

public import KineticRiesz.LaneG.FailureTripleData
public import KineticRiesz.LaneG.FailureDataReg

/-!
# th:failure (i), Fi8b part (1): admissible AND regular triple bundle, CONDITIONAL on I1-tri v2

Author: worker-D. Reviewer: worker-B. Owner of th:failure: G.

`exists_isFailData_reg_triple_of_I1tri` is a CONDITIONAL helper (distinct name; never a provider, never
counted): its premise `hI1` is byte-identical to the premise of the staged
`KineticRiesz.Impl.LaneG.Failure.exists_isFailData_triple_of_I1tri` (I1-tri v2, accepted LANES 27), and its
conclusion is the body of the IsFailData1Reg burden (STATEMENT_DECISIONS §IsFailData1Reg, c5eb1da4):
`0 < s → s < 1 → ∃ δ : FailData 1, IsFailData 1 s δ ∧ IsFailData1Reg 1 s δ`.

Provenance: the construction is copied from the staged proof of `exists_isFailData_triple_of_I1tri`
(author G, FailureTripleData.lean) by Workers/D/tools/gen_FailRegTriple.py. New part (source l.6038-6040,
6128-6138): on `tsupport χ` the limiting velocity `tripleU s (meanZeroLift Y)` equals `Um (meanZeroLift Y)`
(`htU`), and `Um` is continuous on `V ⊇ meanZeroLift '' tsupport χ`.
Fi8b part (2) (unconditional) is this lemma applied to the I1-tri v2 proof (Fi6-Fi8).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.FailRegTriple

open MeasureTheory Set Metric Filter Topology KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

/-- Fi8b(1) (CONDITIONAL on I1-tri v2; never a provider): an admissible bundle on the triple range with
`tripleU` continuous on the support of the central-phase density. -/
theorem exists_isFailData_reg_triple_of_I1tri {s : ℝ}
    (hI1 : 0 < s → s < 1 →
      ∃ V ∈ 𝓝 (tripleRef (⟨0, Nat.one_pos⟩ : Fin 1)), ∃ Up Um : Config 1 3 → Fin 3 → Pos 1,
        ContinuousOn Up V ∧ ContinuousOn Um V ∧
        (∀ X ∈ V, IsMeanZero X → ∀ w, IsTripleOrbit s 1 1 X w → ∀ a,
          Tendsto (fun t => (w t a).2) atTop (𝓝 (Up X a)) ∧
          Tendsto (fun t => (w t a).2) atBot (𝓝 (Um X a))) ∧
        (∀ X ∈ V, (fun a => ((X a).1, -(X a).2)) ∈ V →
          Um (fun a => ((X a).1, -(X a).2)) = fun a => -Up X a) ∧
        ∀ W ∈ 𝓝 (tripleRef (⟨0, Nat.one_pos⟩ : Fin 1)), ∃ X₀ ∈ W, IsMeanZero X₀ ∧
          (∀ a, (X₀ a).2 = 0) ∧ ∀ a b, Up X₀ a ≠ -Up X₀ b) :
    0 < s → s < 1 → ∃ δ : FailData 1, IsFailData 1 s δ ∧ IsFailData1Reg 1 s δ := by
  intro hs0 hs1
  have hs : (0 < s ∧ s < ((1 : ℕ) : ℝ)) ∨ (s = 0 ∧ 2 ≤ 1) := Or.inl ⟨hs0, by rw [Nat.cast_one]; exact hs1⟩
  clear hs0 hs1
  have hs' := hs
  rcases hs with ⟨hs0, hs1⟩ | ⟨_, h21⟩
  swap; · norm_num at h21
  rw [Nat.cast_one] at hs1
  obtain ⟨V, hV, Up, Um, -, hUmc, hlim, hrev, hX0⟩ := hI1 hs0 hs1
  -- the `lem_perturb` neighbourhood and orbit existence there
  have hUspec := Classical.choose_spec ((lem_perturb 1 s hs').2 rfl)
  have hU : tripleNbhd 1 s = Classical.choose ((lem_perturb 1 s hs').2 rfl) := by
    have hc : ((0 < s ∧ s < ((1 : ℕ) : ℝ)) ∨ (s = 0 ∧ 2 ≤ 1)) ∧ 1 = 1 := ⟨hs', rfl⟩
    simp only [tripleNbhd, hc, and_self, ↓reduceDIte]
  set U := tripleNbhd 1 s with hUdef
  have hUn : U ∈ 𝓝 (tripleRef (⟨0, Nat.one_pos⟩ : Fin 1)) := by rw [hU]; exact hUspec.1
  have hsinv : 1 < 1 / s := by rw [lt_one_div one_pos hs0]; simpa using hs1
  have hDH : (0 < s → 1 / ((1 : ℕ) : ℝ) < (2 + 1 / s) / 3 ∧ (2 + 1 / s) / 3 < (1 + 2 / s) / 3 ∧
      (1 + 2 / s) / 3 < 1 / s) ∧ (s = 0 → (2 + 1 / s) / 3 = 3 ∧ (1 + 2 / s) / 3 = 1000) := by
    refine ⟨fun _ => ?_, fun h => absurd h hs0.ne'⟩
    have e2 : 2 / s = 2 * (1 / s) := by ring
    rw [Nat.cast_one, e2]
    refine ⟨by linarith, by linarith, by linarith⟩
  have horb : ∀ X ∈ U, IsMeanZero X → ∃ w, IsTripleOrbit s 1 1 X w := by
    intro X hX hmzX
    rw [hU] at hX
    exact (hUspec.2 1 one_pos _ _ hDH 1 1 1 3 1 1 1 one_pos one_pos one_pos (by norm_num)
      (fun h => absurd h hs0.ne') {X} isCompact_singleton (singleton_subset_iff.2 hX)
      (fun Y hY => by rw [mem_singleton_iff.1 hY]; exact hmzX)).1 1 one_pos X rfl
  have hkey : ∀ (X : Config 1 3) w, IsTripleOrbit s 1 1 X w ↔ IsGroupOrbit s 1 w ∧ w 0 = X := by
    intro X w; simp [IsTripleOrbit]
  have htU : ∀ X ∈ U, X ∈ V → IsMeanZero X → ∀ a, tripleU s X a = Um X a := by
    intro X hXU hXV hmzX a
    obtain ⟨w, hw⟩ := horb X hXU hmzX
    have hex : ∃ w : ℝ → Config 1 3, IsGroupOrbit s 1 w ∧ w 0 = X := ⟨w, (hkey X w).1 hw⟩
    have hg : groupOrbitOf s 1 X = Classical.choose hex := by
      simp only [groupOrbitOf, hex, ↓reduceDIte]
    show limUnder atBot (fun t => (groupOrbitOf s 1 X t a).2) = Um X a
    rw [hg]
    exact ((hlim X hXV hmzX _ ((hkey X _).2 (Classical.choose_spec hex)) a).2).limUnder_eq
  -- the displaced phase
  have hW : interior V ∩ interior U ∈ 𝓝 (tripleRef (⟨0, Nat.one_pos⟩ : Fin 1)) :=
    inter_mem (interior_mem_nhds.2 hV) (interior_mem_nhds.2 hUn)
  obtain ⟨X₀, ⟨hX₀V, hX₀U⟩, hmz₀, hvel₀, hne⟩ := hX0 _ hW
  have hrev₀ : velRev X₀ = X₀ := by
    funext a; refine Prod.ext rfl ?_; simp [velRev, hvel₀ a]
  have hUm₀ : Um X₀ = fun a => -Up X₀ a := by
    have h := hrev X₀ (interior_subset hX₀V) (by
      show velRev X₀ ∈ V; rw [hrev₀]; exact interior_subset hX₀V)
    rwa [show (fun a => ((X₀ a).1, -(X₀ a).2)) = X₀ from hrev₀] at h
  -- the separation `m`
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun p : Fin 3 × Fin 3 => ‖Um X₀ p.1 + Um X₀ p.2‖) with hmdef
  have hm : 0 < m := by
    refine (Finset.lt_inf'_iff _).2 fun p _ => norm_pos_iff.2 fun h => hne p.1 p.2 ?_
    rw [hUm₀] at h
    simp only at h
    rw [← neg_add, neg_eq_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hmle : ∀ a b, m ≤ ‖Um X₀ a + Um X₀ b‖ := fun a b =>
    Finset.inf'_le (fun p : Fin 3 × Fin 3 => ‖Um X₀ p.1 + Um X₀ p.2‖) (Finset.mem_univ (a, b))
  -- the neighbourhood of `X₀` carrying the support
  have hUmX₀ : ContinuousAt Um X₀ := hUmc.continuousAt (mem_interior_iff_mem_nhds.1 hX₀V)
  set Nb : Set (Config 1 3) := interior V ∩ interior U ∩ Um ⁻¹' ball (Um X₀) (m / 4) with hNb
  have hNb0 : Nb ∈ 𝓝 X₀ :=
    inter_mem (inter_mem (isOpen_interior.mem_nhds hX₀V) (isOpen_interior.mem_nhds hX₀U))
      (hUmX₀.preimage_mem_nhds (ball_mem_nhds _ (by positivity)))
  set Nb' : Set (Config 1 3) := Nb ∩ velRev ⁻¹' Nb with hNb'
  have hNb'0 : Nb' ∈ 𝓝 X₀ :=
    inter_mem hNb0 (continuous_velRev.continuousAt.preimage_mem_nhds (by rwa [hrev₀]))
  set Y₀ : Config 1 2 := ![X₀ 0, X₀ 1] with hY₀
  have hmzY₀ : meanZeroLift Y₀ = X₀ := meanZeroLift_of_isMeanZero hmz₀
  have hY0n : meanZeroLift ⁻¹' Nb' ∈ 𝓝 Y₀ :=
    continuous_meanZeroLift.continuousAt.preimage_mem_nhds (by rwa [hmzY₀])
  obtain ⟨f, hfs, hfc, hfd, hfr, hf1⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) hY0n
  have hf0 : ∀ Y, 0 ≤ f Y := fun Y => (hfr (mem_range_self Y)).1
  have hfcont : Continuous f := hfd.continuous
  have hop : (volume : Measure (Config 1 2)).IsOpenPosMeasure := by
    rw [volume_pi]; exact Measure.pi.isOpenPosMeasure _
  have hfoc : IsFiniteMeasureOnCompacts (volume : Measure (Config 1 2)) := by
    rw [volume_pi]; exact Measure.pi.isFiniteMeasureOnCompacts _
  have hIf : 0 < ∫ Y, f Y :=
    hfcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hfc hf0 (x := Y₀) (by rw [hf1]; norm_num)
  have hinv : Function.Involutive (velRev (d := 1) (N := 2)) := velRev_velRev
  have hemb : MeasurableEmbedding (velRev (d := 1) (N := 2)) :=
    (MeasurableEquiv.mk (hinv.toPerm _) continuous_velRev.measurable
      continuous_velRev.measurable).measurableEmbedding
  have hfrev : ∫ Y, f (velRev Y) = ∫ Y, f Y := measurePreserving_velRev.integral_comp hemb f
  -- χ: reversal-symmetrised normalised bump
  set c : ℝ := (2 * ∫ Y, f Y)⁻¹ with hc
  have hcpos : 0 < c := inv_pos.2 (by positivity)
  set χ : Config 1 2 → ℝ := fun Y => c * (f Y + f (velRev Y)) with hχ
  have hχ0 : ∀ Y, 0 ≤ χ Y := fun Y => mul_nonneg hcpos.le (add_nonneg (hf0 _) (hf0 _))
  have hχd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ :=
    contDiff_const.mul (hfd.add (hfd.comp contDiff_velRev))
  have hfint : Integrable f := hfcont.integrable_of_hasCompactSupport hfc
  have hfrint : Integrable fun Y => f (velRev Y) :=
    (measurePreserving_velRev.integrable_comp_emb hemb).2 hfint
  have hχ1 : ∫ Y, χ Y = 1 := by
    simp only [hχ]
    rw [integral_const_mul, integral_add hfint hfrint, hfrev, hc, ← two_mul,
      inv_mul_cancel₀ (by positivity)]
  have hKc : IsClosed (tsupport f ∪ velRev ⁻¹' tsupport f) :=
    (isClosed_tsupport f).union ((isClosed_tsupport f).preimage continuous_velRev)
  have hsuppχ : tsupport χ ⊆ tsupport f ∪ velRev ⁻¹' tsupport f := by
    refine closure_minimal (fun Y hY => ?_) hKc
    by_contra hn
    simp only [mem_union, mem_preimage, not_or] at hn
    apply hY
    simp only [hχ, image_eq_zero_of_notMem_tsupport hn.1, image_eq_zero_of_notMem_tsupport hn.2,
      add_zero, mul_zero]
  have hχc : HasCompactSupport χ := by
    let Hm : Config 1 2 ≃ₜ Config 1 2 :=
      { toEquiv := hinv.toPerm _, continuous_toFun := continuous_velRev,
        continuous_invFun := continuous_velRev }
    have hK2 : IsCompact (velRev ⁻¹' tsupport f) := Hm.isCompact_preimage.2 hfc.isCompact
    exact (hfc.isCompact.union hK2).of_isClosed_subset (isClosed_tsupport _) hsuppχ
  have hmem : ∀ Y ∈ tsupport χ, meanZeroLift Y ∈ Nb := by
    intro Y hY
    rcases hsuppχ hY with h | h
    · exact (hfs h).1
    · have h2 := (hfs h).2
      simp only [mem_preimage] at h2
      rwa [meanZeroLift_velRev, velRev_velRev] at h2
  have hclose : ∀ Y ∈ tsupport χ, ∀ a, ‖tripleU s (meanZeroLift Y) a - Um X₀ a‖ < m / 4 := by
    intro Y hY a
    obtain ⟨⟨hV', hU'⟩, hb⟩ := hmem Y hY
    rw [htU _ (interior_subset hU') (interior_subset hV') (isMeanZero_meanZeroLift Y) a,
      ← dist_eq_norm]
    exact lt_of_le_of_lt (dist_le_pi_dist _ _ a) (mem_ball.1 hb)
  -- the bundle
  let δ : FailData 1 :=
    { rC := radDens 1 (m / 16), rP := radDens 1 (m / 16), ρC := m / 16, ρP := m / 16,
      π := fun _ => 0, g := fun _ => 0, ϑ := fun _ => 0, χ := χ,
      C₀ := max 1 (KineticRiesz.Impl.Deletion.delC₀ (radDens 1 (m / 16) 0 /
        ∫ x in Metric.closedBall (0 : Pos 1) (m / 16 / 2), radDens 1 (m / 16) ‖x‖) 1),
      R₀ := 2 * (m / 16) + 1, r := 0, ρ₄ := 0, c₄ := 0,
      D := (2 + 1 / s) / 3, H := (1 + 2 / s) / 3 }
  have hFU : ∀ u ∈ failUSupport δ s, ∃ a, ‖u - Um X₀ a‖ < m / 4 := by
    intro u hu
    simp only [failUSupport, show ¬ (2 ≤ 1) by norm_num, ↓reduceIte] at hu
    obtain ⟨Y, hY, a, rfl⟩ := hu
    exact ⟨a, hclose Y hY a⟩
  have hsep : ∀ u ∈ failUSupport δ s, ∀ u' ∈ failUSupport δ s, m / 2 < ‖u + u'‖ := by
    intro u hu u' hu'
    obtain ⟨a, ha⟩ := hFU u hu
    obtain ⟨b, hb⟩ := hFU u' hu'
    have h1 := hmle a b
    have h2 : Um X₀ a + Um X₀ b = (u + u') - (u - Um X₀ a) - (u' - Um X₀ b) := by abel
    have h3 := norm_sub_le ((u + u') - (u - Um X₀ a)) (u' - Um X₀ b)
    have h4 := norm_sub_le (u + u') (u - Um X₀ a)
    rw [← h2] at h3
    linarith
  have hκ : 0 < m / 16 := by positivity
  refine ⟨δ, ⟨hκ, hκ, contDiff_radDens_norm _, contDiff_radDens_norm _,
    fun x hx => radDens_pos hκ (norm_nonneg x) hx, fun x hx => radDens_eq_zero_of_le hκ hx,
    fun x hx => radDens_pos hκ (norm_nonneg x) hx, fun x hx => radDens_eq_zero_of_le hκ hx,
    integral_radDens_norm hκ, integral_radDens_norm hκ, fun hd => absurd hd (by norm_num),
    fun _ => ⟨hχd, hχ0, hχ1, hχc, ?_, ?_, ?_⟩, ?_, lt_of_lt_of_le one_pos (le_max_left _ _),
    show 2 * (m / 16) < 2 * (m / 16) + 1 by linarith,
    fun _ => ⟨radDens 1 (m / 16) 0, fun x => radDens_antitone le_rfl (norm_nonneg x),
      le_max_right _ _⟩,
    fun h => absurd h hs0.ne', fun h => hDH.1 h, fun h => absurd h hs0.ne'⟩, ?_⟩
  · rintro _ ⟨Y, hY, rfl⟩
    exact interior_subset (hmem Y hY).1.2
  · intro Y
    show χ (velRev Y) = χ Y
    simp only [hχ, velRev_velRev, add_comm]
  · intro u hu u' hu' h
    have := hsep u hu u' hu'
    rw [h, neg_add_cancel, norm_zero] at this
    linarith
  · intro C C' P P' u hu u' hu' hC hC' hP hP' heq
    have hC1 : ‖C‖ ≤ m / 16 := hC
    have hC2 : ‖C'‖ ≤ m / 16 := hC'
    have hP1 : ‖P‖ ≤ m / 16 := hP
    have hP2 : ‖P'‖ ≤ m / 16 := hP'
    rw [srcS_apply_of_lt_two (by norm_num)] at heq
    have h5 : u + u' = -(C + P + C' + P') := by
      rw [← sub_eq_zero]; rw [← sub_eq_zero] at heq; rw [← heq]; abel
    have h6 := hsep u hu u' hu'
    rw [h5, norm_neg] at h6
    have h7 : ‖C + P + C' + P'‖ ≤ ‖C‖ + ‖P‖ + ‖C'‖ + ‖P'‖ :=
      (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
        (add_le_add_left (norm_add_le _ _) _)) _)
    linarith
  · -- IsFailData1Reg: on `tsupport χ`, `tripleU s (meanZeroLift Y) = Um (meanZeroLift Y)`, `Um` continuous on `V`
    intro a
    have hcU : ContinuousOn (fun Y : Config 1 2 => Um (meanZeroLift Y) a) (tsupport χ) :=
      (continuous_apply a).comp_continuousOn (hUmc.comp continuous_meanZeroLift.continuousOn
        fun Y hY => interior_subset (hmem Y hY).1.1)
    refine hcU.congr fun Y hY => ?_
    obtain ⟨⟨hV', hU'⟩, -⟩ := hmem Y hY
    exact htU _ (interior_subset hU') (interior_subset hV') (isMeanZero_meanZeroLift Y) a


end KineticRiesz.Impl.LaneD.FailRegTriple
