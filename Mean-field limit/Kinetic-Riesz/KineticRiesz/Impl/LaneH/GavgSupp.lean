module

public import KineticRiesz.Impl.LaneH.GavgFlow
public import KineticRiesz.Impl.LaneH.GavgLeaf
public import KineticRiesz.Frozen.LaneH.IsUniqueSmoothSol
public import KineticRiesz.Frozen.LaneH.ParamLaw
public import KineticRiesz.Frozen.LaneH.SwapPhase

/-! # Lane H checked helpers: lem:gavg chain, node G5 (packet support and the velocity limits, l.7786-7790)
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidates, not anchors.
From the packet hypotheses of `lem_gavg_v3` (`hG`, `hUm`, `hUp`):
* `packet_flow_continuous`: every `Φ t` is continuous (via `charFlow_eq_flow`);
* `packet_support_transport`: `supp G_u ⊆ Φ_u(supp G₀)`;
* `continuousOn_of_flow_limit`: the uniform velocity limits are continuous on `supp G₀` ("continuity of the
  uniform velocity limit", l.7787-7788);
* `mem_support_map_densMeas`: a limit continuous on `supp G₀` maps `supp G₀` into the closed support of its law
  ("`D₋` is the image of the initial support", l.7787). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter Topology
open scoped ENNReal
open KineticRiesz KineticRiesz.LaneH

variable {d : ℕ} {s : ℝ}

/-- Every `Φ t` of the packet is continuous. -/
theorem packet_flow_continuous (hs : 0 < s ∧ s < d) {G : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d}
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ)
    (t : ℝ) : Continuous (Φ t) := by
  have ha : min t (-1) ≤ 0 := (min_le_right _ _).trans (by norm_num)
  have hb : (0 : ℝ) ≤ max t 1 := zero_le_one.trans (le_max_right _ _)
  have hab : min t (-1) < max t 1 := by
    have := min_le_right t (-1); have := le_max_right t 1; linarith
  obtain ⟨hU, hΦ⟩ := hG _ _ ha hb
  obtain ⟨Y, -, hYc, -, -, -, hΦY⟩ := charFlow_eq_flow (Or.inl hs) hab ha hb hU.1 hΦ
  have ht : t ∈ Icc (min t (-1)) (max t 1) := ⟨min_le_left _ _, le_max_left _ _⟩
  have e : Φ t = Y t := funext fun z => hΦY t ht z
  rw [e]
  exact hYc.comp (continuous_const.prodMk continuous_id)

/-- `supp G_u ⊆ Φ_u(supp G₀)` for every `u`. -/
theorem packet_support_transport (hs : 0 < s ∧ s < d) {G : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} (hG0c : HasCompactSupport (G 0))
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ)
    (u : ℝ) : ∀ z ∈ tsupport (G u), ∃ w ∈ tsupport (G 0), Φ u w = z := by
  have ha : min u (-1) ≤ 0 := (min_le_right _ _).trans (by norm_num)
  have hb : (0 : ℝ) ≤ max u 1 := zero_le_one.trans (le_max_right _ _)
  have hab : min u (-1) < max u 1 := by
    have := min_le_right u (-1); have := le_max_right u 1; linarith
  obtain ⟨hU, hΦ⟩ := hG _ _ ha hb
  obtain ⟨Y, Yi, hYc, -, hinv, hconst, hΦY⟩ := charFlow_eq_flow (Or.inl hs) hab ha hb hU.1 hΦ
  have hu : u ∈ Icc (min u (-1)) (max u 1) := ⟨min_le_left _ _, le_max_left _ _⟩
  have hYu : Continuous (Y u) := hYc.comp (continuous_const.prodMk continuous_id)
  have hcl : IsClosed (Y u '' tsupport (G 0)) := (hG0c.isCompact.image hYu).isClosed
  have hsub : tsupport (G u) ⊆ Y u '' tsupport (G 0) := closure_minimal (fun z hz => by
    refine ⟨Yi u z, subset_tsupport _ ?_, (hinv u).2 z⟩
    have h := hconst u hu (Yi u z)
    rw [(hinv u).2 z] at h
    rw [Function.mem_support, ← h]
    exact hz) hcl
  intro z hz
  obtain ⟨w, hw, rfl⟩ := hsub hz
  exact ⟨w, hw, hΦY u hu w⟩

/-- A uniform limit of continuous maps is continuous on the set. -/
theorem continuousOn_of_flow_limit {l : Filter ℝ} [l.NeBot] {Φ : ℝ → Phase d → Phase d}
    (hΦc : ∀ t, Continuous (Φ t)) {U : Phase d → Pos d} {T : Set (Phase d)}
    (hU : TendstoUniformlyOn (fun t z => (Φ t z).2) U l T) : ContinuousOn U T :=
  hU.continuousOn (Frequently.of_forall fun t =>
    (continuous_snd.comp (hΦc t)).continuousOn)

/-- If `φ` is continuous on `supp G₀` (`G₀ ≥ 0` continuous), it maps `supp G₀` into the support of
`φ_# (G₀ dz)`. -/
theorem mem_support_map_densMeas {G0 : Phase d → ℝ} (hG0c : Continuous G0) (hG0nn : ∀ z, 0 ≤ G0 z)
    {φ : Phase d → Pos d} (hφm : AEMeasurable φ (densMeas G0))
    (hφ : ContinuousOn φ (tsupport G0)) {w : Phase d} (hw : w ∈ tsupport G0) :
    φ w ∈ ((densMeas G0).map φ).support := by
  rw [Measure.mem_support_iff_forall]
  intro N hN
  obtain ⟨V, hVN, hVo, hwV⟩ := mem_nhds_iff.mp hN
  have hpre : φ ⁻¹' V ∈ 𝓝[tsupport G0] w := (hφ w hw).preimage_mem_nhdsWithin (hVo.mem_nhds hwV)
  obtain ⟨W, hWo, hwW, hWT⟩ := mem_nhdsWithin.mp hpre
  set O : Set (Phase d) := W ∩ {z | 0 < G0 z}
  have hOo : IsOpen O := hWo.inter (isOpen_lt continuous_const hG0c)
  have hOne : O.Nonempty := by
    have h1 := mem_closure_iff.mp hw W hWo hwW
    obtain ⟨z, hzW, hz⟩ := h1
    exact ⟨z, hzW, lt_of_le_of_ne (hG0nn z) (Ne.symm hz)⟩
  have hOsub : O ⊆ φ ⁻¹' V := fun z hz =>
    hWT ⟨hz.1, subset_tsupport _ (Function.mem_support.mpr hz.2.ne')⟩
  have hOpos : 0 < densMeas G0 O := by
    rw [pos_iff_ne_zero, densMeas, Ne, withDensity_apply_eq_zero'
      hG0c.measurable.ennreal_ofReal.aemeasurable]
    have he : {z | ENNReal.ofReal (G0 z) ≠ 0} ∩ O = O := by
      refine inter_eq_right.mpr fun z hz => ?_
      simp only [Set.mem_ofPred_eq, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact hz.2
    rw [he]
    exact (hOo.measure_pos volume hOne).ne'
  calc 0 < densMeas G0 O := hOpos
    _ ≤ densMeas G0 (φ ⁻¹' V) := measure_mono hOsub
    _ = (densMeas G0).map φ V := (Measure.map_apply_of_aemeasurable hφm hVo.measurableSet).symm
    _ ≤ (densMeas G0).map φ N := measure_mono hVN

/-- Generic support localisation: if every component's support point, in the scaled frame at time `uℓ`, lies
within `ε` of `supp G_u`, and every such point lands in the closed `K`, then `supp sol ⊆ K`. -/
theorem tsupport_sol_subset {L : ℕ} {ℓ u ε : ℝ} (hℓ : ℓ ≠ 0) {sol : Phase d → ℝ}
    {comp : Fin L → Phase d → ℝ} (hsum : ∀ z, sol z = (1 / (L : ℝ)) * ∑ j, comp j z)
    {Gu : Phase d → ℝ} (ϖ : Fin L → Pos d × Pos d)
    (hsupp : ∀ j, ∀ (y v : Pos d), comp j (ℓ • y, v) ≠ 0 → ∃ w ∈ tsupport Gu,
      ‖((y - ℓ⁻¹ • (ϖ j).1 - u • (ϖ j).2, v - (ϖ j).2) : Phase d) - w‖ ≤ ε)
    {K : Set (Phase d)} (hKc : IsClosed K)
    (hK : ∀ j, ∀ w ∈ tsupport Gu, ∀ e : Phase d, ‖e‖ ≤ ε →
      ((ϖ j).1 + (ℓ * u) • (ϖ j).2 + ℓ • (w.1 + e.1), (ϖ j).2 + (w.2 + e.2)) ∈ K) :
    tsupport sol ⊆ K := by
  refine closure_minimal (fun z hz => ?_) hKc
  have hz' : sol z ≠ 0 := hz
  rw [hsum] at hz'
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hz')
  have hzy : z = (ℓ • (ℓ⁻¹ • z.1), z.2) := by
    rw [smul_smul, mul_inv_cancel₀ hℓ, one_smul]
  rw [hzy] at hj
  obtain ⟨w, hw, hdist⟩ := hsupp j _ _ hj
  set e : Phase d := ((ℓ⁻¹ • z.1 - ℓ⁻¹ • (ϖ j).1 - u • (ϖ j).2, z.2 - (ϖ j).2) : Phase d) - w
  have hmem := hK j w hw e hdist
  have hwe : w + e = ((ℓ⁻¹ • z.1 - ℓ⁻¹ • (ϖ j).1 - u • (ϖ j).2, z.2 - (ϖ j).2) : Phase d) := by
    simp only [e]; abel
  have h1 : w.1 + e.1 = ℓ⁻¹ • z.1 - ℓ⁻¹ • (ϖ j).1 - u • (ϖ j).2 := by
    rw [← Prod.fst_add, hwe]
  have h2 : w.2 + e.2 = z.2 - (ϖ j).2 := by
    rw [← Prod.snd_add, hwe]
  rw [h1, h2] at hmem
  convert hmem using 1
  refine Prod.ext ?_ ?_
  · simp only [smul_sub, smul_smul, mul_inv_cancel₀ hℓ, one_smul]
    abel
  · simp

/-- The reflected support: `supp (sol ∘ S) ⊆ K` once `supp sol ⊆ S⁻¹ K`. -/
theorem tsupport_comp_swap_subset (hd : 2 ≤ d) {sol : Phase d → ℝ} {K : Set (Phase d)}
    (h : tsupport sol ⊆ swapPhase hd ⁻¹' K) :
    tsupport (fun z => sol (swapPhase hd z)) ⊆ K := by
  have hS := swapFirstTwo_isometry hd
  have hSc : Continuous (swapPhase hd) :=
    (hS.2.2.2.comp continuous_fst).prodMk (hS.2.2.2.comp continuous_snd)
  have hSS : ∀ z, swapPhase hd (swapPhase hd z) = z := fun z => by
    simp only [swapPhase, hS.2.2.1]
  have hK' : tsupport (fun z => sol (swapPhase hd z)) ⊆ swapPhase hd ⁻¹' tsupport sol :=
    closure_minimal (fun z hz => subset_tsupport _ hz) ((isClosed_tsupport _).preimage hSc)
  intro z hz
  have := h (hK' hz)
  simpa [Set.mem_preimage, hSS] using this

end KineticRiesz.Impl.LaneH
