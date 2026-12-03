import Mathlib
import HRS.Stochastic.Brownian

/-!
# Independence of the initial σ-algebra from the whole noise path
(supporting estimate `hier_smooth_regularity`, G_N existence; manuscript the corresponding source passage)

Source (the corresponding source passage): "The density given the noise history is the transported initial density."  Taking
the expectation over the noise history requires the launch (`ℱ₀`-measurable) to be independent of
the whole Brownian path.  Under `HRS.IsBrownianFiltration` (independent increments relative to `ℱ`)
we prove `Indep (⨆ t, σ(W t)) (ℱ 0) P`: by induction over finite time sets, adding the largest
time and using that its increment is independent of `ℱ_u`, `u` the previous largest time; then by
directed suprema.  The π-system step is `indep_sup_of_indep_le`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- If `𝒜 ⫫ ℬ`, both `≤ ℋ`, and `𝒟 ⫫ ℋ`, then `(𝒜 ⊔ 𝒟) ⫫ ℬ`. -/
theorem indep_sup_of_indep_le [IsProbabilityMeasure μ] {𝒜 ℬ 𝒟 ℋ : MeasurableSpace Ω}
    (hAB : Indep 𝒜 ℬ μ) (hA : 𝒜 ≤ ℋ) (hB : ℬ ≤ ℋ) (hDH : Indep 𝒟 ℋ μ) (hH : ℋ ≤ mΩ)
    (hD : 𝒟 ≤ mΩ) : Indep (𝒜 ⊔ 𝒟) ℬ μ := by
  let p : Set (Set Ω) := {u | ∃ A C, MeasurableSet[𝒜] A ∧ MeasurableSet[𝒟] C ∧ u = A ∩ C}
  have hp : IsPiSystem p := by
    rintro _ ⟨A, C, hA, hC, rfl⟩ _ ⟨A', C', hA', hC', rfl⟩ _
    refine ⟨A ∩ A', C ∩ C', hA.inter hA', hC.inter hC', ?_⟩
    ext x; simp only [Set.mem_inter_iff]; tauto
  have hgen : 𝒜 ⊔ 𝒟 = MeasurableSpace.generateFrom p := by
    refine le_antisymm (sup_le (fun A hA => ?_) (fun C hC => ?_)) ?_
    · exact MeasurableSpace.measurableSet_generateFrom ⟨A, Set.univ, hA, MeasurableSet.univ,
        (Set.inter_univ A).symm⟩
    · exact MeasurableSpace.measurableSet_generateFrom ⟨Set.univ, C, MeasurableSet.univ, hC,
        (Set.univ_inter C).symm⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨A, C, hA, hC, rfl⟩
      exact (le_sup_left (a := 𝒜) (b := 𝒟) _ hA).inter (le_sup_right (a := 𝒜) (b := 𝒟) _ hC)
  refine IndepSets.indep (sup_le (hA.trans hH) hD) (hB.trans hH) hp
    (@MeasurableSpace.isPiSystem_measurableSet Ω ℬ) hgen (@MeasurableSpace.generateFrom_measurableSet Ω ℬ).symm ?_
  rw [IndepSets_iff]
  rintro _ B ⟨A, C, hA', hC, rfl⟩ hB'
  have hB' : MeasurableSet[ℬ] B := hB'
  have h1 := (Indep_iff _ _ μ).1 hDH C (A ∩ B) hC ((hA _ hA').inter (hB _ hB'))
  have h2 := (Indep_iff _ _ μ).1 hDH C A hC (hA _ hA')
  have h3 := (Indep_iff _ _ μ).1 hAB A B hA' hB'
  calc μ (A ∩ C ∩ B) = μ (C ∩ (A ∩ B)) := by congr 1; ext x; simp only [Set.mem_inter_iff]; tauto
    _ = μ C * (μ A * μ B) := by rw [h1, h3]
    _ = μ (A ∩ C) * μ B := by rw [Set.inter_comm A C, h2]; ring

variable {ι : Type*} [Fintype ι] {ℱ : Filtration ℝ mΩ} {W : ℝ≥0 → Ω → ι → ℝ}

/-- The σ-algebra of the noise path, `⨆ t, σ(W t)`. -/
@[instance_reducible] def noiseSigma (W : ℝ≥0 → Ω → ι → ℝ) : MeasurableSpace Ω :=
  ⨆ t, MeasurableSpace.comap (W t) inferInstance

/-- The σ-algebra of the noise at the times of a finite set. -/
@[instance_reducible] private def noiseSigmaFin (W : ℝ≥0 → Ω → ι → ℝ) (S : Finset ℝ≥0) : MeasurableSpace Ω :=
  ⨆ t ∈ S, MeasurableSpace.comap (W t) inferInstance

private theorem indep_noiseSigmaFin [IsProbabilityMeasure μ]
    (hW : HRS.IsBrownianFiltration μ ℱ W) (S : Finset ℝ≥0) :
    Indep (noiseSigmaFin W S) (ℱ 0) μ ∧ noiseSigmaFin W S ≤ ℱ ((S.sup id : ℝ≥0) : ℝ) := by
  induction S using Finset.induction_on_max with
  | empty =>
    simp only [noiseSigmaFin, Finset.notMem_empty, iSup_false, iSup_bot]
    exact ⟨indep_bot_left _, bot_le⟩
  | insert a s hlt ih =>
    obtain ⟨ih1, ih2⟩ := ih
    set u : ℝ≥0 := s.sup id with hu
    have hua : u ≤ a := Finset.sup_le fun x hx => (hlt x hx).le
    have hsup : (insert a s).sup id = a := by
      rw [Finset.sup_insert, id, sup_eq_left.2 hua]
    have hWu : Measurable[noiseSigmaFin W s] (W u) := by
      rcases s.eq_empty_or_nonempty with hs | hs
      · have : u = 0 := by rw [hu, hs, Finset.sup_empty]; rfl
        have e : W u = fun _ => 0 := by funext ω; rw [this, hW.zero ω]
        rw [e]; exact measurable_const
      · obtain ⟨v, hv, hve⟩ := s.exists_mem_eq_sup hs id
        rw [hu, hve]
        refine Measurable.of_comap_le ?_
        exact le_iSup₂_of_le (f := fun t (_ : t ∈ s) =>
          MeasurableSpace.comap (W t) inferInstance) v hv le_rfl
    have hle : noiseSigmaFin W (insert a s) ≤ noiseSigmaFin W s ⊔ (MeasurableSpace.comap (fun ω => W a ω - W u ω) inferInstance) := by
      have e : noiseSigmaFin W (insert a s) =
          MeasurableSpace.comap (W a) inferInstance ⊔ noiseSigmaFin W s := by
        simp only [noiseSigmaFin, Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
      rw [e]
      refine sup_le ?_ le_sup_left
      refine Measurable.comap_le ?_
      have hD : Measurable[noiseSigmaFin W s ⊔ (MeasurableSpace.comap (fun ω => W a ω - W u ω) inferInstance)] (fun ω => W a ω - W u ω) :=
        (comap_measurable _).mono le_sup_right le_rfl
      have hU : Measurable[noiseSigmaFin W s ⊔ (MeasurableSpace.comap (fun ω => W a ω - W u ω) inferInstance)] (W u) := hWu.mono le_sup_left le_rfl
      have h := hD.add hU
      simpa only [Pi.add_def, sub_add_cancel] using h
    have hind := indep_sup_of_indep_le ih1 ih2 (ℱ.mono u.coe_nonneg)
      (hW.indep_incr u a hua) (ℱ.le _) (by
        have hm : Measurable (fun ω => W a ω - W u ω) :=
          ((hW.adapted a).mono (ℱ.le _) le_rfl).sub ((hW.adapted u).mono (ℱ.le _) le_rfl)
        exact hm.comap_le)
    refine ⟨indep_of_indep_of_le_left hind hle, ?_⟩
    rw [hsup]
    have e : noiseSigmaFin W (insert a s) =
        MeasurableSpace.comap (W a) inferInstance ⊔ noiseSigmaFin W s := by
      simp only [noiseSigmaFin, Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
    rw [e]
    exact sup_le (hW.adapted a).comap_le (ih2.trans (ℱ.mono (by exact_mod_cast hua)))

/-- **The noise path is independent of `ℱ₀`** under a Brownian filtration. -/
theorem indep_noiseSigma [IsProbabilityMeasure μ] (hW : HRS.IsBrownianFiltration μ ℱ W) :
    Indep (noiseSigma W) (ℱ 0) μ := by
  have hle : ∀ S, noiseSigmaFin W S ≤ mΩ := fun S =>
    (indep_noiseSigmaFin hW S).2.trans (ℱ.le _)
  have h := indep_iSup_of_directed_le (fun S => (indep_noiseSigmaFin hW S).1) hle (ℱ.le 0)
    (Monotone.directed_le fun S T hST => iSup₂_mono' fun t ht => ⟨t, ⟨(show S ⊆ T from hST) ht, le_rfl⟩⟩)
  refine indep_of_indep_of_le_left h (iSup_le fun t => ?_)
  exact le_iSup_of_le {t} (le_iSup₂_of_le (f := fun r (_ : r ∈ ({t} : Finset ℝ≥0)) =>
    MeasurableSpace.comap (W r) inferInstance) t (Finset.mem_singleton_self t) le_rfl)

theorem noiseSigma_le (hW : HRS.IsBrownianFiltration μ ℱ W) : noiseSigma W ≤ mΩ :=
  iSup_le fun t => ((hW.adapted t).mono (ℱ.le _) le_rfl).comap_le

omit [Fintype ι] in
theorem measurable_noise_noiseSigma (t : ℝ≥0) : Measurable[noiseSigma W] (W t) :=
  Measurable.of_comap_le (le_iSup (fun t => MeasurableSpace.comap (W t) inferInstance) t)

end TerminalFieldCoulomb.Hierarchy
