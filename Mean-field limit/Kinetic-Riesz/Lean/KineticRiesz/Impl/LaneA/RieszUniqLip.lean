module

public import KineticRiesz.Impl.LaneA.RieszUniqOsgood
public import KineticRiesz.Impl.LaneA.FieldSmooth
public import KineticRiesz.Impl.DensityGap

/-!
# A: uniqueness of the rough Riesz class, general gap form and the regime `d - 2 < s`

`rieszCharSol_eqOn_of_gap`: the Osgood argument of `rieszCharSol_eqOn_of_le` with the force gap as a
hypothesis `‖F_u x - F'_u x'‖ ≤ C ω(D)`. For `d - 2 < s` the gap is Lipschitz (source l.9293-9316):
near part by the density gap of Lane B (`KineticRiesz.Impl.IntFlow.density_gap`), far part in
Lagrangian coordinates. Clause 3 of `rieszTMax_spec` follows by cases on `s ≤ d - 2`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.LaneA

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

/-- General form of the uniqueness argument: any force-gap modulus `C ω(D)` suffices. -/
theorem rieszCharSol_eqOn_of_gap {d : ℕ} (hd1 : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s + 1 < d) {f₀ : Phase d → ℝ} (hf₀ : Integrable f₀) {T : ℝ}
    {Φ Φ' : ℝ → Phase d → Phase d} (h : IsRieszCharSol s f₀ T Φ) (h' : IsRieszCharSol s f₀ T Φ')
    {C : ℝ}
    (hgap : ∀ u ∈ Icc (0 : ℝ) T, ∀ D : ℝ, 0 < D → D ≤ 1 / 6 → (∀ w, ‖Φ u w - Φ' u w‖ ≤ D) →
      ∀ x x' : Pos d, ‖x - x'‖ ≤ D →
        ‖rieszField s ((pushDensity f₀ Φ u).map Prod.fst) x -
          rieszField s ((pushDensity f₀ Φ' u).map Prod.fst) x'‖ ≤ C * omegaLog D) :
    ∀ t ∈ Icc (0 : ℝ) T, Φ t = Φ' t := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  set ν := volume.withDensity (fun z : Phase d => ENNReal.ofReal (f₀ z)) with hν
  have hfin : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hf₀.hasFiniteIntegral
  set M : ℝ≥0 := (ν univ).toNNReal with hMdef
  have hM : ν univ ≤ M := by rw [hMdef, ENNReal.coe_toNNReal (measure_ne_top ν univ)]
  obtain ⟨R₁, hR₁⟩ := h.density_bound
  obtain ⟨R₂, hR₂⟩ := h'.density_bound
  set R := max R₁ R₂ with hRdef
  have hRle : ∀ R₀ : ℝ≥0, R₀ ≤ R → ∀ μ : Measure (Pos d), μ ≤ (R₀ : ℝ≥0∞) • volume →
      μ ≤ (R : ℝ≥0∞) • volume := by
    intro R₀ hR₀ μ hμ
    refine hμ.trans (Measure.le_iff'.2 (fun A => ?_))
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul' (ENNReal.coe_le_coe.2 hR₀) le_rfl
  have hc : ∀ u ∈ Icc 0 T, Continuous (Φ u) := fun u hu => rieszCharSol_continuous_slice h hu
  have hc' : ∀ u ∈ Icc 0 T, Continuous (Φ' u) := fun u hu => rieszCharSol_continuous_slice h' hu
  have hX : ∀ u ∈ Icc 0 T, Measurable (fun z => (Φ u z).1) := fun u hu =>
    measurable_fst.comp (hc u hu).measurable
  have hX' : ∀ u ∈ Icc 0 T, Measurable (fun z => (Φ' u z).1) := fun u hu =>
    measurable_fst.comp (hc' u hu).measurable
  have hmap : ∀ u ∈ Icc 0 T, (pushDensity f₀ Φ u).map Prod.fst = ν.map (fun z => (Φ u z).1) :=
    fun u hu => pushDensity_map_fst f₀ (hc u hu).measurable
  have hmap' : ∀ u ∈ Icc 0 T, (pushDensity f₀ Φ' u).map Prod.fst = ν.map (fun z => (Φ' u z).1) :=
    fun u hu => pushDensity_map_fst f₀ (hc' u hu).measurable
  have hρ : ∀ u ∈ Icc 0 T, ν.map (fun z => (Φ u z).1) ≤ (R : ℝ≥0∞) • volume := fun u hu => by
    rw [← hmap u hu]; exact hRle R₁ (le_max_left _ _) _ (hR₁ u hu)
  have hρ' : ∀ u ∈ Icc 0 T, ν.map (fun z => (Φ' u z).1) ≤ (R : ℝ≥0∞) • volume := fun u hu => by
    rw [← hmap' u hu]; exact hRle R₂ (le_max_right _ _) _ (hR₂ u hu)
  have hmass : ∀ u ∈ Icc 0 T, ((pushDensity f₀ Φ u).map Prod.fst) univ ≤ M := fun u hu => by
    rw [hmap u hu, Measure.map_apply (hX u hu) MeasurableSet.univ, preimage_univ]; exact hM
  have hmass' : ∀ u ∈ Icc 0 T, ((pushDensity f₀ Φ' u).map Prod.fst) univ ≤ M := fun u hu => by
    rw [hmap' u hu, Measure.map_apply (hX' u hu) MeasurableSet.univ, preimage_univ]; exact hM
  set B := (R : ℝ) * (ballConst d / ((d : ℝ) - (s + 1))) + M with hBdef
  have hB : ∀ u ∈ Icc 0 T, ∀ x, ‖rieszField s ((pushDensity f₀ Φ u).map Prod.fst) x‖ ≤ B :=
    fun u hu x => field_bound hd1 hs0 hs1 (by rw [hmap u hu]; exact hρ u hu) (hmass u hu) x
  have hB' : ∀ u ∈ Icc 0 T, ∀ x, ‖rieszField s ((pushDensity f₀ Φ' u).map Prod.fst) x‖ ≤ B :=
    fun u hu x => field_bound hd1 hs0 hs1 (by rw [hmap' u hu]; exact hρ' u hu) (hmass' u hu) x
  set e : ℝ → Phase d → Phase d := fun u z => Φ u z - Φ' u z with he
  set w : Phase d → ℝ → Phase d := fun z u => rieszVF s f₀ Φ z u - rieszVF s f₀ Φ' z u with hw
  have hw1 : ∀ z u, (w z u).1 = (e u z).2 := fun z u => rfl
  have hw2 : ∀ z, ∀ u ∈ Icc 0 T, ‖(w z u).2‖ ≤ 2 * B := fun z u hu => by
    have h1 := hB u hu (Φ u z).1
    have h2 := hB' u hu (Φ' u z).1
    show ‖rieszField s ((pushDensity f₀ Φ u).map Prod.fst) (Φ u z).1 -
      rieszField s ((pushDensity f₀ Φ' u).map Prod.fst) (Φ' u z).1‖ ≤ 2 * B
    linarith [norm_sub_le (rieszField s ((pushDensity f₀ Φ u).map Prod.fst) (Φ u z).1)
      (rieszField s ((pushDensity f₀ Φ' u).map Prod.fst) (Φ' u z).1)]
  have hwi : ∀ z, ∀ τ ∈ Icc 0 T, IntervalIntegrable (w z) volume 0 τ := fun z τ hτ =>
    (h.field_integrable z τ hτ).sub (h'.field_integrable z τ hτ)
  have he_int : ∀ z, ∀ τ ∈ Icc 0 T, e τ z = ∫ u in (0 : ℝ)..τ, w z u := fun z τ hτ =>
    flow_sub_eq h h' z hτ
  have hsubI : ∀ x ∈ Icc 0 T, ∀ τ ∈ Icc 0 T, ∀ u ∈ uIoc x τ, u ∈ Icc 0 T := fun x hx τ hτ u hu =>
    uIcc_subset_Icc hx hτ (uIoc_subset_uIcc hu)
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 ⟨le_rfl, hT⟩ 0)
  have he2 : ∀ z, ∀ τ ∈ Icc 0 T, ‖(e τ z).2‖ ≤ 2 * B * T := by
    intro z τ hτ
    rw [he_int z τ hτ, snd_intervalIntegral (hwi z τ hτ)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun u hu => hw2 z u (hsubI 0 ⟨le_rfl, hT⟩ τ hτ u hu))).trans ?_
    rw [sub_zero, abs_of_nonneg hτ.1]
    exact mul_le_mul_of_nonneg_left hτ.2 (by linarith [hB0])
  have he1 : ∀ z, ∀ τ ∈ Icc 0 T, ‖(e τ z).1‖ ≤ 2 * B * T * T := by
    intro z τ hτ
    rw [he_int z τ hτ, fst_intervalIntegral (hwi z τ hτ)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun u hu => (hw1 z u).symm ▸ he2 z u (hsubI 0 ⟨le_rfl, hT⟩ τ hτ u hu))).trans ?_
    rw [sub_zero, abs_of_nonneg hτ.1]
    exact mul_le_mul_of_nonneg_left hτ.2 (by positivity)
  set E := max (2 * B * T * T) (2 * B * T) with hEdef
  have heE : ∀ z, ∀ τ ∈ Icc 0 T, ‖e τ z‖ ≤ E := fun z τ hτ => by
    rw [Prod.norm_def]; exact max_le_max (he1 z τ hτ) (he2 z τ hτ)
  set K₀ := max E (2 * B) with hK₀
  have hK₀0 : 0 ≤ K₀ := le_max_of_le_right (by positivity)
  have hwK : ∀ z, ∀ u ∈ Icc 0 T, ‖w z u‖ ≤ K₀ := fun z u hu => by
    rw [Prod.norm_def, hw1]
    exact max_le_max ((norm_snd_le _).trans (heE z u hu)) (hw2 z u hu)
  set D0 : ℝ → ℝ := fun τ => ⨆ z, ‖e τ z‖ with hD0def
  have hbdd : ∀ τ ∈ Icc 0 T, BddAbove (range fun z => ‖e τ z‖) := fun τ hτ =>
    ⟨E, by rintro _ ⟨z, rfl⟩; exact heE z τ hτ⟩
  have hle_D : ∀ τ ∈ Icc 0 T, ∀ z, ‖e τ z‖ ≤ D0 τ := fun τ hτ z => le_ciSup (hbdd τ hτ) z
  have hD_le : ∀ τ, ∀ c, (∀ z, ‖e τ z‖ ≤ c) → D0 τ ≤ c := fun τ c hc => ciSup_le hc
  have hD_nn : ∀ τ ∈ Icc 0 T, 0 ≤ D0 τ := fun τ hτ => (norm_nonneg _).trans (hle_D τ hτ 0)
  have hshift : ∀ z, ∀ x ∈ Icc 0 T, ∀ τ ∈ Icc 0 T, e τ z = e x z + ∫ u in x..τ, w z u := by
    intro z x hx τ hτ
    have hxτ : IntervalIntegrable (w z) volume x τ :=
      (hwi z T ⟨hT, le_rfl⟩).mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hx.1 hx.2)
        (mem_uIcc_of_le hτ.1 hτ.2))
    rw [he_int z τ hτ, he_int z x hx,
      intervalIntegral.integral_add_adjacent_intervals (hwi z x hx) hxτ]
  have hlip : ∀ x ∈ Icc 0 T, ∀ τ ∈ Icc 0 T, D0 τ ≤ D0 x + K₀ * |τ - x| := by
    intro x hx τ hτ
    refine hD_le τ _ (fun z => ?_)
    rw [hshift z x hx τ hτ]
    refine (norm_add_le _ _).trans (add_le_add (hle_D x hx z) ?_)
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      (fun u hu => hwK z u (hsubI x hx τ hτ u hu))
  have hDcont : ContinuousOn D0 (Icc 0 T) := by
    rw [Metric.continuousOn_iff]
    intro b hb ε hε
    refine ⟨ε / (K₀ + 1), by positivity, fun a ha hab => ?_⟩
    rw [Real.dist_eq] at hab ⊢
    have h1 := hlip b hb a ha
    have h2 := hlip a ha b hb
    rw [abs_sub_comm] at h2
    have h3 : K₀ * |a - b| < ε := by
      calc K₀ * |a - b| ≤ K₀ * (ε / (K₀ + 1)) := mul_le_mul_of_nonneg_left hab.le hK₀0
        _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    rw [abs_sub_lt_iff]; constructor <;> linarith
  set Dt : ℝ → ℝ := fun τ => D0 (projIcc 0 T hT τ) with hDtdef
  have hDt_cont : Continuous Dt :=
    hDcont.comp_continuous (continuous_subtype_val.comp continuous_projIcc) (fun τ => (projIcc 0 T hT τ).2)
  have hDt_eq : ∀ τ ∈ Icc 0 T, Dt τ = D0 τ := fun τ hτ => by
    simp only [hDtdef, projIcc_of_mem hT hτ]
  have hDt_nn : ∀ τ, 0 ≤ Dt τ := fun τ => hD_nn _ (projIcc 0 T hT τ).2
  have hDt0 : Dt 0 = 0 := by
    rw [hDt_eq 0 ⟨le_rfl, hT⟩]
    refine le_antisymm (hD_le 0 0 (fun z => ?_)) (hD_nn 0 ⟨le_rfl, hT⟩)
    rw [he_int z 0 ⟨le_rfl, hT⟩, intervalIntegral.integral_same, norm_zero]
  set C₁ := max 1 C with hC₁
  have hC₁0 : 0 ≤ C₁ := le_max_of_le_left zero_le_one
  have hgapw : ∀ z, ∀ u ∈ Icc 0 T, D0 u ≤ 1 / 6 → ‖w z u‖ ≤ C₁ * omegaLog (D0 u) := by
    intro z u hu hsm
    have hω0 : 0 ≤ omegaLog (D0 u) := omegaLog_nonneg (hD_nn u hu) (by linarith)
    rcases (hD_nn u hu).lt_or_eq with hpos | hzero
    · rw [Prod.norm_def, hw1]
      refine max_le ?_ ?_
      · calc ‖(e u z).2‖ ≤ ‖e u z‖ := norm_snd_le _
          _ ≤ D0 u := hle_D u hu z
          _ ≤ omegaLog (D0 u) := self_le_omegaLog (hD_nn u hu) (by linarith)
          _ ≤ C₁ * omegaLog (D0 u) := le_mul_of_one_le_left hω0 (le_max_left _ _)
      · show ‖rieszField s ((pushDensity f₀ Φ u).map Prod.fst) (Φ u z).1 -
          rieszField s ((pushDensity f₀ Φ' u).map Prod.fst) (Φ' u z).1‖ ≤ _
        have hxx : ‖(Φ u z).1 - (Φ' u z).1‖ ≤ D0 u :=
          (norm_fst_le (e u z)).trans (hle_D u hu z)
        refine (hgap u hu (D0 u) hpos hsm (fun v => hle_D u hu v) _ _ hxx).trans ?_
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hω0
    · have hΦeq : Φ u = Φ' u := funext fun v =>
        sub_eq_zero.1 (norm_le_zero_iff.1 (hzero ▸ hle_D u hu v))
      have hw0 : w z u = 0 := by
        simp only [hw, rieszVF, pushDensity_congr f₀ hΦeq, hΦeq, sub_self]
      rw [hw0, norm_zero]
      exact mul_nonneg hC₁0 hω0
  have hineq : ∀ x τ, 0 ≤ x → x ≤ τ → τ ≤ T → Dt x = 0 → (∀ u ∈ Icc x τ, Dt u ≤ 1 / 6) →
      Dt τ ≤ ∫ u in x..τ, C₁ * omegaLog (Dt u) := by
    intro x τ hx0 hxτ hτT hDx hsm
    have hx : x ∈ Icc 0 T := ⟨hx0, hxτ.trans hτT⟩
    have hτ : τ ∈ Icc 0 T := ⟨hx0.trans hxτ, hτT⟩
    rw [hDt_eq τ hτ]
    refine hD_le τ _ (fun z => ?_)
    rw [hshift z x hx τ hτ]
    have hex : e x z = 0 := norm_le_zero_iff.1 (by
      have := hle_D x hx z; rwa [← hDt_eq x hx, hDx] at this)
    rw [hex, zero_add]
    refine intervalIntegral.norm_integral_le_of_norm_le hxτ (ae_of_all _ fun u hu => ?_)
      ((continuous_const.mul (continuous_omegaLog.comp hDt_cont)).intervalIntegrable _ _)
    have hu' : u ∈ Icc 0 T := ⟨hx0.trans hu.1.le, hu.2.trans hτT⟩
    have hsmu := hsm u ⟨hu.1.le, hu.2⟩
    rw [hDt_eq u hu'] at hsmu ⊢
    exact hgapw z u hu' hsmu
  have hzero := osgood_zero hC₁0 hDt_cont hDt_nn hDt0 hineq t ht
  funext z
  have := hle_D t ht z
  rw [← hDt_eq t ht, hzero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)


/-! ### The regime `d - 2 < s`: kernel split at the unit sphere -/

/-- Kernel inside the closed unit ball. -/
noncomputable def nearCut {d : ℕ} (s : ℝ) (y : Pos d) : Pos d :=
  if ‖y‖ ≤ 1 then rieszForce s y else 0

/-- Kernel outside the closed unit ball. -/
noncomputable def farCut {d : ℕ} (s : ℝ) (y : Pos d) : Pos d :=
  if 1 < ‖y‖ then rieszForce s y else 0

/-- Indicator of the annulus `1 - D < |y| ≤ 1 + D`. -/
noncomputable def annInd {d : ℕ} (D : ℝ) (y : Pos d) : ℝ :=
  if 1 - D < ‖y‖ ∧ ‖y‖ ≤ 1 + D then 1 else 0

theorem nearCut_add_farCut {d : ℕ} (s : ℝ) (y : Pos d) :
    nearCut s y + farCut s y = rieszForce s y := by
  unfold nearCut farCut
  by_cases h : ‖y‖ ≤ 1
  · rw [if_pos h, if_neg (not_lt.2 h), add_zero]
  · rw [if_neg h, if_pos (not_le.1 h), zero_add]

theorem measurable_nearCut {d : ℕ} (s : ℝ) : Measurable (nearCut (d := d) s) := by
  unfold nearCut
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const) (measurable_rieszForce s)
    measurable_const

theorem measurable_farCut {d : ℕ} (s : ℝ) : Measurable (farCut (d := d) s) := by
  unfold farCut
  exact Measurable.ite (measurableSet_lt measurable_const measurable_norm) (measurable_rieszForce s)
    measurable_const

theorem measurable_annInd {d : ℕ} (D : ℝ) : Measurable (annInd (d := d) D) := by
  unfold annInd
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)) measurable_const measurable_const

theorem annInd_nonneg {d : ℕ} (D : ℝ) (y : Pos d) : 0 ≤ annInd D y := by
  unfold annInd; split_ifs <;> norm_num

theorem norm_nearCut_le {d : ℕ} (s : ℝ) (y : Pos d) : ‖nearCut s y‖ ≤ nearOne s y := by
  unfold nearCut nearOne
  split_ifs
  · exact norm_rieszForce_le_rpow s y
  · simp

theorem norm_farCut_le_one {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (y : Pos d) : ‖farCut s y‖ ≤ 1 := by
  unfold farCut
  split_ifs with h
  · exact (norm_rieszForce_le_rpow s y).trans
      (Real.rpow_le_one_of_one_le_of_nonpos h.le (by linarith))
  · simp

theorem farCut_sub_le {d : ℕ} {s : ℝ} (hs : 0 ≤ s) {D : ℝ} (hD0 : 0 ≤ D) (hD : D ≤ 1 / 6)
    {a b : Pos d} (hab : ‖a - b‖ ≤ D) :
    ‖farCut s a - farCut s b‖ ≤ (s + 3) * 2 ^ (s + 2) * D + annInd D a := by
  have hc : 0 ≤ (s + 3) * 2 ^ (s + 2) * D := by positivity
  have hba : ‖b‖ ≤ ‖a‖ + D := by
    have := norm_le_norm_add_norm_sub' b a; rw [norm_sub_rev] at hab; linarith
  have hab' : ‖a‖ ≤ ‖b‖ + D := by
    have := norm_le_norm_add_norm_sub' a b; linarith
  unfold farCut annInd
  by_cases ha : 1 < ‖a‖ <;> by_cases hb : 1 < ‖b‖
  · rw [if_pos ha, if_pos hb]
    have hseg : segment ℝ b a ⊆ closedBall a D :=
      (convex_closedBall a D).segment_subset (by rw [mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hab)
        (mem_closedBall_self hD0)
    have hlow : ∀ c ∈ segment ℝ b a, 1 / 2 ≤ ‖c‖ := by
      intro c hcs
      have h := hseg hcs
      rw [mem_closedBall, dist_eq_norm] at h
      have := norm_le_norm_add_norm_sub' a c
      rw [norm_sub_rev] at this
      linarith
    have hne : ∀ c ∈ segment ℝ b a, c ≠ 0 := by
      intro c hcs h0
      have := hlow c hcs; rw [h0, norm_zero] at this; linarith
    have hbound : ∀ c ∈ segment ℝ b a,
        ‖fderiv ℝ (rieszForce s) c‖ ≤ (s + 3) * 2 ^ (s + 2) := by
      intro c hcs
      refine (KineticRiesz.Impl.LaneF.norm_fderiv_rieszForce_le s hs (hne c hcs)).trans ?_
      have h2 : ‖c‖ ^ (-(s + 2)) ≤ (1 / 2 : ℝ) ^ (-(s + 2)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) (hlow c hcs) (by linarith)
      have h3 : (1 / 2 : ℝ) ^ (-(s + 2)) = 2 ^ (s + 2) := by
        rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv]
      exact mul_le_mul_of_nonneg_left (h2.trans h3.le) (by linarith)
    have hmv := (convex_segment b a).norm_image_sub_le_of_norm_fderiv_le
      (fun c hcs => ((KineticRiesz.Impl.LaneF.contDiffAt_rieszForce s (hne c hcs) (n := 1)).differentiableAt
        one_ne_zero)) hbound (left_mem_segment ℝ b a) (right_mem_segment ℝ b a)
    have h1 : ‖rieszForce s a - rieszForce s b‖ ≤ (s + 3) * 2 ^ (s + 2) * D :=
      hmv.trans (mul_le_mul_of_nonneg_left hab (by positivity))
    refine h1.trans (le_add_of_nonneg_right ?_)
    split_ifs <;> norm_num
  · rw [if_pos ha, if_neg hb, sub_zero, if_pos ⟨by linarith, by push Not at hb; linarith⟩]
    exact (norm_farCut_le_one hs a |>.trans_eq' (by unfold farCut; rw [if_pos ha])).trans
      (le_add_of_nonneg_left hc)
  · push Not at ha
    rw [if_neg (not_lt.2 ha), if_pos hb, zero_sub, norm_neg,
      if_pos ⟨by linarith, by linarith⟩]
    exact (norm_farCut_le_one hs b |>.trans_eq' (by unfold farCut; rw [if_pos hb])).trans
      (le_add_of_nonneg_left hc)
  · rw [if_neg ha, if_neg hb, sub_zero, norm_zero]
    exact add_nonneg hc (by split_ifs <;> norm_num)


theorem lintegral_annInd_le {d : ℕ} (hd : 1 ≤ d) {D : ℝ} (hD0 : 0 < D) (hD : D ≤ 1 / 6) :
    ∫⁻ y : Pos d, ENNReal.ofReal (annInd D y) ≤
      ENNReal.ofReal (d * volume.real (ball (0 : Pos d) 1) * (2 ^ (d - 1) * (2 * D))) := by
  set f : ℝ → ℝ := fun r => if 1 - D < r ∧ r ≤ 1 + D then 1 else 0 with hf
  have heq : EqOn (fun y : ℝ => y ^ (d - 1) * f y)
      ((Ioc (1 - D) (1 + D)).indicator (fun y : ℝ => y ^ (d - 1))) (Ioi 0) := by
    intro y _
    by_cases hy : 1 - D < y ∧ y ≤ 1 + D
    · simp only [hf, indicator_of_mem (mem_Ioc.2 hy), if_pos hy, mul_one]
    · have hn : y ∉ Ioc (1 - D) (1 + D) := fun h => hy (mem_Ioc.1 h)
      simp only [hf, indicator_of_notMem hn, if_neg hy, mul_zero]
  have hpos : (0 : ℝ) < 1 - D := by linarith
  have hIoc : Ioi (0 : ℝ) ∩ Ioc (1 - D) (1 + D) = Ioc (1 - D) (1 + D) :=
    inter_eq_right.2 (fun y hy => hpos.trans hy.1)
  have hI : IntegrableOn (fun y : ℝ => y ^ (d - 1)) (Ioc (1 - D) (1 + D)) :=
    ((continuous_pow (d - 1)).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hint : IntegrableOn (fun y : ℝ => y ^ (d - 1) * f y) (Ioi 0) := by
    rw [integrableOn_congr_fun heq measurableSet_Ioi]
    refine (integrable_indicator_iff measurableSet_Ioc).2 ?_
    show Integrable _ ((volume.restrict _).restrict _)
    rw [Measure.restrict_restrict measurableSet_Ioc, inter_comm, hIoc]
    exact hI
  have hval : ∫ y in Ioi (0 : ℝ), y ^ (d - 1) * f y = ∫ y in (1 - D)..(1 + D), y ^ (d - 1) := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioc, hIoc,
      ← intervalIntegral.integral_of_le (by linarith)]
  have hbd : ∫ y in (1 - D)..(1 + D), y ^ (d - 1) ≤ 2 ^ (d - 1) * (2 * D) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 - D) (b := 1 + D)
      (C := 2 ^ (d - 1)) (f := fun y : ℝ => y ^ (d - 1)) (fun y hy => by
        rw [uIoc_of_le (by linarith)] at hy
        rw [Real.norm_eq_abs, abs_pow, abs_of_pos (hpos.trans hy.1)]
        exact pow_le_pow_left₀ (hpos.trans hy.1).le (by linarith [hy.2]) _)
    rw [show (1 + D) - (1 - D) = 2 * D by ring, abs_of_pos (by linarith)] at h
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ h)
  have hrad := lintegral_radial hd f (fun r _ => by simp only [hf]; split_ifs <;> norm_num) hint
  have hann : (fun y : Pos d => ENNReal.ofReal (annInd D y)) = fun y => ENNReal.ofReal (f ‖y‖) := by
    funext y; unfold annInd; rfl
  rw [hann, hrad, hval]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hbd
    (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg))

/-- Far part of the force gap, in Lagrangian coordinates. -/
theorem far_gap {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) {R M : ℝ≥0} {ν : Measure (Phase d)}
    (hM : ν univ ≤ M) {X X' : Phase d → Pos d} (hX : Measurable X) (hX' : Measurable X')
    (hρ : ν.map X ≤ (R : ℝ≥0∞) • volume) (x' : Pos d)
    (hi : Integrable (fun y => farCut s (x' - y)) (ν.map X))
    (hi' : Integrable (fun y => farCut s (x' - y)) (ν.map X'))
    {D : ℝ} (hD0 : 0 < D) (hD : D ≤ 1 / 6) (hXX : ∀ w, ‖X w - X' w‖ ≤ D) :
    ‖∫ y, farCut s (x' - y) ∂(ν.map X) - ∫ y, farCut s (x' - y) ∂(ν.map X')‖ ≤
      (s + 3) * 2 ^ (s + 2) * D * M +
        R * (d * volume.real (ball (0 : Pos d) 1) * (2 ^ (d - 1) * (2 * D))) := by
  set c := (s + 3) * 2 ^ (s + 2) * D with hc
  have hc0 : 0 ≤ c := by positivity
  set V := d * volume.real (ball (0 : Pos d) 1) * (2 ^ (d - 1) * (2 * D)) with hV
  have hV0 : 0 ≤ V := by positivity
  have hI : Integrable (fun w => farCut s (x' - X w)) ν :=
    (integrable_map_measure hi.aestronglyMeasurable hX.aemeasurable).1 hi
  have hI' : Integrable (fun w => farCut s (x' - X' w)) ν :=
    (integrable_map_measure hi'.aestronglyMeasurable hX'.aemeasurable).1 hi'
  rw [integral_map hX.aemeasurable hi.aestronglyMeasurable,
    integral_map hX'.aemeasurable hi'.aestronglyMeasurable, ← integral_sub hI hI']
  refine (norm_integral_le_lintegral_norm _).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  have hpt : ∀ w, ENNReal.ofReal ‖farCut s (x' - X w) - farCut s (x' - X' w)‖ ≤
      ENNReal.ofReal c + ENNReal.ofReal (annInd D (x' - X w)) := by
    intro w
    rw [← ENNReal.ofReal_add hc0 (annInd_nonneg _ _)]
    refine ENNReal.ofReal_le_ofReal (farCut_sub_le hs hD0.le hD ?_)
    rw [show (x' - X w) - (x' - X' w) = X' w - X w by abel, norm_sub_rev]; exact hXX w
  have hmA : Measurable (fun y => ENNReal.ofReal (annInd D (x' - y))) :=
    ENNReal.measurable_ofReal.comp ((measurable_annInd D).comp (measurable_const.sub measurable_id))
  calc ∫⁻ w, ENNReal.ofReal ‖farCut s (x' - X w) - farCut s (x' - X' w)‖ ∂ν
      ≤ ∫⁻ w, (ENNReal.ofReal c + ENNReal.ofReal (annInd D (x' - X w))) ∂ν := lintegral_mono hpt
    _ = ENNReal.ofReal c * ν univ + ∫⁻ y, ENNReal.ofReal (annInd D (x' - y)) ∂(ν.map X) := by
        rw [lintegral_add_left measurable_const, lintegral_const, lintegral_map hmA hX]
    _ ≤ ENNReal.ofReal c * M + R * ∫⁻ (y : Pos d), ENNReal.ofReal (annInd D y) := by
        gcongr
        exact lintegral_sub_le_of_le_smul hρ (fun y => ENNReal.ofReal (annInd D y)) x'
    _ ≤ ENNReal.ofReal c * M + R * ENNReal.ofReal V := by
        gcongr
        exact lintegral_annInd_le hd hD0 hD
    _ = ENNReal.ofReal (c * M + R * V) := by
        rw [← ENNReal.ofReal_coe_nnreal (p := M), ← ENNReal.ofReal_coe_nnreal (p := R),
          ← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_mul R.coe_nonneg,
          ← ENNReal.ofReal_add (mul_nonneg hc0 M.coe_nonneg) (mul_nonneg R.coe_nonneg hV0)]


/-- Near part of the force gap, in Eulerian coordinates (spatial densities `r, r'`). -/
theorem near_gap {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hsd : s + 1 < d) {r r' : Pos d → ℝ}
    (hr : Measurable r) (hr' : Measurable r') (hr0 : ∀ y, 0 ≤ r y) (hr0' : ∀ y, 0 ≤ r' y)
    (x' : Pos d)
    (hi : Integrable (fun y => nearCut s (x' - y)) (volume.withDensity fun y => ENNReal.ofReal (r y)))
    (hi' : Integrable (fun y => nearCut s (x' - y)) (volume.withDensity fun y => ENNReal.ofReal (r' y)))
    {E : ℝ} (hE0 : 0 ≤ E) (hE : ∀ y, |r y - r' y| ≤ E) :
    ‖∫ y, nearCut s (x' - y) ∂(volume.withDensity fun y => ENNReal.ofReal (r y)) -
      ∫ y, nearCut s (x' - y) ∂(volume.withDensity fun y => ENNReal.ofReal (r' y))‖ ≤
      E * nearConst d s := by
  set N := nearConst d s with hN
  have hN0 : 0 ≤ N := by
    have : 0 < (d : ℝ) - (s + 1) := by linarith
    rw [hN]; unfold nearConst; positivity
  have hw : (fun y => ENNReal.ofReal (r y)) = fun y => ((r y).toNNReal : ℝ≥0∞) := rfl
  have hw' : (fun y => ENNReal.ofReal (r' y)) = fun y => ((r' y).toNNReal : ℝ≥0∞) := rfl
  have hm : Measurable fun y => (r y).toNNReal := hr.real_toNNReal
  have hm' : Measurable fun y => (r' y).toNNReal := hr'.real_toNNReal
  rw [hw] at hi ⊢
  rw [hw'] at hi' ⊢
  have hI := (integrable_withDensity_iff_integrable_smul hm).1 hi
  have hI' := (integrable_withDensity_iff_integrable_smul hm').1 hi'
  rw [integral_withDensity_eq_integral_smul hm, integral_withDensity_eq_integral_smul hm',
    ← integral_sub hI hI']
  refine (norm_integral_le_lintegral_norm _).trans
    (ENNReal.toReal_le_of_le_ofReal (mul_nonneg hE0 hN0) ?_)
  have hpt : ∀ y, ENNReal.ofReal ‖(r y).toNNReal • nearCut s (x' - y) -
      (r' y).toNNReal • nearCut s (x' - y)‖ ≤ ENNReal.ofReal E * ENNReal.ofReal (nearOne s (x' - y)) := by
    intro y
    rw [← ENNReal.ofReal_mul hE0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [NNReal.smul_def, NNReal.smul_def, Real.coe_toNNReal _ (hr0 y), Real.coe_toNNReal _ (hr0' y),
      ← sub_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hE y) (norm_nearCut_le s _) (norm_nonneg _) hE0
  calc ∫⁻ y, ENNReal.ofReal ‖(r y).toNNReal • nearCut s (x' - y) - (r' y).toNNReal • nearCut s (x' - y)‖
      ≤ ∫⁻ y, ENNReal.ofReal E * ENNReal.ofReal (nearOne s (x' - y)) := lintegral_mono hpt
    _ = ENNReal.ofReal E * ∫⁻ y, ENNReal.ofReal (nearOne s y) := by
        rw [lintegral_const_mul (f := fun y => ENNReal.ofReal (nearOne s (x' - y))) _
          (ENNReal.measurable_ofReal.comp
          ((measurable_nearOne s).comp (measurable_const.sub measurable_id))),
          lintegral_sub_left_pos (fun y => ENNReal.ofReal (nearOne s y)) x']
    _ = ENNReal.ofReal (E * N) := by
        rw [lintegral_nearOne hd hsd, ← ENNReal.ofReal_mul hE0, hN]


theorem norm_nearCut_le_norm {d : ℕ} (s : ℝ) (y : Pos d) : ‖nearCut s y‖ ≤ ‖rieszForce s y‖ := by
  unfold nearCut; split_ifs <;> simp

theorem norm_farCut_le_norm {d : ℕ} (s : ℝ) (y : Pos d) : ‖farCut s y‖ ≤ ‖rieszForce s y‖ := by
  unfold farCut; split_ifs <;> simp

/-- Continuity of the slab-Lipschitz representative (restated from the explicit eq:slabs sum). -/
theorem continuous_of_slabLip_sum {d : ℕ} {g : Phase d → ℝ}
    (hlipg : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
      ⨆ (_ : z ≠ z'), edist (g z) (g z') / edist z z') < ⊤) : Continuous g := by
  set Λ : (Fin d → ℤ) → ℝ≥0∞ := fun ν => ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
      ⨆ (_ : z ≠ z'), edist (g z) (g z') / edist z z' with hΛ
  have hL : ∀ ν, Λ ν ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top hlipg.ne
  have hle : ∀ ν, ∀ z ∈ velocitySlab ν, ∀ z' ∈ velocitySlab ν,
      edist (g z) (g z') ≤ Λ ν * edist z z' := by
    intro ν z hz z' hz'
    by_cases h : z = z'
    · subst h; simp
    have : edist (g z) (g z') / edist z z' ≤ Λ ν :=
      le_iSup₂_of_le z hz (le_iSup₂_of_le z' hz' (le_iSup_of_le h le_rfl))
    exact (ENNReal.div_le_iff (edist_pos.2 h).ne' (edist_ne_top z z')).1 this
  refine continuous_iff_continuousAt.2 fun z => ?_
  set ν := KineticRiesz.Impl.IntFlow.roundIdx z
  have hLip : LipschitzOnWith (Λ ν).toNNReal g (velocitySlab ν) := fun a ha b hb => by
    rw [ENNReal.coe_toNNReal (hL _)]; exact hle ν a ha b hb
  refine hLip.continuousOn.continuousAt (Filter.mem_of_superset
    (Metric.closedBall_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 2)) fun w hw => ?_)
  exact KineticRiesz.Impl.IntFlow.mem_slab_of_near
    (by rw [Metric.mem_closedBall, dist_eq_norm] at hw; exact hw)

/-- **(2b)** Uniqueness in the rough Riesz class for `d - 2 < s < d - 1` (source l.9293-9316), from
eq:slabs for an a.e. representative `g` of `f₀` (the data of `IsRotationAdmissible`). -/
theorem rieszCharSol_eqOn_of_gt {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s)
    (hsd : s < (d : ℝ) - 1) (hsd2 : (d : ℝ) - 2 < s) {f₀ : Phase d → ℝ} (hf₀ : Integrable f₀)
    (hf₀0 : ∀ z, 0 ≤ f₀ z) {g : Phase d → ℝ} (hgf : g =ᵐ[volume] f₀)
    (hsup : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤)
    (hlipg : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
      ⨆ (_ : z ≠ z'), edist (g z) (g z') / edist z z') < ⊤)
    {T : ℝ} {Φ Φ' : ℝ → Phase d → Phase d} (h : IsRieszCharSol s f₀ T Φ)
    (h' : IsRieszCharSol s f₀ T Φ') :
    ∀ t ∈ Icc (0 : ℝ) T, Φ t = Φ' t := by
  have hd1 : 1 ≤ d := by omega
  have hs1 : s + 1 < d := by linarith
  set ν := volume.withDensity (fun z : Phase d => ENNReal.ofReal (f₀ z)) with hν
  have hfin : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hf₀.hasFiniteIntegral
  set M : ℝ≥0 := (ν univ).toNNReal with hMdef
  have hM : ν univ ≤ M := by rw [hMdef, ENNReal.coe_toNNReal (measure_ne_top ν univ)]
  obtain ⟨R₁, hR₁⟩ := h.density_bound
  obtain ⟨R₂, hR₂⟩ := h'.density_bound
  set R := max R₁ R₂ with hRdef
  have hRle : ∀ R₀ : ℝ≥0, R₀ ≤ R → ∀ μ : Measure (Pos d), μ ≤ (R₀ : ℝ≥0∞) • volume →
      μ ≤ (R : ℝ≥0∞) • volume := by
    intro R₀ hR₀ μ hμ
    refine hμ.trans (Measure.le_iff'.2 (fun A => ?_))
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul' (ENNReal.coe_le_coe.2 hR₀) le_rfl
  obtain ⟨L₁, hL₁⟩ := h.lip_force hsd2
  obtain ⟨L₂, hL₂⟩ := h'.lip_force hsd2
  set L := max L₁ L₂ with hLdef
  have hc : ∀ u ∈ Icc 0 T, Continuous (Φ u) := fun u hu => rieszCharSol_continuous_slice h hu
  have hc' : ∀ u ∈ Icc 0 T, Continuous (Φ' u) := fun u hu => rieszCharSol_continuous_slice h' hu
  have hX : ∀ u ∈ Icc 0 T, Measurable (fun z => (Φ u z).1) := fun u hu =>
    measurable_fst.comp (hc u hu).measurable
  have hX' : ∀ u ∈ Icc 0 T, Measurable (fun z => (Φ' u z).1) := fun u hu =>
    measurable_fst.comp (hc' u hu).measurable
  have hmap : ∀ u ∈ Icc 0 T, (pushDensity f₀ Φ u).map Prod.fst = ν.map (fun z => (Φ u z).1) :=
    fun u hu => pushDensity_map_fst f₀ (hc u hu).measurable
  have hmap' : ∀ u ∈ Icc 0 T, (pushDensity f₀ Φ' u).map Prod.fst = ν.map (fun z => (Φ' u z).1) :=
    fun u hu => pushDensity_map_fst f₀ (hc' u hu).measurable
  have hρ : ∀ u ∈ Icc 0 T, ν.map (fun z => (Φ u z).1) ≤ (R : ℝ≥0∞) • volume := fun u hu => by
    rw [← hmap u hu]; exact hRle R₁ (le_max_left _ _) _ (hR₁ u hu)
  have hρ' : ∀ u ∈ Icc 0 T, ν.map (fun z => (Φ' u z).1) ≤ (R : ℝ≥0∞) • volume := fun u hu => by
    rw [← hmap' u hu]; exact hRle R₂ (le_max_right _ _) _ (hR₂ u hu)
  have hmass : ∀ u ∈ Icc 0 T, ((pushDensity f₀ Φ u).map Prod.fst) univ ≤ M := fun u hu => by
    rw [hmap u hu, Measure.map_apply (hX u hu) MeasurableSet.univ, preimage_univ]; exact hM
  have hmass' : ∀ u ∈ Icc 0 T, ((pushDensity f₀ Φ' u).map Prod.fst) univ ≤ M := fun u hu => by
    rw [hmap' u hu, Measure.map_apply (hX' u hu) MeasurableSet.univ, preimage_univ]; exact hM
  have hB₀ : 0 ≤ (R : ℝ) * (ballConst d / ((d : ℝ) - (s + 1))) + M :=
    add_nonneg (mul_nonneg R.coe_nonneg (div_nonneg (ballConst_nonneg d) (by linarith))) M.coe_nonneg
  set B : ℝ≥0 := ⟨(R : ℝ) * (ballConst d / ((d : ℝ) - (s + 1))) + M, hB₀⟩ with hBdef
  have hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x‖ ≤ B :=
    fun t ht x => field_bound hd1 hs0 hs1 (by rw [hmap t ht]; exact hρ t ht) (hmass t ht) x
  have hB' : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖rieszField s ((pushDensity f₀ Φ' t).map Prod.fst) x‖ ≤ B :=
    fun t ht x => field_bound hd1 hs0 hs1 (by rw [hmap' t ht]; exact hρ' t ht) (hmass' t ht) x
  have hLip : ∀ t ∈ Icc (0 : ℝ) T,
      LipschitzWith L (rieszField s ((pushDensity f₀ Φ t).map Prod.fst)) := fun t ht =>
    (hL₁ t ht).weaken (le_max_left _ _)
  have hLip' : ∀ t ∈ Icc (0 : ℝ) T,
      LipschitzWith L (rieszField s ((pushDensity f₀ Φ' t).map Prod.fst)) := fun t ht =>
    (hL₂ t ht).weaken (le_max_right _ _)
  have hint : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, IntervalIntegrable
      (fun u => ((Φ u z).2, rieszField s ((pushDensity f₀ Φ u).map Prod.fst) (Φ u z).1)) volume 0 t :=
    h.field_integrable
  have hint' : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, IntervalIntegrable
      (fun u => ((Φ' u z).2, rieszField s ((pushDensity f₀ Φ' u).map Prod.fst) (Φ' u z).1)) volume 0 t :=
    h'.field_integrable
  have heq : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, Φ t z = z + ∫ u in (0 : ℝ)..t,
      ((Φ u z).2, rieszField s ((pushDensity f₀ Φ u).map Prod.fst) (Φ u z).1) := h.flow_eq
  have heq' : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, Φ' t z = z + ∫ u in (0 : ℝ)..t,
      ((Φ' u z).2, rieszField s ((pushDensity f₀ Φ' u).map Prod.fst) (Φ' u z).1) := h'.flow_eq
  have hmeas := fun x => KineticRiesz.Impl.IntFlow.rieszCharSol_force_meas h x
  have hmeas' := fun x => KineticRiesz.Impl.IntFlow.rieszCharSol_force_meas h' x
  obtain ⟨C₀, hC₀⟩ := KineticRiesz.Impl.IntFlow.density_gap hf₀0 hgf hsup hlipg T L B
  have hgc := continuous_of_slabLip_sum hlipg
  have hg0 := KineticRiesz.Impl.IntFlow.nonneg_of_continuous hgc hf₀0 hgf
  set N := nearConst d s with hN
  have hN0 : 0 ≤ N := by
    have : 0 < (d : ℝ) - (s + 1) := by linarith
    rw [hN]; unfold nearConst; positivity
  set V1 := (d : ℝ) * volume.real (ball (0 : Pos d) 1) * (2 ^ (d - 1) * 2) with hV1
  have hV10 : 0 ≤ V1 := by positivity
  set cF := (s + 3) * 2 ^ (s + 2) with hcF
  have hcF0 : 0 ≤ cF := by positivity
  set C₂ := (L : ℝ) + max C₀ 0 * N + cF * M + R * V1 with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine rieszCharSol_eqOn_of_gap hd1 hs0 hs1 hf₀ h h' (C := C₂) ?_
  intro u hu D hD0 hD hsupD x x' hxx
  obtain ⟨Ψ, -, hΨ, hΨL⟩ := KineticRiesz.Impl.IntFlow.intFlow_lipschitz_inverse hLip hB hmeas hint heq u hu
  obtain ⟨Ψ', -, hΨ', hΨL'⟩ :=
    KineticRiesz.Impl.IntFlow.intFlow_lipschitz_inverse hLip' hB' hmeas' hint' heq' u hu
  have hρr := KineticRiesz.Impl.IntFlow.pushDensity_map_fst hf₀0 hgf hsup hlipg hLip hB hmeas hint heq hu hΨ
  have hρr' :=
    KineticRiesz.Impl.IntFlow.pushDensity_map_fst hf₀0 hgf hsup hlipg hLip' hB' hmeas' hint' heq' hu hΨ'
  have hrm : Measurable (fun y : Pos d => ∫ v, g (Ψ (y, v))) := by
    have hsm : StronglyMeasurable (fun p : Phase d => g (Ψ p)) :=
      (hgc.comp hΨL.continuous).stronglyMeasurable
    exact (hsm.integral_prod_right' (ν := (volume : Measure (Pos d)))).measurable
  have hrm' : Measurable (fun y : Pos d => ∫ v, g (Ψ' (y, v))) := by
    have hsm : StronglyMeasurable (fun p : Phase d => g (Ψ' p)) :=
      (hgc.comp hΨL'.continuous).stronglyMeasurable
    exact (hsm.integral_prod_right' (ν := (volume : Measure (Pos d)))).measurable
  have hr0 : ∀ y : Pos d, 0 ≤ ∫ v, g (Ψ (y, v)) := fun y => integral_nonneg (fun v => hg0 _)
  have hr0' : ∀ y : Pos d, 0 ≤ ∫ v, g (Ψ' (y, v)) := fun y => integral_nonneg (fun v => hg0 _)
  have hgapr : ∀ y : Pos d, |(∫ v, g (Ψ (y, v))) - ∫ v, g (Ψ' (y, v))| ≤ C₀ * D :=
    hC₀ _ _ Φ Φ' hLip hB hint heq hLip' hB' hint' heq' u hu Ψ Ψ' hΨ hΨ' D (by linarith) hsupD
  have hgapr' : ∀ y : Pos d, |(∫ v, g (Ψ (y, v))) - ∫ v, g (Ψ' (y, v))| ≤ max C₀ 0 * D := fun y =>
    (hgapr y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hD0.le)
  have hK := h.force_integrable u hu x'
  have hK' := h'.force_integrable u hu x'
  have hmn : Measurable (fun y => nearCut s (x' - y)) :=
    (measurable_nearCut s).comp (measurable_const.sub measurable_id)
  have hmf : Measurable (fun y => farCut s (x' - y)) :=
    (measurable_farCut s).comp (measurable_const.sub measurable_id)
  have hn := hK.norm.mono' hmn.aestronglyMeasurable (ae_of_all _ fun y => norm_nearCut_le_norm s _)
  have hn' := hK'.norm.mono' hmn.aestronglyMeasurable (ae_of_all _ fun y => norm_nearCut_le_norm s _)
  have hf := hK.norm.mono' hmf.aestronglyMeasurable (ae_of_all _ fun y => norm_farCut_le_norm s _)
  have hf' := hK'.norm.mono' hmf.aestronglyMeasurable (ae_of_all _ fun y => norm_farCut_le_norm s _)
  have hsplit : ∀ (μ : Measure (Pos d)), Integrable (fun y => nearCut s (x' - y)) μ →
      Integrable (fun y => farCut s (x' - y)) μ →
      rieszField s μ x' = ∫ y, nearCut s (x' - y) ∂μ + ∫ y, farCut s (x' - y) ∂μ := by
    intro μ h1 h2
    unfold rieszField
    rw [← integral_add h1 h2]
    congr 1; funext y; rw [nearCut_add_farCut]
  have hfirst : ‖rieszField s ((pushDensity f₀ Φ u).map Prod.fst) x -
      rieszField s ((pushDensity f₀ Φ u).map Prod.fst) x'‖ ≤ L * D := by
    have := (hLip u hu).dist_le_mul x x'
    rw [dist_eq_norm, dist_eq_norm] at this
    exact this.trans (mul_le_mul_of_nonneg_left hxx L.coe_nonneg)
  have hXX : ∀ w, ‖(Φ u w).1 - (Φ' u w).1‖ ≤ D := fun w =>
    (norm_fst_le (Φ u w - Φ' u w)).trans (hsupD w)
  have hnear : ‖∫ y, nearCut s (x' - y) ∂((pushDensity f₀ Φ u).map Prod.fst) -
      ∫ y, nearCut s (x' - y) ∂((pushDensity f₀ Φ' u).map Prod.fst)‖ ≤ max C₀ 0 * D * N := by
    rw [hρr, hρr'] at *
    exact near_gap hd1 hs1 hrm hrm' hr0 hr0' x' hn hn' (by positivity) hgapr'
  have hfar : ‖∫ y, farCut s (x' - y) ∂((pushDensity f₀ Φ u).map Prod.fst) -
      ∫ y, farCut s (x' - y) ∂((pushDensity f₀ Φ' u).map Prod.fst)‖ ≤
      cF * D * M + R * (d * volume.real (ball (0 : Pos d) 1) * (2 ^ (d - 1) * (2 * D))) := by
    rw [hmap u hu, hmap' u hu] at *
    exact far_gap hd1 hs0 hM (hX u hu) (hX' u hu) (hρ u hu) x' hf hf' hD0 hD hXX
  have hb := hsplit _ hn hf
  have hb' := hsplit _ hn' hf'
  set a := rieszField s ((pushDensity f₀ Φ u).map Prod.fst) x
  set b := rieszField s ((pushDensity f₀ Φ u).map Prod.fst) x'
  set b' := rieszField s ((pushDensity f₀ Φ' u).map Prod.fst) x'
  set n1 := ∫ y, nearCut s (x' - y) ∂((pushDensity f₀ Φ u).map Prod.fst)
  set n2 := ∫ y, nearCut s (x' - y) ∂((pushDensity f₀ Φ' u).map Prod.fst)
  set f1 := ∫ y, farCut s (x' - y) ∂((pushDensity f₀ Φ u).map Prod.fst)
  set f2 := ∫ y, farCut s (x' - y) ∂((pushDensity f₀ Φ' u).map Prod.fst)
  have hdec : a - b' = (a - b) + ((n1 - n2) + (f1 - f2)) := by rw [hb, hb']; abel
  calc ‖a - b'‖ ≤ ‖a - b‖ + (‖n1 - n2‖ + ‖f1 - f2‖) := by
        rw [hdec]; exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ L * D + (max C₀ 0 * D * N +
          (cF * D * M + R * (d * volume.real (ball (0 : Pos d) 1) * (2 ^ (d - 1) * (2 * D))))) :=
        add_le_add hfirst (add_le_add hnear hfar)
    _ = C₂ * D := by rw [hC₂, hV1]; ring
    _ ≤ C₂ * omegaLog D := mul_le_mul_of_nonneg_left (self_le_omegaLog hD0.le (by linarith)) hC₂0


/-- Third assertion of `rieszTMax_spec` (pr:continuum, uniqueness; App. B.4), with the exact
binders of `rieszTMax_spec`. -/
theorem rieszTMax_spec_unique {d : ℕ} (hd : 2 ≤ d) (s : ℝ) (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1)
    (q : ℕ) (hq : 2 * q ≤ d) (f₀ : Phase d → ℝ) (hf₀ : IsRotationAdmissible s q hq f₀) :
    ∀ (T : ℝ) (Φ Φ' : ℝ → Phase d → Phase d), IsRieszCharSol s f₀ T Φ →
      IsRieszCharSol s f₀ T Φ' → ∀ t ∈ Icc 0 T, Φ t = Φ' t := by
  intro T Φ Φ' h h'
  obtain ⟨⟨hpos, hint, -⟩, -, g, -, hgf, -, hsup, hlip⟩ := hf₀
  by_cases hs2 : s ≤ (d : ℝ) - 2
  · exact rieszCharSol_eqOn_of_le hd hs0 hs2 hint h h'
  · push_neg at hs2
    exact rieszCharSol_eqOn_of_gt hd hs0 hsd hs2 hint hpos hgf hsup (hlip hs2) h h'


end KineticRiesz.LaneA
