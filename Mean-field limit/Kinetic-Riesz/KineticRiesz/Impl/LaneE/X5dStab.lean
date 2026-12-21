module

public import KineticRiesz.Impl.LaneE.X5dDisp
public import KineticRiesz.Impl.LaneE.X5dOsgInt
public import KineticRiesz.Impl.LaneE.X5dSuper

/-!
# th:main approximation chain, X5d.8: stability of two characteristic solutions (source l.9255-9320)

Two characteristic solutions `Φ` (data `f₀`) and `Φ'` (data `F₀`) on `[0, T]`, with masses `≤ M` and
spatial densities (of `f₀` by `Φ`, of `f₀` by `Φ'`, of `F₀` by `Φ'`) at most `R`, and `∫ |f₀ - F₀| ≤ δ`.

* Below Coulomb (`s ≤ d - 2`), `x5d_stab_le`: for every `ε > 0` there is `δ₀ > 0`, depending only on
  `d, s, T, R, M, ε`, such that `δ ≤ δ₀` forces `‖Φ t z - Φ' t z‖ ≤ ε` on `[0, T]` (eq:osgood with the
  Osgood integration X5d.4).
* Above Coulomb, `x5d_stab_gt`: with the second sum of eq:slabs for `f₀` and both fields `L`-Lipschitz,
  `‖Φ t z - Φ' t z‖ ≤ C δ^{1-(s+1)/d}` (eq:super with Gronwall).

Both run on the padded displacement `D + η` (`η > 0`), since the field inequalities need a positive
displacement bound.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5d

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The field difference along the two characteristics, below Coulomb (eq:osgood). -/
theorem field_diff_le_below (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s ≤ (d : ℝ) - 2)
    {T : ℝ} {R M : ℝ≥0} {f₀ F₀ : Phase d → ℝ} {Φ Φ' : ℝ → Phase d → Phase d}
    (hf₀ : Integrable f₀) (hF₀ : Integrable F₀) (hf₀0 : ∀ z, 0 ≤ f₀ z) (hF₀0 : ∀ z, 0 ≤ F₀ z)
    (h : IsRieszCharSol s f₀ T Φ) (h' : IsRieszCharSol s F₀ T Φ')
    (hMf : (volume.withDensity fun z => ENNReal.ofReal (f₀ z)) univ ≤ M)
    (hρ : ∀ t ∈ Icc (0 : ℝ) T, (pushDensity f₀ Φ t).map Prod.fst ≤ (R : ℝ≥0∞) • volume)
    (hρ' : ∀ t ∈ Icc (0 : ℝ) T, (pushDensity f₀ Φ' t).map Prod.fst ≤ (R : ℝ≥0∞) • volume)
    (hρF : ∀ t ∈ Icc (0 : ℝ) T, (pushDensity F₀ Φ' t).map Prod.fst ≤ (R : ℝ≥0∞) • volume)
    {δ : ℝ} (hδ : 0 < δ) (hfF : ∫ z, |f₀ z - F₀ z| ≤ δ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) T)
    {D : ℝ} (hD0 : 0 < D) (hD1 : D ≤ 1 / 6) (hdisp : ∀ z, ‖Φ u z - Φ' u z‖ ≤ D) (z : Phase d) :
    ‖rieszField s ((pushDensity f₀ Φ u).map Prod.fst) (Φ u z).1 -
        rieszField s ((pushDensity F₀ Φ' u).map Prod.fst) (Φ' u z).1‖ ≤
      LaneA.gapConst d s R M * LaneA.omegaLog D + massConst d s R * δ ^ (1 - (s + 1) / d) := by
  have hc := LaneA.rieszCharSol_continuous_slice h hu
  have hc' := LaneA.rieszCharSol_continuous_slice h' hu
  have hX : Measurable (fun w => (Φ u w).1) := measurable_fst.comp hc.measurable
  have hX' : Measurable (fun w => (Φ' u w).1) := measurable_fst.comp hc'.measurable
  have hmapf := LaneA.pushDensity_map_fst f₀ hc.measurable
  have hmapf' := LaneA.pushDensity_map_fst f₀ hc'.measurable
  have hmapF' := LaneA.pushDensity_map_fst F₀ hc'.measurable
  have hρX := hρ u hu
  have hρX' := hρ' u hu
  have hρFX' := hρF u hu
  rw [hmapf] at hρX
  rw [hmapf'] at hρX'
  rw [hmapF'] at hρFX'
  rw [hmapf, hmapF']
  exact norm_rieszField_sub_le_osgood hd hs0 hsd hf₀0 hF₀0 hf₀ hF₀ hX hX' hMf hρX hρX' hρFX' hδ hfF
    hD0 hD1 ((norm_fst_le _).trans (hdisp z)) (fun w => (norm_fst_le _).trans (hdisp w))

/-- The field bound of a characteristic solution with density and mass bounds. -/
theorem field_bound_sol (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s + 1 < d) {T : ℝ} {R M : ℝ≥0}
    {f₀ : Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (h : IsRieszCharSol s f₀ T Φ)
    (hMf : (volume.withDensity fun z => ENNReal.ofReal (f₀ z)) univ ≤ M)
    (hρ : ∀ t ∈ Icc (0 : ℝ) T, (pushDensity f₀ Φ t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) :
    ∀ u ∈ Icc (0 : ℝ) T, ∀ y, ‖rieszField s ((pushDensity f₀ Φ u).map Prod.fst) y‖ ≤
      (⟨superB d s R M, superB_nonneg hs1 R M⟩ : ℝ≥0) :=
  fun u hu y => LaneA.field_bound hd hs0 hs1 (hρ u hu)
    (pushDensity_map_fst_univ_le (LaneA.rieszCharSol_continuous_slice h hu).measurable hMf) y

/-- X5d.8, below Coulomb (eq:osgood + X5d.4): `δ₀` depends only on `d, s, T, R, M, ε`. -/
theorem x5d_stab_le (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s ≤ (d : ℝ) - 2) (T : ℝ)
    (R M : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (f₀ F₀ : Phase d → ℝ) (Φ Φ' : ℝ → Phase d → Phase d),
      Integrable f₀ → Integrable F₀ → (∀ z, 0 ≤ f₀ z) → (∀ z, 0 ≤ F₀ z) →
      IsRieszCharSol s f₀ T Φ → IsRieszCharSol s F₀ T Φ' →
      (volume.withDensity fun z => ENNReal.ofReal (f₀ z)) univ ≤ M →
      (volume.withDensity fun z => ENNReal.ofReal (F₀ z)) univ ≤ M →
      (∀ t ∈ Icc (0 : ℝ) T, (pushDensity f₀ Φ t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      (∀ t ∈ Icc (0 : ℝ) T, (pushDensity f₀ Φ' t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      (∀ t ∈ Icc (0 : ℝ) T, (pushDensity F₀ Φ' t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∫ z, |f₀ z - F₀ z| ≤ δ →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖Φ t z - Φ' t z‖ ≤ ε := by
  have hd1 : 1 ≤ d := by omega
  have hs1 : s + 1 < d := by linarith
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  set β := 1 - (s + 1) / d with hβdef
  have hβ : 0 < β := by
    rw [hβdef, sub_pos, div_lt_one hdpos]; exact hs1
  set G := LaneA.gapConst d s R M with hGdef
  have hG0 : 0 ≤ G := LaneA.gapConst_nonneg hs0 hs1 R M
  set m := massConst d s R with hmdef
  have hm0 : 0 ≤ m := massConst_nonneg hs1 R
  set C := 1 + G with hCdef
  obtain ⟨a₀, ha₀, hosg⟩ := osgood_small (C := C) (T := T) (by positivity) hε
  set k := a₀ / (2 * (|T| * m + 1)) with hkdef
  have hk : 0 < k := by positivity
  refine ⟨k ^ β⁻¹, Real.rpow_pos_of_pos hk _, ?_⟩
  intro f₀ F₀ Φ Φ' hf₀ hF₀ hf₀0 hF₀0 h h' hMf hMF hρ hρ' hρF δ hδ hδ₀ hfF t ht z
  have hT : 0 ≤ T := ht.1.trans ht.2
  set B : ℝ≥0 := ⟨superB d s R M, superB_nonneg hs1 R M⟩ with hBdef
  have hBf := field_bound_sol hd1 hs0 hs1 h hMf hρ
  have hBF := field_bound_sol hd1 hs0 hs1 h' hMF hρF
  obtain ⟨hle, hcont, hD0, hDnn⟩ :=
    dispSup_props h.field_integrable h.flow_eq h'.field_integrable h'.flow_eq hBf hBF hT
  set η := a₀ / 2 with hηdef
  have hη : 0 < η := by positivity
  -- smallness of the data term
  have hδβ : δ ^ β ≤ k := by
    calc δ ^ β ≤ (k ^ β⁻¹) ^ β := Real.rpow_le_rpow hδ.le hδ₀ hβ.le
      _ = k := Real.rpow_inv_rpow hk.le hβ.ne'
  have hTm : T * m * δ ^ β ≤ a₀ / 2 := by
    have h1 : T * m * δ ^ β ≤ (|T| * m + 1) * k := by
      have : T * m ≤ |T| * m + 1 := by nlinarith [le_abs_self T]
      have hδβ0 : 0 ≤ δ ^ β := Real.rpow_nonneg hδ.le _
      calc T * m * δ ^ β ≤ (|T| * m + 1) * δ ^ β := mul_le_mul_of_nonneg_right this hδβ0
        _ ≤ (|T| * m + 1) * k := mul_le_mul_of_nonneg_left hδβ (by positivity)
    have h2 : (|T| * m + 1) * k = a₀ / 2 := by
      rw [hkdef]; field_simp
    linarith
  set a := η + T * m * δ ^ β with hadef
  have ha : a ≤ a₀ := by rw [hadef, hηdef]; linarith
  set Dη : ℝ → ℝ := fun u => dispSup Φ Φ' u + η with hDηdef
  have hDηc : ContinuousOn Dη (Icc 0 T) := hcont.add continuousOn_const
  have hDηnn : ∀ u ∈ Icc (0 : ℝ) T, 0 ≤ Dη u := fun u hu => by
    have := hDnn u hu; simp only [hDηdef]; linarith
  have hDη0 : Dη 0 ≤ a := by
    simp only [hDηdef, hD0, zero_add, hadef]
    have : 0 ≤ T * m * δ ^ β := by have := Real.rpow_nonneg hδ.le β; positivity
    linarith
  have hineq : ∀ τ ∈ Icc (0 : ℝ) T, (∀ u ∈ Icc (0 : ℝ) τ, Dη u ≤ 1 / 6) →
      Dη τ ≤ a + ∫ u in (0 : ℝ)..τ, C * LaneA.omegaLog (Dη u) := by
    intro τ hτ hsmall
    have hsub : Icc (0 : ℝ) τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ.2
    have hωc : ContinuousOn (fun u => LaneA.omegaLog (Dη u)) (Icc 0 τ) :=
      LaneA.continuous_omegaLog.comp_continuousOn (hDηc.mono hsub)
    have hgi : IntervalIntegrable (fun u => G * LaneA.omegaLog (Dη u) + m * δ ^ β) volume 0 τ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hτ.1]; exact (continuousOn_const.mul hωc).add continuousOn_const
    have hDi : IntervalIntegrable (fun u => dispSup Φ Φ' u + (G * LaneA.omegaLog (Dη u) +
        m * δ ^ β)) volume 0 τ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hτ.1]
      exact (hcont.mono hsub).add ((continuousOn_const.mul hωc).add continuousOn_const)
    have hCi : IntervalIntegrable (fun u => C * LaneA.omegaLog (Dη u) + m * δ ^ β) volume 0 τ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hτ.1]; exact (continuousOn_const.mul hωc).add continuousOn_const
    have hstep := dispSup_le_integral h.field_integrable h.flow_eq h'.field_integrable h'.flow_eq
      hBf hBF hτ hgi (fun u hu w => by
        have hu' := hsub hu
        have hpos : 0 < Dη u := by simp only [hDηdef]; linarith [hDnn u hu']
        exact field_diff_le_below hd hs0 hsd hf₀ hF₀ hf₀0 hF₀0 h h' hMf hρ hρ' hρF hδ hfF hu'
          hpos (hsmall u hu) (fun w' => (hle u hu' w').trans (by simp only [hDηdef]; linarith)) w)
    have hmono : ∫ u in (0 : ℝ)..τ, (dispSup Φ Φ' u + (G * LaneA.omegaLog (Dη u) + m * δ ^ β)) ≤
        ∫ u in (0 : ℝ)..τ, (C * LaneA.omegaLog (Dη u) + m * δ ^ β) := by
      refine intervalIntegral.integral_mono_on hτ.1 hDi hCi (fun u hu => ?_)
      have hu' := hsub hu
      have h1 : Dη u ≤ LaneA.omegaLog (Dη u) :=
        LaneA.self_le_omegaLog (hDηnn u hu') ((hsmall u hu).trans (by norm_num))
      have h2 : dispSup Φ Φ' u ≤ Dη u := by simp only [hDηdef]; linarith
      rw [hCdef]; linarith
    have hsplit : ∫ u in (0 : ℝ)..τ, (C * LaneA.omegaLog (Dη u) + m * δ ^ β) =
        (∫ u in (0 : ℝ)..τ, C * LaneA.omegaLog (Dη u)) + τ * (m * δ ^ β) := by
      rw [intervalIntegral.integral_add
        (by refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hτ.1]
            exact continuousOn_const.mul hωc) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hτm : τ * (m * δ ^ β) ≤ T * m * δ ^ β := by
      have : 0 ≤ m * δ ^ β := mul_nonneg hm0 (Real.rpow_nonneg hδ.le _)
      nlinarith [hτ.2]
    show dispSup Φ Φ' τ + η ≤ a + _
    rw [hadef]; linarith
  have hfin := hosg a ha Dη hDηc hDηnn hDη0 hineq t ht
  have : dispSup Φ Φ' t ≤ ε := by simp only [hDηdef] at hfin; linarith
  exact (hle t ht z).trans this

/-- X5d.8, above Coulomb (eq:super + Gronwall): `C` depends only on `f₀, g, T, R, L, M`. -/
theorem x5d_stab_gt (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s)
    (hsd : s < (d : ℝ) - 1) (hsd2 : (d : ℝ) - 2 < s) {f₀ : Phase d → ℝ} (hf₀0 : ∀ z, 0 ≤ f₀ z)
    {g : Phase d → ℝ} (hgf : g =ᵐ[volume] f₀)
    (hsup : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤)
    (hlipg : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
      ⨆ (_ : z ≠ z'), edist (g z) (g z') / edist z z') < ⊤)
    (T : ℝ) (R L M : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F₀ : Phase d → ℝ) (Φ Φ' : ℝ → Phase d → Phase d),
      Integrable f₀ → Integrable F₀ → (∀ z, 0 ≤ F₀ z) →
      IsRieszCharSol s f₀ T Φ → IsRieszCharSol s F₀ T Φ' →
      (volume.withDensity fun z => ENNReal.ofReal (f₀ z)) univ ≤ M →
      (volume.withDensity fun z => ENNReal.ofReal (F₀ z)) univ ≤ M →
      (∀ t ∈ Icc (0 : ℝ) T, (pushDensity f₀ Φ t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      (∀ t ∈ Icc (0 : ℝ) T, (pushDensity f₀ Φ' t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      (∀ t ∈ Icc (0 : ℝ) T, (pushDensity F₀ Φ' t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      (∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (rieszField s ((pushDensity f₀ Φ t).map Prod.fst))) →
      (∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (rieszField s ((pushDensity F₀ Φ' t).map Prod.fst))) →
      ∀ δ : ℝ, 0 < δ → ∫ z, |f₀ z - F₀ z| ≤ δ →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖Φ t z - Φ' t z‖ ≤ C * δ ^ (1 - (s + 1) / d) := by
  have hd1 : 1 ≤ d := by omega
  have hs1 : s + 1 < d := by linarith
  obtain ⟨Cs, hCs0, hCs⟩ := norm_rieszField_sub_le_super hd hs0 hsd hsd2 hf₀0 hgf hsup hlipg T R L M
  set K := 1 + Cs with hKdef
  have hK0 : 0 ≤ K := by positivity
  set C := 2 * (1 + |T| * Cs) * Real.exp (K * |T|) with hCdef
  refine ⟨C, by positivity, ?_⟩
  intro F₀ Φ Φ' hf₀ hF₀ hF₀0 h h' hMf hMF hρ hρ' hρF hLip hLip' δ hδ hfF t ht z
  have hT : 0 ≤ T := ht.1.trans ht.2
  set β := 1 - (s + 1) / d with hβdef
  set η := δ ^ β with hηdef
  have hη : 0 < η := Real.rpow_pos_of_pos hδ _
  have hBf := field_bound_sol hd1 hs0 hs1 h hMf hρ
  have hBF := field_bound_sol hd1 hs0 hs1 h' hMF hρF
  obtain ⟨hle, hcont, hD0, hDnn⟩ :=
    dispSup_props h.field_integrable h.flow_eq h'.field_integrable h'.flow_eq hBf hBF hT
  set a := η * (1 + T * Cs) with hadef
  have ha : 0 < a := by rw [hadef]; positivity
  set Dη : ℝ → ℝ := fun u => dispSup Φ Φ' u + η with hDηdef
  have hDηc : ContinuousOn Dη (Icc 0 T) := hcont.add continuousOn_const
  have hDη0 : Dη 0 ≤ a := by
    simp only [hDηdef, hD0, zero_add, hadef]
    have : 0 ≤ η * (T * Cs) := by positivity
    nlinarith
  have hineq : ∀ τ ∈ Icc (0 : ℝ) T, Dη τ ≤ a + ∫ u in (0 : ℝ)..τ, K * Dη u := by
    intro τ hτ
    have hsub : Icc (0 : ℝ) τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ.2
    have hDc : ContinuousOn Dη (Icc 0 τ) := hDηc.mono hsub
    have hgi : IntervalIntegrable (fun u => Cs * (η + Dη u)) volume 0 τ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hτ.1]; exact continuousOn_const.mul (continuousOn_const.add hDc)
    have hDi : IntervalIntegrable (fun u => dispSup Φ Φ' u + Cs * (η + Dη u)) volume 0 τ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hτ.1]
      exact (hcont.mono hsub).add (continuousOn_const.mul (continuousOn_const.add hDc))
    have hKi : IntervalIntegrable (fun u => K * Dη u + Cs * η) volume 0 τ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hτ.1]; exact (continuousOn_const.mul hDc).add continuousOn_const
    have hstep := dispSup_le_integral h.field_integrable h.flow_eq h'.field_integrable h'.flow_eq
      hBf hBF hτ hgi (fun u hu w => by
        have hu' := hsub hu
        have hpos : 0 < Dη u := by simp only [hDηdef]; linarith [hDnn u hu']
        have hdisp : ∀ w', ‖Φ u w' - Φ' u w'‖ ≤ Dη u := fun w' =>
          (hle u hu' w').trans (by simp only [hDηdef]; linarith)
        exact hCs F₀ Φ Φ' hf₀ hF₀ hF₀0 h h' hMf hMF hρ hρ' hρF hLip hLip' u hu' δ hδ hfF (Dη u)
          hpos hdisp _ _ ((norm_fst_le _).trans (hdisp w)))
    have hmono : ∫ u in (0 : ℝ)..τ, (dispSup Φ Φ' u + Cs * (η + Dη u)) ≤
        ∫ u in (0 : ℝ)..τ, (K * Dη u + Cs * η) := by
      refine intervalIntegral.integral_mono_on hτ.1 hDi hKi (fun u hu => ?_)
      have h2 : dispSup Φ Φ' u ≤ Dη u := by simp only [hDηdef]; linarith
      rw [hKdef]; nlinarith
    have hsplit : ∫ u in (0 : ℝ)..τ, (K * Dη u + Cs * η) =
        (∫ u in (0 : ℝ)..τ, K * Dη u) + τ * (Cs * η) := by
      rw [intervalIntegral.integral_add
        (by refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hτ.1]
            exact continuousOn_const.mul hDc) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hτm : τ * (Cs * η) ≤ T * Cs * η := by
      have : 0 ≤ Cs * η := by positivity
      nlinarith [hτ.2]
    show dispSup Φ Φ' τ + η ≤ a + _
    rw [hadef]; nlinarith
  have hfin := lt_gronwall hK0 (show a < 2 * a by linarith) hDηc hDη0 hineq t ht
  have hexp : Real.exp (K * t) ≤ Real.exp (K * |T|) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (ht.2.trans (le_abs_self T)) hK0)
  have hT' : 1 + T * Cs ≤ 1 + |T| * Cs := by nlinarith [le_abs_self T]
  calc ‖Φ t z - Φ' t z‖ ≤ dispSup Φ Φ' t := hle t ht z
    _ ≤ Dη t := by simp only [hDηdef]; linarith
    _ ≤ 2 * a * Real.exp (K * t) := hfin.le
    _ ≤ C * η := by
        rw [hCdef, hadef]
        have : 0 ≤ 1 + T * Cs := by positivity
        have he : 0 ≤ Real.exp (K * t) := (Real.exp_pos _).le
        calc 2 * (η * (1 + T * Cs)) * Real.exp (K * t)
            ≤ 2 * (η * (1 + |T| * Cs)) * Real.exp (K * |T|) := by gcongr
          _ = _ := by ring

end KineticRiesz.Impl.LaneE.X5d
