module

public import KineticRiesz.Impl.LaneH.GavgBlockC

/-! # Lane H checked helpers: lem:gavg chain, node G8 (block average), part D: the block bound
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidates, not anchors.
* `gBr`, `zBr`, `compLoc`: the branch density `g`, the branch reflection, and the measurable components
  `L g 1{|x - c_j| ≤ ρ}` (equal to the eq:ideal components a.s. by `comp_eq_loc`);
* `block_kl`: from the per-sample facts (sum formula, probability components, support in `K_η`, majorant and
  supremum bounds) to `H(E[g^{⊗k}] | f^{⊗k}) ≤ (1-q) log M₁ + q log M₂` (l.7839-7866). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter Topology InformationTheory
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.LaneH

variable {d : ℕ}

/-- The branch density `g` of the anchor (`b = true`: `sol(h) ∘ S`; `b = false`: `sol(-h)`). -/
@[expose] noncomputable def gBr {Ω : Type*} (hd : 2 ≤ d) (sol : Ω → ℝ → Phase d → ℝ) (h : ℝ) :
    Ω × Bool → Phase d → ℝ :=
  fun ϖ => if ϖ.2 then (fun z => sol ϖ.1 h (swapPhase hd z)) else sol ϖ.1 (-h)

/-- The branch reflection. -/
@[expose] noncomputable def zBr (hd : 2 ≤ d) (b : Bool) (z : Phase d) : Phase d :=
  if b then swapPhase hd z else z

/-- The measurable components `L g 1{|(S_b z)_x - c_j| ≤ ρ}`. -/
@[expose] noncomputable def compLoc {L : ℕ} (hd : 2 ≤ d)
    (sol : (Fin L → Pos d × Pos d) → ℝ → Phase d → ℝ) (h ρ : ℝ) :
    (Fin L → Pos d × Pos d) × Bool → Fin L → Phase d → ℝ :=
  fun ϖ j z => if ‖(zBr hd ϖ.2 z).1 - (ϖ.1 j).1‖ ≤ ρ then (L : ℝ) * gBr hd sol h ϖ z else 0

theorem measurable_compLoc {L : ℕ} (hd : 2 ≤ d) {sol : (Fin L → Pos d × Pos d) → ℝ → Phase d → ℝ}
    {h : ℝ} (hh : 0 ≤ h)
    (hmeas : Measurable (fun q : (Fin L → Pos d × Pos d) × Set.Icc (-h) h × Phase d =>
      sol q.1 q.2.1 q.2.2)) (ρ : ℝ) (j : Fin L) :
    Measurable (fun q : ((Fin L → Pos d × Pos d) × Bool) × Phase d =>
      compLoc hd sol h ρ q.1 j q.2) := by
  have hSw := swapFirstTwo_isometry hd
  have hSc : Continuous (swapPhase hd) :=
    (hSw.2.2.2.comp continuous_fst).prodMk (hSw.2.2.2.comp continuous_snd)
  have hggm : Measurable (Function.uncurry (gBr hd sol h)) := measurable_g_joint hd hh hmeas
  have hzbm : Measurable (fun q : ((Fin L → Pos d × Pos d) × Bool) × Phase d => zBr hd q.1.2 q.2) :=
    Measurable.ite ((measurableSet_singleton true).preimage (measurable_snd.comp measurable_fst))
      (hSc.measurable.comp measurable_snd) measurable_snd
  exact Measurable.ite (measurableSet_le (measurable_norm.comp ((measurable_fst.comp hzbm).sub
      (measurable_fst.comp ((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst)))))
      measurable_const) (measurable_const.mul hggm) measurable_const

theorem block_kl {L k : ℕ} (hL : 1 ≤ L) (hLk : k ≤ L) {cη pη : Pos d → ℝ} {B C₀ R₀ δ : ℝ}
    (hπ : IsProbabilityMeasure (paramLaw L cη pη B C₀ R₀))
    (hdel : (paramLaw L cη pη B C₀ R₀).map (fun ϖ (i : Fin k) => ϖ (Fin.castLE hLk i)) ≤
      ENNReal.ofReal (1 + δ) • Measure.pi (fun _ : Fin k =>
        (KineticRiesz.LaneG.densLaw cη).prod (KineticRiesz.LaneG.densLaw pη)))
    (hδ : 0 ≤ δ)
    {gg : (Fin L → Pos d × Pos d) × Bool → Phase d → ℝ} (hggm : Measurable (Function.uncurry gg))
    {cp : (Fin L → Pos d × Pos d) × Bool → Fin L → Phase d → ℝ}
    (hcpm : ∀ j, Measurable (fun q : ((Fin L → Pos d × Pos d) × Bool) × Phase d => cp q.1 j q.2))
    {K : Set (Phase d)} {f : Phase d → ℝ} (hfm : Measurable f) (hfP : IsProbDensity f)
    {Mj : Bool → Phase d → Pos d × Pos d → ℝ≥0∞} (hMjm : ∀ b z, Measurable (Mj b z))
    {e₁ : ℝ} (he₁ : 0 ≤ e₁)
    (hbr : ∀ b, ∀ z ∈ K, ∫⁻ q, Mj b z q
      ∂((KineticRiesz.LaneG.densLaw cη).prod (KineticRiesz.LaneG.densLaw pη)) ≤
        ENNReal.ofReal ((1 + e₁) * f z))
    {a : ℝ} (ha : 0 ≤ a)
    (hgood : ∀ᵐ ϖ ∂(paramLaw L cη pη B C₀ R₀), ∀ b : Bool,
      (∀ z, gg (ϖ, b) z = (1 / (L : ℝ)) * ∑ j, cp (ϖ, b) j z) ∧
      (∀ j z, 0 ≤ cp (ϖ, b) j z) ∧
      (∀ j, ∫⁻ z, ENNReal.ofReal (cp (ϖ, b) j z) = 1) ∧
      (∀ j z, cp (ϖ, b) j z ≠ 0 → z ∈ K) ∧
      (∀ j z, ENNReal.ofReal (cp (ϖ, b) j z) ≤ Mj b z (ϖ j)) ∧
      (∀ j z, cp (ϖ, b) j z ≤ a * f z)) :
    klDiv ((paramLaw L cη pη B C₀ R₀).prod (ProbabilityTheory.uniformOn (Set.univ : Set Bool))
        |>.bind (fun ϖ => Measure.pi fun _ : Fin k => densMeas (gg ϖ))) (prodLaw f k) ≤
      ENNReal.ofReal ((1 - ((Finset.univ.filter (fun σ : Fin k → Fin L =>
          Function.Injective σ))ᶜ.card : ℝ) / Fintype.card (Fin k → Fin L)) *
          Real.log ((1 + δ) * (1 + e₁) ^ k) +
        (((Finset.univ.filter (fun σ : Fin k → Fin L => Function.Injective σ))ᶜ.card : ℝ) /
          Fintype.card (Fin k → Fin L)) * Real.log (max 1 (a ^ k))) := by
  set π := paramLaw L cη pη B C₀ R₀
  set ν₀ := (KineticRiesz.LaneG.densLaw cη).prod (KineticRiesz.LaneG.densLaw pη)
  have hfnn : ∀ z, 0 ≤ f z := hfP.1
  set PL := π.prod (ProbabilityTheory.uniformOn (Set.univ : Set Bool))
  set R : (Fin L → Pos d × Pos d) × Bool → (Fin k → Phase d) → ℝ≥0∞ :=
    fun q Z => ∏ i, ENNReal.ofReal (gg q (Z i))
  set ρs : (Fin k → Fin L) → (Fin L → Pos d × Pos d) × Bool → (Fin k → Phase d) → ℝ≥0∞ :=
    fun σ q Z => ∏ i, ENNReal.ofReal (cp q (σ i) (Z i))
  set φ : (Fin k → Phase d) → ℝ≥0∞ := fun Z => ∏ i, ENNReal.ofReal (f (Z i))
  have hρm : ∀ σ, Measurable (Function.uncurry (ρs σ)) := fun σ =>
    Finset.measurable_prod _ fun i _ => ((hcpm (σ i)).comp (measurable_fst.prodMk
      ((measurable_pi_apply i).comp measurable_snd))).ennreal_ofReal
  have hRm : Measurable (Function.uncurry R) :=
    Finset.measurable_prod _ fun i _ => (hggm.comp (measurable_fst.prodMk
      ((measurable_pi_apply i).comp measurable_snd))).ennreal_ofReal
  have e1 : (fun ϖ => Measure.pi fun _ : Fin k => densMeas (gg ϖ)) =
      fun ϖ => (volume : Measure (Fin k → Phase d)).withDensity (R ϖ) := funext fun ϖ =>
    pi_densMeas_eq (show Measurable (gg ϖ) from hggm.comp (measurable_const.prodMk measurable_id)) k
  have e2 : prodLaw f k = (volume : Measure (Fin k → Phase d)).withDensity φ :=
    pi_densMeas_eq hfm k
  have : IsProbabilityMeasure (densMeas f) := isProbabilityMeasure_densMeas hfP
  have : IsProbabilityMeasure ((volume : Measure (Fin k → Phase d)).withDensity φ) := by
    rw [← e2]; unfold prodLaw; infer_instance
  have : SFinite π := by
    have := sigmaFinite_densLaw cη
    have := sigmaFinite_densLaw pη
    show SFinite (ProbabilityTheory.cond _ _)
    unfold ProbabilityTheory.cond
    infer_instance
  have : SigmaFinite (volume : Measure (Phase d)) := by
    show SigmaFinite ((volume : Measure (Pos d)).prod volume); infer_instance
  have : SigmaFinite (volume : Measure (Fin k → Phase d)) := by rw [volume_pi]; infer_instance
  set I : Finset (Fin k → Fin L) := Finset.univ.filter Function.Injective
  have hI : I.Nonempty := ⟨Fin.castLE hLk, by simp [I, Fin.castLE_injective]⟩
  set M₁r : ℝ := (1 + δ) * (1 + e₁) ^ k
  set M₂r : ℝ := max 1 (a ^ k)
  have hM₁r : 1 ≤ M₁r := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
  have hM₁ : (1 : ℝ≥0) ≤ M₁r.toNNReal := Real.one_le_toNNReal.2 hM₁r
  have hM₂ : (1 : ℝ≥0) ≤ M₂r.toNNReal := Real.one_le_toNNReal.2 (le_max_left _ _)
  have hRae : ∀ᵐ q ∂PL, ∀ Z, R q Z =
      (Fintype.card (Fin k → Fin L) : ℝ≥0∞)⁻¹ * ∑ σ, ρs σ q Z := by
    refine ae_prodBool π (p := fun q => ∀ Z, R q Z =
      (Fintype.card (Fin k → Fin L) : ℝ≥0∞)⁻¹ * ∑ σ, ρs σ q Z) ?_
    filter_upwards [hgood] with ϖ hϖ b Z
    obtain ⟨hsum', hnn', -⟩ := hϖ b
    simp only [R, ρs, hsum']
    exact prod_avg_expand hL (fun j x => cp (ϖ, b) j x) (fun j x => hnn' j x) Z
  have hρ1 : ∀ σ, ∀ᵐ q ∂PL, ∫⁻ Z, ρs σ q Z = 1 := fun σ => by
    refine ae_prodBool π (p := fun q => ∫⁻ Z, ρs σ q Z = 1) ?_
    filter_upwards [hgood] with ϖ hϖ b
    obtain ⟨-, -, hint, -⟩ := hϖ b
    simp only [ρs]
    rw [lintegral_prod_ofReal (f := fun i z => cp (ϖ, b) (σ i) z)
      (fun i => (hcpm (σ i)).comp (measurable_const.prodMk measurable_id))]
    simp [hint]
  have hcpK : ∀ᵐ ϖ ∂π, ∀ b j z, ENNReal.ofReal (cp (ϖ, b) j z) ≤
      K.indicator (fun _ => (1 : ℝ≥0∞)) z * Mj b z (ϖ j) := by
    filter_upwards [hgood] with ϖ hϖ b j z
    obtain ⟨-, -, -, hK', hmaj, -⟩ := hϖ b
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz, one_mul]; exact hmaj j z
    · have h0 : cp (ϖ, b) j z = 0 := by by_contra hne; exact hz (hK' j z hne)
      rw [h0, ENNReal.ofReal_zero]; exact zero_le
  have h₂ : ∀ σ ∉ I, ∀ᵐ q ∂PL, ∀ Z, ρs σ q Z ≤ (M₂r.toNNReal : ℝ≥0∞) * φ Z := fun σ _ => by
    refine ae_prodBool π (p := fun q => ∀ Z, ρs σ q Z ≤ (M₂r.toNNReal : ℝ≥0∞) * φ Z) ?_
    filter_upwards [hgood] with ϖ hϖ b Z
    obtain ⟨-, -, -, -, -, hsup⟩ := hϖ b
    have hfac : ∀ i, ENNReal.ofReal (cp (ϖ, b) (σ i) (Z i)) ≤
        ENNReal.ofReal a * ENNReal.ofReal (f (Z i)) := fun i => by
      rw [← ENNReal.ofReal_mul ha]
      exact ENNReal.ofReal_le_ofReal (hsup _ _)
    calc ρs σ (ϖ, b) Z ≤ ∏ i, (ENNReal.ofReal a * ENNReal.ofReal (f (Z i))) :=
          Finset.prod_le_prod fun i _ => hfac i
      _ = ENNReal.ofReal (a ^ k) * φ Z := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ENNReal.ofReal_pow ha]
      _ ≤ (M₂r.toNNReal : ℝ≥0∞) * φ Z := by
          gcongr
          exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have h₁ : ∀ σ ∈ I, ∀ Z, ∫⁻ q, ρs σ q Z ∂PL ≤ (M₁r.toNNReal : ℝ≥0∞) * φ Z := fun σ hσ Z => by
    have hσi : Function.Injective σ := (Finset.mem_filter.1 hσ).2
    have hFm : Measurable fun q => ρs σ q Z :=
      (hρm σ).comp (measurable_id.prodMk measurable_const)
    rw [lintegral_prod_uniformBool π hFm]
    have hbranch : ∀ b, ∫⁻ ϖ, ρs σ (ϖ, b) Z ∂π ≤ (M₁r.toNNReal : ℝ≥0∞) * φ Z := fun b => by
      set H : Fin k → Pos d × Pos d → ℝ≥0∞ := fun i q =>
        K.indicator (fun _ => (1 : ℝ≥0∞)) (Z i) * Mj b (Z i) q
      have hHm : ∀ i, Measurable (H i) := fun i => measurable_const.mul (hMjm b (Z i))
      calc ∫⁻ ϖ, ρs σ (ϖ, b) Z ∂π ≤ ∫⁻ ϖ, ∏ i, H i (ϖ (σ i)) ∂π := by
            refine lintegral_mono_ae (hcpK.mono fun ϖ hϖ => ?_)
            exact Finset.prod_le_prod fun i _ => hϖ b (σ i) (Z i)
        _ ≤ ENNReal.ofReal (1 + δ) * ∏ i, ∫⁻ q, H i q ∂ν₀ :=
            lintegral_paramLaw_prod_le hLk hdel hσi hHm
        _ ≤ ENNReal.ofReal (1 + δ) * ∏ i, ENNReal.ofReal ((1 + e₁) * f (Z i)) := by
            gcongr with i
            simp only [H]
            rw [lintegral_const_mul _ (hMjm b (Z i))]
            by_cases hz : Z i ∈ K
            · rw [indicator_of_mem hz, one_mul]; exact hbr b (Z i) hz
            · rw [indicator_of_notMem hz, zero_mul]; exact zero_le
        _ = (M₁r.toNNReal : ℝ≥0∞) * φ Z := by
            have e : ∀ i, ENNReal.ofReal ((1 + e₁) * f (Z i)) =
                ENNReal.ofReal (1 + e₁) * ENNReal.ofReal (f (Z i)) := fun i =>
              ENNReal.ofReal_mul (by linarith)
            simp_rw [e]
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← mul_assoc, ← ENNReal.ofReal_pow (by linarith),
              ← ENNReal.ofReal_mul (by linarith)]
            rfl
    calc 2⁻¹ * (∫⁻ ϖ, ρs σ (ϖ, true) Z ∂π + ∫⁻ ϖ, ρs σ (ϖ, false) Z ∂π)
        ≤ 2⁻¹ * ((M₁r.toNNReal : ℝ≥0∞) * φ Z + (M₁r.toNNReal : ℝ≥0∞) * φ Z) := by
          gcongr
          · exact hbranch true
          · exact hbranch false
      _ = (M₁r.toNNReal : ℝ≥0∞) * φ Z := by
          rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
            one_mul]
  have hmain := klDiv_block_le PL (volume : Measure (Fin k → Phase d)) I hI hρm hρ1 hRm hRae
    hM₁ hM₂ h₁ h₂
  rw [e1, e2]
  have c1 : ((M₁r.toNNReal : ℝ≥0) : ℝ) = M₁r := Real.coe_toNNReal _ (by linarith)
  have c2 : ((M₂r.toNNReal : ℝ≥0) : ℝ) = M₂r := Real.coe_toNNReal _ (by
    exact le_trans zero_le_one (le_max_left _ _))
  rw [c1, c2] at hmain
  exact hmain

end KineticRiesz.Impl.LaneH
