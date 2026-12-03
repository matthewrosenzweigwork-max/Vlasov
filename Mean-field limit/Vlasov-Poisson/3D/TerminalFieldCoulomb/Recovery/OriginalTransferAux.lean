import Mathlib
import TerminalFieldCoulomb.Recovery.AuxAcceptedZa
import TerminalFieldCoulomb.Hierarchy.JLimitProduct
import TerminalFieldCoulomb.Prep.ParamHelpers
import TerminalFieldCoulomb.Comparison.KernelLp

/-!
# Inputs of `rec_original_transfer` (the corresponding source passage; advisory A91 steps (1)–(4))

* `exists_aux_accepted_sde`: on the accepted space `(Ω × ℝ, P'[|𝒜])` (with `P'(𝒜) ≠ 0`) a
  Brownian filtration, an adapted initial datum `Y₀ = (X₀, V₀) ∘ fst` a.s., and a collision-free
  strong solution `Y` of `eq:aux` with lifetime `τ = ⊤` a.s.; also its pathwise form driven by
  `W ∘ fst`, measurability and continuity (the inputs of `rec_noclip`, `rec_aux_path_vp` and
  `hag_noClip_accepted`). Same construction as `exists_aux_accepted`, keeping the SDE data.
* `map_symm_withDensity_of_measurePreserving`, `map_eq_preparedLaw_of_phase`: the accepted law
  on `Fin N → Phase` (`accepted_law_enlarged`) is the prepared law `preparedDensityPS` on `PS N`.
* `edist_pathSpace_le_iSup`, `edist_phase_sq_eq`: the path distance is at most the supremum of
  the pointwise distances; `|(x,v) − (x',v')|² = |x − x'|² + |v − v'|²` (haux bridge).
* `aux_rate_le_div_RParam` (the corresponding source passage): `κ ≤ C a ≤ C√ν`, `b(T)² ≤ ν ≤ e^{-Γ}` and
  `(1+R)^16 √ν ≤ C e^{-(1/2 − 16/100)Γ}` give
  `C((1+R)^16 κ + b(T)² + (1+R)^4 √ν) ≤ C (2^16 e³ + 1 + 2^4) / R`.
-/

namespace TerminalFieldCoulomb.Recovery

open Set MeasureTheory ProbabilityTheory Filter Function
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Hierarchy
  TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Prep

section Law

/-- Pushing a density forward along the inverse of a measure-preserving equivalence. -/
theorem map_symm_withDensity_of_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β)
    (he : MeasurePreserving e μ ν) (g : β → ℝ≥0∞) :
    (ν.withDensity g).map e.symm = μ.withDensity (g ∘ e) := by
  ext S hS
  rw [Measure.map_apply e.symm.measurable hS, withDensity_apply _ (e.symm.measurable hS),
    withDensity_apply _ hS]
  rw [← he.setLIntegral_comp_preimage_emb e.measurableEmbedding]
  rw [show e ⁻¹' (e.symm ⁻¹' S) = S by ext x; simp]
  rfl

/-- **The accepted law in `PS N` form**: a launch `Z` whose phase coordinates have density
`p⁻¹ f₀^{⊗N} acceptFactor` on `Fin N → Phase` has law `preparedDensityPS χ η R p f₀` on `PS N`. -/
theorem map_eq_preparedLaw_of_phase {N : ℕ} {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {Z : Ω' → PS N} (hZ : Measurable Z) {χ η : ℝ → ℝ} {R p : ℝ} {f₀ : Phase → ℝ}
    (h : Q.map (fun ω i => phase ((Z ω).1 i) ((Z ω).2 i)) =
      volume.withDensity fun z : Fin N → Phase =>
        ENNReal.ofReal (p⁻¹ * (∏ i, f₀ (z i)) * acceptFactor χ η R N (fun i => (z i).pos))) :
    Q.map Z = volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η R p f₀ y) := by
  set e := (labelEquiv N).trans (toPhaseN N) with he
  have hmp := measurePreserving_psPhase N
  have hZe : (fun ω i => phase ((Z ω).1 i) ((Z ω).2 i)) = e ∘ Z := by
    funext ω i; exact (psPhase_apply (Z ω) i).symm
  have hZ' : Z = e.symm ∘ (e ∘ Z) := by funext ω; simp
  rw [hZ', ← Measure.map_map e.symm.measurable (e.measurable.comp hZ), ← hZe, h,
    map_symm_withDensity_of_measurePreserving e hmp]
  rfl

end Law

section PathDist

/-- The sup distance on `𝒞 = C([0,T]; ℝ⁶)` is at most the supremum of pointwise distances. -/
theorem edist_pathSpace_le_iSup {T : ℝ} (γ δ : PathSpace T) :
    edist γ δ ≤ ⨆ s : Icc (0 : ℝ) T, edist (γ s) (δ s) := by
  set S := ⨆ s : Icc (0 : ℝ) T, edist (γ s) (δ s)
  by_cases hS : S = ⊤
  · rw [hS]; exact le_top
  rw [edist_dist, ← ENNReal.ofReal_toReal hS]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (ContinuousMap.dist_le ENNReal.toReal_nonneg).2 fun s => ?_
  rw [dist_edist]
  exact ENNReal.toReal_mono hS (le_iSup (fun s : Icc (0 : ℝ) T => edist (γ s) (δ s)) s)

/-- `|(x,v) − (x',v')|² = |x − x'|² + |v − v'|²` in `ℝ⁶`. -/
theorem edist_phase_sq_eq (x v x' v' : Space) :
    edist (phase x v) (phase x' v') ^ 2 = ENNReal.ofReal (‖x - x'‖ ^ 2 + ‖v - v'‖ ^ 2) := by
  rw [edist_dist, ← ENNReal.ofReal_pow dist_nonneg, dist_eq_norm, phase, phase,
    ← WithLp.toLp_sub, WithLp.prod_norm_sq_eq_of_L2]
  rfl

end PathDist

section Rate

/-- **The the corresponding source passage rate**: with `Γ_N ≥ 0`, `a^{-3/q} ≤ e³` and `b(T)² ≤ ν`, the `eq:auxpath` bound is
at most `C (2^16 e³ + 1 + 2^4) / R`. -/
theorem aux_rate_le_div_RParam {N : ℕ} {ν A T C : ℝ} (hN : 1 ≤ N) (hν : 0 < ν) (hΓ : 0 ≤ gammaN N ν)
    (ha3 : aParam N ν ^ (-3 / (qParam N ν : ℝ)) ≤ Real.exp 3)
    (hb : bParam A N ν T ^ 2 ≤ ν) (hC : 0 ≤ C) :
    C * ((1 + RParam N ν) ^ 16 * Comparison.kappa (aParam N ν) (qParam N ν) +
        bParam A N ν T ^ 2 + (1 + RParam N ν) ^ 4 * Real.sqrt ν) ≤
      C * (2 ^ 16 * Real.exp 3 + 1 + 2 ^ 4) / RParam N ν := by
  set G := gammaN N ν with hG
  set R := RParam N ν with hR
  have hRe : R = Real.exp (G / 100) := rfl
  have hR1 : 1 ≤ R := by rw [hRe]; exact Real.one_le_exp (by positivity)
  have hR0 : 0 < R := by linarith
  have hRinv : R⁻¹ = Real.exp (-(G / 100)) := by rw [hRe, Real.exp_neg]
  have ha0 := aParam_pos hN hν
  have hνG : ν ≤ Real.exp (-G) := nu_le_exp_neg_gammaN hν
  have hsq : Real.sqrt ν ≤ Real.exp (-G / 2) := by
    rw [Real.sqrt_le_iff]
    refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [← Real.exp_nat_mul]; convert hνG using 2; push_cast; ring
  have hκ : Comparison.kappa (aParam N ν) (qParam N ν) ≤ Real.exp 3 * Real.exp (-G / 2) := by
    unfold Comparison.kappa
    rw [sub_eq_add_neg, Real.rpow_add ha0, Real.rpow_one]
    calc aParam N ν * aParam N ν ^ (-(3 / (qParam N ν : ℝ)))
        ≤ Real.sqrt ν * Real.exp 3 := by
          refine mul_le_mul (aParam_le_sqrt hN hν hΓ) ?_ (by positivity) (Real.sqrt_nonneg _)
          rw [← neg_div]; exact ha3
      _ ≤ Real.exp (-G / 2) * Real.exp 3 :=
          mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
      _ = _ := mul_comm _ _
  have h2R : 1 + R ≤ 2 * R := by linarith
  have hR16 : (1 + R) ^ 16 ≤ 2 ^ 16 * Real.exp (16 * G / 100) := by
    calc (1 + R) ^ 16 ≤ (2 * R) ^ 16 := pow_le_pow_left₀ (by linarith) h2R 16
      _ = 2 ^ 16 * Real.exp (16 * G / 100) := by
          rw [mul_pow, hRe, ← Real.exp_nat_mul]; push_cast; ring_nf
  have hR4 : (1 + R) ^ 4 ≤ 2 ^ 4 * Real.exp (4 * G / 100) := by
    calc (1 + R) ^ 4 ≤ (2 * R) ^ 4 := pow_le_pow_left₀ (by linarith) h2R 4
      _ = 2 ^ 4 * Real.exp (4 * G / 100) := by
          rw [mul_pow, hRe, ← Real.exp_nat_mul]; push_cast; ring_nf
  have hE := Real.exp_pos
  have t1 : (1 + R) ^ 16 * Comparison.kappa (aParam N ν) (qParam N ν) ≤
      2 ^ 16 * Real.exp 3 * R⁻¹ := by
    have hk0 : 0 ≤ Comparison.kappa (aParam N ν) (qParam N ν) := by
      unfold Comparison.kappa; exact Real.rpow_nonneg ha0.le _
    calc _ ≤ (2 ^ 16 * Real.exp (16 * G / 100)) * (Real.exp 3 * Real.exp (-G / 2)) :=
          mul_le_mul hR16 hκ hk0 (by positivity)
      _ = 2 ^ 16 * Real.exp 3 * Real.exp (16 * G / 100 + -G / 2) := by
          rw [Real.exp_add]; ring
      _ ≤ 2 ^ 16 * Real.exp 3 * R⁻¹ := by
          rw [hRinv]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  have t2 : bParam A N ν T ^ 2 ≤ R⁻¹ := by
    rw [hRinv]; exact hb.trans (hνG.trans (Real.exp_le_exp.2 (by linarith)))
  have t3 : (1 + R) ^ 4 * Real.sqrt ν ≤ 2 ^ 4 * R⁻¹ := by
    calc _ ≤ (2 ^ 4 * Real.exp (4 * G / 100)) * Real.exp (-G / 2) :=
          mul_le_mul hR4 hsq (Real.sqrt_nonneg _) (by positivity)
      _ = 2 ^ 4 * Real.exp (4 * G / 100 + -G / 2) := by rw [Real.exp_add]; ring
      _ ≤ 2 ^ 4 * R⁻¹ := by
          rw [hRinv]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  rw [mul_div_assoc, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ hC
  linarith

end Rate

section Accepted

variable {N : ℕ} {f₀ : Phase → ℝ} {χ η : ℝ → ℝ} {L R : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X₀ V₀ : Ω → Fin N → Space} {W : Fin N → ℝ≥0 → Ω → Space}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ} {a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν : ℝ}

/-- **The accepted auxiliary strong solution** (A28(2), A44(c),(d); the corresponding source passage, the corresponding source passage). -/
theorem exists_aux_accepted_sde (hη : IsExcessCut η L) (hL0 : 0 ≤ L) (hχ : IsAcceptCut χ)
    (hR : 0 < R) (hN : 1 ≤ N) (hL : IsStandardLaunch P N f₀ X₀ V₀ W)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (ha : 0 < a) (hb : Continuous b)
    (hbpos : ∀ s, 0 < b s) (hE : IsLipSpaceField E)
    (hEb : ∀ T : ℝ, ∃ C, ∀ s ∈ Icc 0 T, ∀ x, ‖E s x‖ ≤ C) (hν : 0 ≤ ν)
    (hp : (P.prod (volume.restrict (Icc (0 : ℝ) 1)))
      {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)} ≠ 0) :
    IsProbabilityMeasure ((P.prod (volume.restrict (Icc (0 : ℝ) 1)))[|
        {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)}]) ∧
    ∃ (ℱ : Filtration ℝ (inferInstance : MeasurableSpace (Ω × ℝ)))
      (W' : ℝ≥0 → Ω × ℝ → Fin N × Fin 3 → ℝ) (Y₀ : Ω × ℝ → PS N)
      (τ : Ω × ℝ → WithTop ℝ) (Y : ℝ → Ω × ℝ → PS N),
      HRS.IsBrownianFiltration ((P.prod (volume.restrict (Icc (0 : ℝ) 1)))[|
        {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)}]) ℱ W' ∧
      (∀ t : ℝ, Measurable[ℱ t] Y₀) ∧
      (∀ᵐ ω' ∂((P.prod (volume.restrict (Icc (0 : ℝ) 1)))[|
          {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)}]),
        Y₀ ω' = ((X₀ ω'.1, V₀ ω'.1) : PS N)) ∧
      HRS.IsAdditiveSDESolution ((P.prod (volume.restrict (Icc (0 : ℝ) 1)))[|
          {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)}]) ℱ W'
        (auxDrift ψ ξ a b E N) (noiseVec N ν) Y₀ τ Y ∧
      (∀ᵐ ω' ∂((P.prod (volume.restrict (Icc (0 : ℝ) 1)))[|
          {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)}]), τ ω' = ⊤) ∧
      (∀ ω', ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω' → Y t ω' ∈ noColl N) ∧
      (∀ᵐ ω' ∂((P.prod (volume.restrict (Icc (0 : ℝ) 1)))[|
          {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)}]),
        HRS.IsPathSolution (auxDrift ψ ξ a b E N) (noiseVec N ν)
          (noisePath fun t i => W i t ω'.1) ((X₀ ω'.1, V₀ ω'.1) : PS N) (τ ω')
          fun t => Y t ω') ∧
      (∀ s, Measurable (Y s)) ∧
      (∀ ω' (t : ℝ), 0 ≤ t → (t : WithTop ℝ) < τ ω' →
        ContinuousOn (fun s => Y s ω') (Icc 0 t)) ∧
      ∀ T : ℝ, MeasurableSet {ω' | (T : WithTop ℝ) < τ ω'} := by
  classical
  obtain ⟨hP', -, hL', hsm, -, hind, -⟩ := enlarge_launch hL
  obtain ⟨hQp, -, W', hW'm, hae, hBF, hY0m⟩ :=
    accepted_brownianFiltration hη hL0 hχ hR hN hL' hsm hind hp
  set Q : Measure (Ω × ℝ) := (P.prod (volume.restrict (Icc (0 : ℝ) 1)))[|
    {ω' : Ω × ℝ | ω'.2 < acceptFactor χ η R N (X₀ ω'.1)}] with hQdef
  set ℱ := HRS.generatedFiltration Q (fun ω' => ((X₀ ω'.1, V₀ ω'.1) : PS N)) hL'.1 W' hW'm
    with hℱ
  set Y0 : Ω × ℝ → PS N := fun ω' => (X₀ ω'.1, V₀ ω'.1) with hY0def
  set Y₀ : Ω × ℝ → PS N := fun ω' => if Y0 ω' ∈ noColl N then Y0 ω' else refPoint N
    with hY₀def
  have hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀ := fun t =>
    Measurable.ite (hY0m t (isOpen_noColl N).measurableSet) (hY0m t) measurable_const
  have hY₀U : ∀ ω', Y₀ ω' ∈ noColl N := fun ω' => by
    show (if Y0 ω' ∈ noColl N then Y0 ω' else refPoint N) ∈ noColl N
    by_cases h : Y0 ω' ∈ noColl N
    · simp [h]
    · simp [h, refPoint_mem N]
  have hY₀ae : ∀ᵐ ω' ∂Q, Y₀ ω' = Y0 ω' := by
    filter_upwards [cond_absolutelyContinuous.ae_le (ae_noColl_init hL')] with ω' h
    simp only [hY₀def, hY0def] at h ⊢
    simp [h]
  obtain ⟨τ, Y, hτ, hτtop, hsol, hU, -⟩ :=
    aux_wellposed (P := Q) hBF hψ hξ ha hb hbpos hE hEb hν Y₀ hY₀ hY₀U
  refine ⟨hQp, ℱ, W', Y₀, τ, Y, hBF, hY₀, hY₀ae, hsol, hτtop, hU, ?_, fun s => ?_,
    hsol.cont, fun T => ?_⟩
  · filter_upwards [hsol.isPathSolution, hae, hY₀ae] with ω' h1 h2 h3
    have e : (fun t => W' t ω') = noisePath (fun t i => W i t ω'.1) := funext h2
    rw [e, h3] at h1
    exact h1
  · exact (hsol.adapted s).mono (ℱ.le s) le_rfl
  · have e : {ω' | (T : WithTop ℝ) < τ ω'} = {ω' | τ ω' ≤ T}ᶜ := by
      ext ω'; simp [not_le]
    rw [e]
    exact (ℱ.le T _ (hτ T)).compl

end Accepted

end TerminalFieldCoulomb.Recovery
