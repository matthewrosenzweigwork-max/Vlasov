module

public import KineticRiesz.Impl.LaneH.GavgSup
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Lane H checked helpers: lem:gavg chain, node G7 (the mean, l.7794-7834), part 1
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidates, not anchors.
* `centerEvent_comp_perm`, `lintegral_paramLaw_coord`: the parameter law is exchangeable, so the average over
  components reduces to the first component ("Averaging over `j`", l.7834);
* `packet_nonneg`: `G_u ≥ 0` (transport along the flow);
* `lintegral_scaled_shift`, `lintegral_ideal_avg`: the change of variables `P = v - U`, `C = x - ℓ(uP + Y)`
  with Jacobian one (l.7819-7826), pointwise: the center-average of the ideal component density
  `ℓ^{-d} G_u(ℓ⁻¹(x - c) - u p, v - p)` is `∫ G_u(Y,U) c(x - ℓ(u(v-U) + Y)) p(v-U)`. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff
open KineticRiesz KineticRiesz.LaneH

variable {d : ℕ} {s : ℝ}

theorem centerEvent_comp_perm {L : ℕ} {B C₀ R₀ : ℝ} (τ : Equiv.Perm (Fin L))
    {ϖ : Fin L → Pos d × Pos d} (h : CenterEvent B C₀ R₀ ϖ) :
    CenterEvent B C₀ R₀ (fun l => ϖ (τ l)) := by
  refine ⟨fun i j hij => h.1 (τ i) (τ j) (τ.injective.ne hij), fun i R hR1 hR2 => ?_⟩
  have hc : (Finset.univ.filter (fun l => l ≠ i ∧ ‖(ϖ (τ l)).1 - (ϖ (τ i)).1‖ ≤ R)).card =
      (Finset.univ.filter (fun l => l ≠ τ i ∧ ‖(ϖ l).1 - (ϖ (τ i)).1‖ ≤ R)).card := by
    refine Finset.card_bij (fun l _ => τ l) (fun l hl => ?_) (fun a _ b _ hab => τ.injective hab)
      (fun b hb => ⟨τ.symm b, ?_, by simp⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      exact ⟨fun he => hl.1 (τ.injective he), hl.2⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      refine ⟨fun he => hb.1 ?_, by simpa using hb.2⟩
      rw [← he]; simp
  rw [hc]
  exact h.2 (τ i) R hR1 hR2

/-- Exchangeability: every coordinate of `π` has the same law. -/
theorem lintegral_paramLaw_coord {L : ℕ} (cη pη : Pos d → ℝ) (B C₀ R₀ : ℝ)
    (F : Pos d × Pos d → ℝ≥0∞) (i j : Fin L) :
    ∫⁻ ϖ, F (ϖ j) ∂(paramLaw L cη pη B C₀ R₀) = ∫⁻ ϖ, F (ϖ i) ∂(paramLaw L cη pη B C₀ R₀) := by
  have : SigmaFinite (KineticRiesz.LaneG.densLaw cη) := by
    unfold KineticRiesz.LaneG.densLaw; infer_instance
  have : SigmaFinite (KineticRiesz.LaneG.densLaw pη) := by
    unfold KineticRiesz.LaneG.densLaw; infer_instance
  set ν := (KineticRiesz.LaneG.densLaw cη).prod (KineticRiesz.LaneG.densLaw pη)
  set μ := Measure.pi fun _ : Fin L => ν
  set E := {ϖ : Fin L → Pos d × Pos d | CenterEvent B C₀ R₀ ϖ}
  set τ : Equiv.Perm (Fin L) := Equiv.swap i j
  set T := MeasurableEquiv.arrowCongr' τ (MeasurableEquiv.refl (Pos d × Pos d))
  have hT : ∀ ϖ, T ϖ = fun l => ϖ (τ.symm l) := fun ϖ => rfl
  have hmp : MeasurePreserving T μ μ :=
    measurePreserving_arrowCongr' (fun _ => ν) (fun _ => ν) τ _ (fun _ => MeasurePreserving.id ν)
  have hE : T ⁻¹' E = E := by
    ext ϖ
    simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, hT]
    constructor
    · intro h
      have := centerEvent_comp_perm τ h
      simpa using this
    · intro h
      exact centerEvent_comp_perm τ.symm h
  have key := hmp.setLIntegral_comp_preimage_emb T.measurableEmbedding (fun b => F (b i)) E
  rw [hE] at key
  simp only [hT] at key
  have hτ : τ.symm i = j := by simp [τ]
  rw [hτ] at key
  unfold paramLaw ProbabilityTheory.cond
  rw [lintegral_smul_measure, lintegral_smul_measure, key]

/-- `G_u ≥ 0` for every `u`. -/
theorem packet_nonneg (hs : 0 < s ∧ s < d) {G : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hG0nn : ∀ z, 0 ≤ G 0 z)
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ)
    (u : ℝ) (z : Phase d) : 0 ≤ G u z := by
  have ha : min u (-1) ≤ 0 := (min_le_right _ _).trans (by norm_num)
  have hb : (0 : ℝ) ≤ max u 1 := zero_le_one.trans (le_max_right _ _)
  have hab : min u (-1) < max u 1 := by
    have := min_le_right u (-1); have := le_max_right u 1; linarith
  obtain ⟨hU, hΦ⟩ := hG _ _ ha hb
  obtain ⟨Y, Yi, -, -, hinv, hconst, -⟩ := charFlow_eq_flow (Or.inl hs) hab ha hb hU.1 hΦ
  have hu : u ∈ Icc (min u (-1)) (max u 1) := ⟨min_le_left _ _, le_max_left _ _⟩
  have h := hconst u hu (Yi u z)
  rw [(hinv u).2 z] at h
  rw [h]
  exact hG0nn _

/-- `∫ φ = ℓ^d ∫ φ(a - ℓY) dY`. -/
theorem lintegral_scaled_shift {ℓ : ℝ} (hℓ : 0 < ℓ) (a : Pos d) (φ : Pos d → ℝ≥0∞) :
    ∫⁻ c, φ c = ENNReal.ofReal (ℓ ^ d) * ∫⁻ Y, φ (a - ℓ • Y) := by
  have hemb : MeasurableEmbedding (fun Y : Pos d => ℓ • Y) :=
    (Homeomorph.smulOfNeZero ℓ hℓ.ne').isClosedEmbedding.measurableEmbedding
  have h1 : ∫⁻ Y, φ (a - ℓ • Y) = ∫⁻ t, φ (a - t) ∂(Measure.map (fun Y : Pos d => ℓ • Y) volume) :=
    (hemb.lintegral_map (fun t => φ (a - t))).symm
  rw [h1, Measure.map_addHaar_smul volume hℓ.ne', lintegral_smul_measure,
    lintegral_sub_left_eq_self (fun t => φ t) a, finrank_euclideanSpace_fin]
  rw [abs_of_pos (inv_pos.2 (pow_pos hℓ d)), smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (pow_pos hℓ d).le, mul_inv_cancel₀ (pow_pos hℓ d).ne', ENNReal.ofReal_one,
    one_mul]

/-- Center-average of the ideal component density (l.7819-7826), pointwise in `z`. -/
theorem lintegral_ideal_avg {ℓ u : ℝ} (hℓ : 0 < ℓ) {H : Phase d → ℝ} (hH : Measurable H)
    {cf pf : Pos d → ℝ} (hcf : Measurable cf) (hpf : Measurable pf) (z : Phase d) :
    ∫⁻ q : Pos d × Pos d, ENNReal.ofReal (cf q.1) * ENNReal.ofReal (pf q.2) *
        ENNReal.ofReal ((ℓ ^ d)⁻¹ * H (ℓ⁻¹ • (z.1 - q.1) - u • q.2, z.2 - q.2))
          ∂((volume : Measure (Pos d)).prod volume) =
      ∫⁻ w : Phase d, ENNReal.ofReal (H w) *
        ENNReal.ofReal (cf (z.1 - ℓ • (u • (z.2 - w.2) + w.1))) * ENNReal.ofReal (pf (z.2 - w.2))
          ∂((volume : Measure (Pos d)).prod volume) := by
  have hpow : 0 < ℓ ^ d := pow_pos hℓ d
  set F : Pos d × Pos d → ℝ≥0∞ := fun q => ENNReal.ofReal (cf q.1) * ENNReal.ofReal (pf q.2) *
    ENNReal.ofReal ((ℓ ^ d)⁻¹ * H (ℓ⁻¹ • (z.1 - q.1) - u • q.2, z.2 - q.2))
  have hFm : Measurable F := by
    refine ((hcf.comp measurable_fst).ennreal_ofReal.mul (hpf.comp measurable_snd).ennreal_ofReal).mul
      (measurable_const.mul (hH.comp (by fun_prop))).ennreal_ofReal
  rw [lintegral_prod_symm _ hFm.aemeasurable]
  -- inner change of variables in the center
  have hin : ∀ P : Pos d, ∫⁻ c, F (c, P) = ∫⁻ Y, ENNReal.ofReal (H (Y, z.2 - P)) *
      ENNReal.ofReal (cf (z.1 - ℓ • (u • P + Y))) * ENNReal.ofReal (pf P) := fun P => by
    rw [lintegral_scaled_shift hℓ (z.1 - ℓ • (u • P)) (fun c => F (c, P))]
    have he : ∀ Y : Pos d, F (z.1 - ℓ • (u • P) - ℓ • Y, P) = ENNReal.ofReal (ℓ ^ d)⁻¹ *
        (ENNReal.ofReal (H (Y, z.2 - P)) * ENNReal.ofReal (cf (z.1 - ℓ • (u • P + Y))) *
          ENNReal.ofReal (pf P)) := fun Y => by
      have hY : ℓ⁻¹ • (z.1 - (z.1 - ℓ • (u • P) - ℓ • Y)) - u • P = Y := by
        rw [sub_sub, sub_sub_cancel, smul_add]
        simp only [smul_smul, ← mul_assoc, inv_mul_cancel₀ hℓ.ne', one_mul, one_smul]
        abel
      have hc : z.1 - ℓ • (u • P) - ℓ • Y = z.1 - ℓ • (u • P + Y) := by rw [smul_add, sub_sub]
      simp only [F]
      rw [hY, ENNReal.ofReal_mul (inv_nonneg.2 hpow.le), hc]
      ring
    simp only [he]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      ← ENNReal.ofReal_mul hpow.le, mul_inv_cancel₀ hpow.ne', ENNReal.ofReal_one, one_mul]
  simp only [hin]
  -- outer substitution `P = v - U`
  rw [← lintegral_sub_left_eq_self (fun P => ∫⁻ Y, ENNReal.ofReal (H (Y, z.2 - P)) *
      ENNReal.ofReal (cf (z.1 - ℓ • (u • P + Y))) * ENNReal.ofReal (pf P)) z.2]
  simp only [sub_sub_cancel]
  have hGm : Measurable fun w : Phase d => ENNReal.ofReal (H w) *
      ENNReal.ofReal (cf (z.1 - ℓ • (u • (z.2 - w.2) + w.1))) * ENNReal.ofReal (pf (z.2 - w.2)) := by
    exact (hH.ennreal_ofReal.mul (hcf.comp (by fun_prop)).ennreal_ofReal).mul
      (hpf.comp (by fun_prop)).ennreal_ofReal
  rw [lintegral_prod_symm _ hGm.aemeasurable]

end KineticRiesz.Impl.LaneH
