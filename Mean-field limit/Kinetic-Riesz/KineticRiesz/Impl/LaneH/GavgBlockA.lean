module

public import KineticRiesz.Impl.LaneH.GavgMeanBranch
public import KineticRiesz.LaneG.FailureProduct

/-! # Lane H checked helpers: lem:gavg chain, node G8 (block average), part A: per-sample ingredients
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidates, not anchors.
* `lintegral_paramLaw_perm`, `exists_perm_castLE`, `lintegral_paramLaw_inj`: `π` is exchangeable, so distinct
  indices `σ` sample like the first `k` centers;
* `lintegral_paramLaw_prod_le`: "the integral of their product costs at most `1+o_L(1)` times the product of their
  integrals under independent restricted sampling" (k-center deletion, l.7845-7848);
* `comp_eq_loc`: on the separation event the components have disjoint spatial supports, so
  `g_j = L g 1{|x - c_j| ≤ ρ}` (this makes the components measurable functions of the centers);
* `majorant`, `ofReal_comp_le_majorant`, `majorant_int_le`: the majorant of l.7796-7800 and its integral
  `≤ (1+ε) f°` at points of `K_η` (l.7817-7834 without the deletion factor). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff
open KineticRiesz KineticRiesz.LaneH

variable {d : ℕ} {s : ℝ}

theorem lintegral_paramLaw_perm {L : ℕ} (cη pη : Pos d → ℝ) (B C₀ R₀ : ℝ)
    (τ : Equiv.Perm (Fin L)) (F : (Fin L → Pos d × Pos d) → ℝ≥0∞) :
    ∫⁻ ϖ, F (fun l => ϖ (τ l)) ∂(paramLaw L cη pη B C₀ R₀) =
      ∫⁻ ϖ, F ϖ ∂(paramLaw L cη pη B C₀ R₀) := by
  have := sigmaFinite_densLaw cη
  have := sigmaFinite_densLaw pη
  set ν := (KineticRiesz.LaneG.densLaw cη).prod (KineticRiesz.LaneG.densLaw pη)
  set μ := Measure.pi fun _ : Fin L => ν
  set E := {ϖ : Fin L → Pos d × Pos d | CenterEvent B C₀ R₀ ϖ}
  set T := MeasurableEquiv.arrowCongr' τ.symm (MeasurableEquiv.refl (Pos d × Pos d))
  have hT : ∀ ϖ, T ϖ = fun l => ϖ (τ l) := fun ϖ => rfl
  have hmp : MeasurePreserving T μ μ :=
    measurePreserving_arrowCongr' (fun _ => ν) (fun _ => ν) τ.symm _
      (fun _ => MeasurePreserving.id ν)
  have hE : T ⁻¹' E = E := by
    ext ϖ
    simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, hT]
    constructor
    · intro h
      have := centerEvent_comp_perm τ.symm h
      simpa using this
    · intro h
      exact centerEvent_comp_perm τ h
  have key := hmp.setLIntegral_comp_preimage_emb T.measurableEmbedding F E
  rw [hE] at key
  simp only [hT] at key
  unfold paramLaw ProbabilityTheory.cond
  rw [lintegral_smul_measure, lintegral_smul_measure, key]

theorem exists_perm_castLE {k L : ℕ} (hk : k ≤ L) {σ : Fin k → Fin L}
    (hσ : Function.Injective σ) : ∃ τ : Equiv.Perm (Fin L), ∀ i, τ (Fin.castLE hk i) = σ i := by
  have hc : Function.Injective (Fin.castLE hk) := Fin.castLE_injective hk
  let e : {x // x ∈ Set.range (Fin.castLE hk)} ≃ {x // x ∈ Set.range σ} :=
    (Equiv.ofInjective _ hc).symm.trans (Equiv.ofInjective σ hσ)
  refine ⟨e.extendSubtype, fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e _ ⟨i, rfl⟩]
  have h1 : (Equiv.ofInjective _ hc).symm ⟨Fin.castLE hk i, ⟨i, rfl⟩⟩ = i :=
    Equiv.ofInjective_symm_apply hc i
  simp only [e, Equiv.trans_apply, h1, Equiv.ofInjective_apply]

theorem lintegral_paramLaw_inj {k L : ℕ} (hk : k ≤ L) (cη pη : Pos d → ℝ) (B C₀ R₀ : ℝ)
    {σ : Fin k → Fin L} (hσ : Function.Injective σ) (F : (Fin k → Pos d × Pos d) → ℝ≥0∞) :
    ∫⁻ ϖ, F (fun i => ϖ (σ i)) ∂(paramLaw L cη pη B C₀ R₀) =
      ∫⁻ ϖ, F (fun i => ϖ (Fin.castLE hk i)) ∂(paramLaw L cη pη B C₀ R₀) := by
  obtain ⟨τ, hτ⟩ := exists_perm_castLE hk hσ
  have := lintegral_paramLaw_perm cη pη B C₀ R₀ τ (fun ϖ => F (fun i => ϖ (Fin.castLE hk i)))
  simp only [hτ] at this
  exact this

/-- k-center deletion plus independence: `E_π ∏ H_i(ϖ_{σ i}) ≤ (1+δ) ∏ E_{ν₀} H_i` for distinct indices. -/
theorem lintegral_paramLaw_prod_le {k L : ℕ} (hk : k ≤ L) {cη pη : Pos d → ℝ} {B C₀ R₀ δ : ℝ}
    (hdel : (paramLaw L cη pη B C₀ R₀).map (fun ϖ (i : Fin k) => ϖ (Fin.castLE hk i)) ≤
      ENNReal.ofReal (1 + δ) • Measure.pi (fun _ : Fin k =>
        (KineticRiesz.LaneG.densLaw cη).prod (KineticRiesz.LaneG.densLaw pη)))
    {σ : Fin k → Fin L} (hσ : Function.Injective σ) {H : Fin k → Pos d × Pos d → ℝ≥0∞}
    (hH : ∀ i, Measurable (H i)) :
    ∫⁻ ϖ, ∏ i, H i (ϖ (σ i)) ∂(paramLaw L cη pη B C₀ R₀) ≤
      ENNReal.ofReal (1 + δ) * ∏ i, ∫⁻ q, H i q
        ∂((KineticRiesz.LaneG.densLaw cη).prod (KineticRiesz.LaneG.densLaw pη)) := by
  have := sigmaFinite_densLaw cη
  have := sigmaFinite_densLaw pη
  rw [lintegral_paramLaw_inj hk cη pη B C₀ R₀ hσ (fun x => ∏ i, H i (x i))]
  have hm : Measurable fun ϖ : Fin L → Pos d × Pos d => fun i : Fin k => ϖ (Fin.castLE hk i) := by
    fun_prop
  have hP : Measurable fun x : Fin k → Pos d × Pos d => ∏ i, H i (x i) :=
    Finset.measurable_prod _ fun i _ => (hH i).comp (measurable_pi_apply i)
  calc ∫⁻ ϖ, ∏ i, H i (ϖ (Fin.castLE hk i)) ∂(paramLaw L cη pη B C₀ R₀)
      = ∫⁻ x, ∏ i, H i (x i) ∂((paramLaw L cη pη B C₀ R₀).map
          (fun ϖ (i : Fin k) => ϖ (Fin.castLE hk i))) := by rw [lintegral_map hP hm]
    _ ≤ ∫⁻ x, ∏ i, H i (x i) ∂(ENNReal.ofReal (1 + δ) • Measure.pi (fun _ : Fin k =>
          (KineticRiesz.LaneG.densLaw cη).prod (KineticRiesz.LaneG.densLaw pη))) :=
        lintegral_mono' hdel le_rfl
    _ = _ := by
        rw [lintegral_smul_measure, smul_eq_mul,
          KineticRiesz.Impl.LaneG.Failure.lintegral_pi_prod k _ H hH]

/-- Disjoint spatial supports on the separation event: `g_j = L g 1{|x - c_j| ≤ ρ}`. -/
theorem comp_eq_loc {L : ℕ} (hL : 1 ≤ L) {sol : Phase d → ℝ} {comp : Fin L → Phase d → ℝ}
    (hsum : ∀ z, sol z = (1 / (L : ℝ)) * ∑ j, comp j z) (ϖ : Fin L → Pos d × Pos d) {B ρ : ℝ}
    (hsep : ∀ i j, i ≠ j → 8 * B < ‖(ϖ i).1 - (ϖ j).1‖) (hρ : ρ < 4 * B)
    (hloc : ∀ j z, comp j z ≠ 0 → ‖z.1 - (ϖ j).1‖ ≤ ρ) (j : Fin L) (z : Phase d) :
    comp j z = if ‖z.1 - (ϖ j).1‖ ≤ ρ then (L : ℝ) * sol z else 0 := by
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hL)
  split_ifs with hz
  · have hother : ∀ i, i ≠ j → comp i z = 0 := fun i hij => by
      by_contra hne
      have h1 := hloc i z hne
      have h2 := hsep i j hij
      have : ‖(ϖ i).1 - (ϖ j).1‖ ≤ ρ + ρ := by
        calc ‖(ϖ i).1 - (ϖ j).1‖ = ‖(z.1 - (ϖ j).1) - (z.1 - (ϖ i).1)‖ := by congr 1; abel
          _ ≤ ‖z.1 - (ϖ j).1‖ + ‖z.1 - (ϖ i).1‖ := norm_sub_le _ _
          _ ≤ ρ + ρ := by linarith
      linarith
    rw [hsum z, Finset.sum_eq_single j (fun i _ hij => hother i hij) (by simp)]
    field_simp
  · by_contra hne
    exact hz (hloc j z hne)

/-- The majorant (l.7796-7800) of a component with center `q` at the phase point `z`. -/
@[expose] noncomputable def majorant (G : ℝ → Phase d → ℝ) (u ℓ e κ : ℝ) (z : Phase d)
    (q : Pos d × Pos d) : ℝ≥0∞ :=
  ENNReal.ofReal ((ℓ ^ d)⁻¹ * G u (ℓ⁻¹ • (z.1 - q.1) - u • q.2, z.2 - q.2)) +
    ENNReal.ofReal ((ℓ ^ d)⁻¹ * (e * (Metric.closedBall z.1 (κ * ℓ)).indicator 1 q.1))

theorem measurable_majorant {G : ℝ → Phase d → ℝ} {u : ℝ} (hGu : Measurable (G u)) (ℓ e κ : ℝ)
    (z : Phase d) : Measurable (majorant G u ℓ e κ z) := by
  unfold majorant
  exact ((measurable_const.mul (hGu.comp (by fun_prop))).ennreal_ofReal).add
    ((measurable_const.mul (measurable_const.mul
      ((measurable_const.indicator measurableSet_closedBall).comp measurable_fst))).ennreal_ofReal)

theorem ofReal_comp_le_majorant {ℓ e κ u : ℝ} (hℓ : 0 < ℓ) {G : ℝ → Phase d → ℝ}
    (hGnn : ∀ w, 0 ≤ G u w) (he : 0 ≤ e) {f : Phase d → ℝ} {q : Pos d × Pos d}
    (hclose : ∀ (y v : Pos d), |ℓ ^ d * f (ℓ • y, v) - G u (y - ℓ⁻¹ • q.1 - u • q.2, v - q.2)| ≤ e)
    (hloc : ∀ z, f z ≠ 0 → ‖z.1 - q.1‖ ≤ κ * ℓ) (z : Phase d) :
    ENNReal.ofReal (f z) ≤ majorant G u ℓ e κ z q :=
  (ENNReal.ofReal_le_ofReal (comp_le_majorant hℓ hGnn he hclose hloc z)).trans
    ENNReal.ofReal_add_le

/-- The integral of the majorant at a point of `K_η` (l.7817-7834, no deletion factor). -/
theorem majorant_int_le (hs : 0 < s ∧ s < d) {G : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} (hG0m : Measurable (G 0))
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ)
    {A u : ℝ} (hA : 0 < A) (hu : u ∈ Icc (-A) A)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {cη pη c p : Pos d → ℝ} (hcη : Measurable cη) (hpη : IsProbDens pη)
    (hpηm : Measurable pη) {Zc Zp : ℝ} (hZc : 0 < Zc) (hZp : 0 < Zp)
    (hcle : ∀ x, cη x ≤ c x / Zc) (hple : ∀ x, pη x ≤ p x / Zp) {Mη : ℝ} (hMη : ∀ y, cη y ≤ Mη)
    (hMη0 : 0 ≤ Mη) {e κ : ℝ} (he0 : 0 ≤ e) (hκ : 0 ≤ κ)
    {U : Phase d → Pos d} (hU : AEMeasurable U (densMeas (G 0)))
    [IsProbabilityMeasure ((densMeas (G 0)).map U)] (hpc : Continuous p) (hpnn : ∀ y, 0 ≤ p y)
    {Mp : ℝ} (hpM : ∀ y, p y ≤ Mp) (z : Phase d) {om : ℝ} (hom0 : 0 ≤ om)
    (hωc : ∀ w ∈ tsupport (G 0), c (z.1 - ℓ • (u • (z.2 - (Φ u w).2) + (Φ u w).1)) ≤ c z.1 + om)
    (hωp : ∀ w ∈ tsupport (G 0), p (z.2 - (Φ u w).2) ≤ p (z.2 - U w) + om)
    {m ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hZ : 1 / (Zc * Zp) ≤ 1 + ε / 8)
    (hcnn : 0 ≤ c z.1)
    (herr : (c z.1 + om) * ((∫ y, p (z.2 - y) ∂((densMeas (G 0)).map U)) + om) ≤
      c z.1 * (∫ y, p (z.2 - y) ∂((densMeas (G 0)).map U)) + ε * m / 8)
    (he : e * (Mη * κ ^ d * (volume (Metric.closedBall (0 : Pos d) 1)).toReal) ≤ ε * m / 8)
    (hm : m ≤ c z.1 * ∫ y, p (z.2 - y) ∂((densMeas (G 0)).map U)) :
    ∫⁻ q, majorant G u ℓ e κ z q
        ∂((KineticRiesz.LaneG.densLaw cη).prod (KineticRiesz.LaneG.densLaw pη)) ≤
      ENNReal.ofReal ((1 + ε) * (c z.1 * ∫ y, p (z.2 - y) ∂((densMeas (G 0)).map U))) := by
  set μ := (densMeas (G 0)).map U
  set P := ∫ y, p (z.2 - y) ∂μ
  have hP0 : 0 ≤ P := integral_nonneg fun y => hpnn _
  have hGu : Measurable (G u) := (packet_continuous hG u).measurable
  set F1 : Pos d × Pos d → ℝ≥0∞ := fun q =>
    ENNReal.ofReal ((ℓ ^ d)⁻¹ * G u (ℓ⁻¹ • (z.1 - q.1) - u • q.2, z.2 - q.2))
  have hF1 : Measurable F1 := (measurable_const.mul (hGu.comp (by fun_prop))).ennreal_ofReal
  have hmaj : majorant G u ℓ e κ z = fun q => F1 q +
      ENNReal.ofReal ((ℓ ^ d)⁻¹ * (e * (Metric.closedBall z.1 (κ * ℓ)).indicator 1 q.1)) := rfl
  have hstep : ∫⁻ q, majorant G u ℓ e κ z q
      ∂((KineticRiesz.LaneG.densLaw cη).prod (KineticRiesz.LaneG.densLaw pη)) ≤
      (ENNReal.ofReal ((c z.1 + om) / Zc) *
          ∫⁻ w, ENNReal.ofReal (G 0 w) * ENNReal.ofReal ((p (z.2 - U w) + om) / Zp)) +
        ENNReal.ofReal e * (ENNReal.ofReal Mη * ENNReal.ofReal (κ ^ d) *
          volume (Metric.closedBall (0 : Pos d) 1)) := by
    rw [lintegral_densLaw_prod hcη hpηm (measurable_majorant hGu ℓ e κ z), hmaj]
    simp only [mul_add]
    rw [lintegral_add_left (f := fun q : Pos d × Pos d =>
      ENNReal.ofReal (cη q.1) * ENNReal.ofReal (pη q.2) * F1 q)
      (((hcη.comp measurable_fst).ennreal_ofReal.mul
      (hpηm.comp measurable_snd).ennreal_ofReal).mul hF1)]
    exact add_le_add (mean_core hs hG hA hu hGu hℓ hcη hpηm hZc hZp hcle hple hωc hωp)
      (lintegral_err_le hcη hpη hMη hℓ hκ z.1)
  refine hstep.trans ?_
  have hpint : Integrable (fun y => p (z.2 - y)) μ :=
    (integrable_const Mp).mono' (hpc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hpnn _)]; exact hpM _)
  have hmain : ∫⁻ w, ENNReal.ofReal (G 0 w) * ENNReal.ofReal ((p (z.2 - U w) + om) / Zp) =
      ENNReal.ofReal ((P + om) / Zp) := by
    rw [lintegral_G0_eq hG0m hU (F := fun y => (p (z.2 - y) + om) / Zp)
      (by fun_prop) (fun y => div_nonneg (add_nonneg (hpnn _) hom0) hZp.le) (C := (Mp + om) / Zp)
      (fun y => div_le_div_of_nonneg_right (by linarith [hpM (z.2 - y)]) hZp.le)]
    congr 1
    rw [integral_div, integral_add hpint (integrable_const om), integral_const, probReal_univ,
      one_smul]
  rw [hmain]
  set V := (volume (Metric.closedBall (0 : Pos d) 1)).toReal
  have hV : volume (Metric.closedBall (0 : Pos d) 1) = ENNReal.ofReal V :=
    (ENNReal.ofReal_toReal measure_closedBall_lt_top.ne).symm
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have ha' : 0 ≤ (c z.1 + om) / Zc := div_nonneg (by linarith) hZc.le
  have hb' : 0 ≤ (P + om) / Zp := div_nonneg (by linarith) hZp.le
  rw [hV, ← ENNReal.ofReal_mul hMη0, ← ENNReal.ofReal_mul (by positivity : 0 ≤ Mη * κ ^ d),
    ← ENNReal.ofReal_mul he0, ← ENNReal.ofReal_mul ha',
    ← ENNReal.ofReal_add (mul_nonneg ha' hb') (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := branch_real (δ := 0) hε hε1 hZc hZp hZ (by linarith) (by linarith) (by linarith) herr
    (by positivity) he hm
  linarith

end KineticRiesz.Impl.LaneH
