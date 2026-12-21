module

public import KineticRiesz.Impl.LaneH.GavgMeanCore
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Lane H checked helpers: lem:gavg chain, node G7 (the mean), part 3: averaging and error terms
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidates, not anchors.
* `RadialKind.uniformContinuous`: `c, p` are uniformly continuous (both kinds);
* `lintegral_densLaw_prod`: integrals against `c_η ⊗ p_η` as Lebesgue integrals with the density product;
* `lintegral_paramLaw_avg_le`: `E_π (1/L) Σ_j F(c_j, p_j) ≤ (1+δ) E_{c_η ⊗ p_η} F` from the single-center
  deletion bound and exchangeability ("The deletion estimate for a single center costs a further factor
  `1+o_L(1)`. Averaging over `j`", l.7832-7834);
* `lintegral_err_le`: the averaged error term `≤ ε M κ^d |B_1|` (l.7812-7816);
* `comp_le_majorant`: the majorant of l.7796-7800, `g_j ≤ ℓ^{-d}(G_u(·) + ε 1_{|x - c_j| ≤ κℓ})`;
* `mean_branch_le`: one branch of the mean, `E_π sol(uℓ)(z) ≤ (1+δ)(main + ε C)`. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff
open KineticRiesz KineticRiesz.LaneH

variable {d : ℕ}

theorem RadialKind.uniformContinuous {positiveKind : Bool} {q : Pos d → ℝ}
    (hq : RadialKind positiveKind q) : UniformContinuous q := by
  cases positiveKind with
  | false =>
    have hcs : HasCompactSupport q := HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) 1)
      fun x hx => hq.supp rfl x (by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx.le)
    exact hcs.uniformContinuous_of_continuous hq.continuous
  | true =>
    obtain ⟨κ, hκ⟩ := hq.2.2.2 rfl
    refine hq.continuous.uniformContinuous_of_tendsto_cocompact (x := 0) ?_
    have e : q = fun x => κ * Real.exp (-Real.sqrt (1 + ‖x‖ ^ 2)) := funext hκ
    rw [e]
    have h1 : Tendsto (fun x : Pos d => Real.sqrt (1 + ‖x‖ ^ 2)) (cocompact (Pos d)) atTop :=
      tendsto_atTop_mono (f := fun x : Pos d => ‖x‖)
        (fun x => (le_abs_self _).trans (Real.abs_le_sqrt (by linarith)))
        tendsto_norm_cocompact_atTop
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul κ
    simpa using h2

theorem sigmaFinite_densLaw (q : Pos d → ℝ) : SigmaFinite (KineticRiesz.LaneG.densLaw q) := by
  unfold KineticRiesz.LaneG.densLaw; infer_instance

/-- Integrals against `c_η ⊗ p_η`. -/
theorem lintegral_densLaw_prod {cf pf : Pos d → ℝ} (hcf : Measurable cf) (hpf : Measurable pf)
    {F : Pos d × Pos d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂((KineticRiesz.LaneG.densLaw cf).prod (KineticRiesz.LaneG.densLaw pf)) =
      ∫⁻ q, ENNReal.ofReal (cf q.1) * ENNReal.ofReal (pf q.2) * F q
        ∂((volume : Measure (Pos d)).prod volume) := by
  unfold KineticRiesz.LaneG.densLaw
  rw [prod_withDensity hcf.ennreal_ofReal hpf.ennreal_ofReal,
    lintegral_withDensity_eq_lintegral_mul₀ (f := fun z : Pos d × Pos d =>
      ENNReal.ofReal (cf z.1) * ENNReal.ofReal (pf z.2))
      ((hcf.comp measurable_fst).ennreal_ofReal.mul (hpf.comp measurable_snd).ennreal_ofReal).aemeasurable
      hF.aemeasurable]
  rfl

/-- `E_π (1/L) Σ_j F(ϖ_j) ≤ (1+δ) E_{c_η⊗p_η} F`. -/
theorem lintegral_paramLaw_avg_le {L : ℕ} (hL : 1 ≤ L) {cη pη : Pos d → ℝ} {B C₀ R₀ δ : ℝ}
    (hdel : (paramLaw L cη pη B C₀ R₀).map (fun ϖ (i : Fin 1) => ϖ (Fin.castLE hL i)) ≤
      ENNReal.ofReal (1 + δ) • Measure.pi (fun _ : Fin 1 =>
        (KineticRiesz.LaneG.densLaw cη).prod (KineticRiesz.LaneG.densLaw pη)))
    {F : Pos d × Pos d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ϖ, (L : ℝ≥0∞)⁻¹ * ∑ j, F (ϖ j) ∂(paramLaw L cη pη B C₀ R₀) ≤
      ENNReal.ofReal (1 + δ) *
        ∫⁻ q, F q ∂((KineticRiesz.LaneG.densLaw cη).prod (KineticRiesz.LaneG.densLaw pη)) := by
  have := sigmaFinite_densLaw cη
  have := sigmaFinite_densLaw pη
  set ν := (KineticRiesz.LaneG.densLaw cη).prod (KineticRiesz.LaneG.densLaw pη)
  set π := paramLaw L cη pη B C₀ R₀
  set j₀ : Fin L := Fin.castLE hL 0
  have hFj : ∀ j : Fin L, Measurable fun ϖ : Fin L → Pos d × Pos d => F (ϖ j) := fun j =>
    hF.comp (measurable_pi_apply j)
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => hFj j),
    lintegral_finsetSum _ fun j _ => hFj j]
  have hc : ∀ j : Fin L, ∫⁻ ϖ, F (ϖ j) ∂π = ∫⁻ ϖ, F (ϖ j₀) ∂π := fun j =>
    lintegral_paramLaw_coord cη pη B C₀ R₀ F j₀ j
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hL0 : (L : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hL)
  rw [← mul_assoc, ENNReal.inv_mul_cancel hL0 (ENNReal.natCast_ne_top L), one_mul]
  have hm : Measurable fun ϖ : Fin L → Pos d × Pos d => fun i : Fin 1 => ϖ (Fin.castLE hL i) :=
    by fun_prop
  have hG : Measurable fun q : Fin 1 → Pos d × Pos d => F (q 0) := hF.comp (measurable_pi_apply 0)
  calc ∫⁻ ϖ, F (ϖ j₀) ∂π = ∫⁻ q, F (q 0) ∂(π.map fun ϖ (i : Fin 1) => ϖ (Fin.castLE hL i)) := by
        rw [lintegral_map hG hm]
    _ ≤ ∫⁻ q, F (q 0) ∂(ENNReal.ofReal (1 + δ) • Measure.pi fun _ : Fin 1 => ν) :=
        lintegral_mono' hdel le_rfl
    _ = ENNReal.ofReal (1 + δ) * ∫⁻ q, F q ∂ν := by
        rw [lintegral_smul_measure, smul_eq_mul]
        congr 1
        exact (measurePreserving_piUnique (fun _ : Fin 1 => ν)).lintegral_comp_emb
          (MeasurableEquiv.piUnique _).measurableEmbedding F

/-- The averaged error term (l.7812-7816): `ℓ^{-d} ε ∫_{|x - c| ≤ κℓ} c_η ≤ ε M κ^d |B_1|`. -/
theorem lintegral_err_le {cf pf : Pos d → ℝ} (hcf : Measurable cf) (hpf : IsProbDens pf)
    {M : ℝ} (hM : ∀ y, cf y ≤ M) {ℓ κ ε : ℝ} (hℓ : 0 < ℓ) (hκ : 0 ≤ κ) (x : Pos d) :
    ∫⁻ q : Pos d × Pos d, ENNReal.ofReal (cf q.1) * ENNReal.ofReal (pf q.2) *
        ENNReal.ofReal ((ℓ ^ d)⁻¹ * (ε * (Metric.closedBall x (κ * ℓ)).indicator 1 q.1))
          ∂((volume : Measure (Pos d)).prod volume) ≤
      ENNReal.ofReal ε * (ENNReal.ofReal M * ENNReal.ofReal (κ ^ d) *
        volume (Metric.closedBall (0 : Pos d) 1)) := by
  have hpow : 0 < ℓ ^ d := pow_pos hℓ d
  set S := Metric.closedBall x (κ * ℓ)
  have hS : MeasurableSet S := measurableSet_closedBall
  have hpt : ∀ q : Pos d × Pos d, ENNReal.ofReal (cf q.1) * ENNReal.ofReal (pf q.2) *
      ENNReal.ofReal ((ℓ ^ d)⁻¹ * (ε * S.indicator 1 q.1)) =
      ENNReal.ofReal ε * (ENNReal.ofReal ((ℓ ^ d)⁻¹) *
        (S.indicator (fun y => ENNReal.ofReal (cf y)) q.1 * ENNReal.ofReal (pf q.2))) := fun q => by
    by_cases hq : q.1 ∈ S
    · simp only [indicator_of_mem hq, Pi.one_apply, mul_one]
      rw [ENNReal.ofReal_mul (inv_nonneg.2 hpow.le)]
      ring
    · simp [indicator_of_notMem hq]
  simp only [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul' le_rfl ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hpi : ∫⁻ v, ENNReal.ofReal (pf v) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hpf.2.1 (ae_of_all _ hpf.1), hpf.2.2,
      ENNReal.ofReal_one]
  have hprod : ∫⁻ q : Pos d × Pos d, S.indicator (fun y => ENNReal.ofReal (cf y)) q.1 *
      ENNReal.ofReal (pf q.2) ∂((volume : Measure (Pos d)).prod volume) =
      ∫⁻ y in S, ENNReal.ofReal (cf y) := by
    rw [lintegral_prod_mul ((hcf.ennreal_ofReal.indicator hS).aemeasurable)
      (hpf.2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal), hpi, mul_one,
      lintegral_indicator hS]
  rw [hprod]
  have h := lintegral_closedBall_scaled_le hM hℓ hκ x
  rwa [Real.rpow_neg hℓ.le, Real.rpow_natCast] at h

/-- The majorant (l.7796-7800) of a component at a phase point. -/
theorem comp_le_majorant {ℓ ε κ u : ℝ} (hℓ : 0 < ℓ) {Gu : Phase d → ℝ} (hGnn : ∀ w, 0 ≤ Gu w)
    (hε : 0 ≤ ε) {f : Phase d → ℝ} {cj pj : Pos d}
    (hclose : ∀ (y v : Pos d), |ℓ ^ d * f (ℓ • y, v) - Gu (y - ℓ⁻¹ • cj - u • pj, v - pj)| ≤ ε)
    (hloc : ∀ z, f z ≠ 0 → ‖z.1 - cj‖ ≤ κ * ℓ) (z : Phase d) :
    f z ≤ (ℓ ^ d)⁻¹ * Gu (ℓ⁻¹ • (z.1 - cj) - u • pj, z.2 - pj) +
      (ℓ ^ d)⁻¹ * (ε * (Metric.closedBall z.1 (κ * ℓ)).indicator 1 cj) := by
  have hpow : 0 < ℓ ^ d := pow_pos hℓ d
  have hR0 : 0 ≤ (ℓ ^ d)⁻¹ * Gu (ℓ⁻¹ • (z.1 - cj) - u • pj, z.2 - pj) +
      (ℓ ^ d)⁻¹ * (ε * (Metric.closedBall z.1 (κ * ℓ)).indicator 1 cj) :=
    add_nonneg (mul_nonneg (inv_nonneg.2 hpow.le) (hGnn _)) (mul_nonneg (inv_nonneg.2 hpow.le)
      (mul_nonneg hε (indicator_nonneg (fun _ _ => zero_le_one) _)))
  by_cases hz : f z = 0
  · rw [hz]; exact hR0
  have hcj : cj ∈ Metric.closedBall z.1 (κ * ℓ) := by
    rw [Metric.mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub]; exact hloc z hz
  rw [indicator_of_mem hcj, Pi.one_apply, mul_one, ← mul_add]
  have hzy : z = (ℓ • (ℓ⁻¹ • z.1), z.2) := by
    rw [smul_smul, mul_inv_cancel₀ hℓ.ne', one_smul]
  have h := hclose (ℓ⁻¹ • z.1) z.2
  rw [← hzy, ← smul_sub] at h
  rw [le_inv_mul_iff₀ hpow]
  linarith [(abs_le.1 h).2]

/-- One branch of the mean (l.7794-7834) at a phase point `z`. -/
theorem mean_branch_le {s : ℝ} (hs : 0 < s ∧ s < d) {G : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} (hG0nn : ∀ z, 0 ≤ G 0 z)
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ)
    {A u : ℝ} (hA : 0 < A) (hu : u ∈ Icc (-A) A) (hGu : Measurable (G u)) {L : ℕ} (hL : 1 ≤ L)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {cη pη c p : Pos d → ℝ} (hcη : Measurable cη) (hpη : IsProbDens pη)
    (hpηm : Measurable pη) {Zc Zp : ℝ} (hZc : 0 < Zc) (hZp : 0 < Zp)
    (hcle : ∀ x, cη x ≤ c x / Zc) (hple : ∀ x, pη x ≤ p x / Zp) {Mη : ℝ} (hMη : ∀ y, cη y ≤ Mη)
    {B C₀ R₀ δ : ℝ}
    (hdel : (paramLaw L cη pη B C₀ R₀).map (fun ϖ (i : Fin 1) => ϖ (Fin.castLE hL i)) ≤
      ENNReal.ofReal (1 + δ) • Measure.pi (fun _ : Fin 1 =>
        (KineticRiesz.LaneG.densLaw cη).prod (KineticRiesz.LaneG.densLaw pη)))
    {sol : (Fin L → Pos d × Pos d) → Phase d → ℝ}
    {comp : (Fin L → Pos d × Pos d) → Fin L → Phase d → ℝ} {ε κ : ℝ} (hε : 0 ≤ ε) (hκ : 0 ≤ κ)
    (hsum : ∀ᵐ ϖ ∂(paramLaw L cη pη B C₀ R₀), ∀ z, sol ϖ z = (1 / (L : ℝ)) * ∑ j, comp ϖ j z)
    (hclose : ∀ᵐ ϖ ∂(paramLaw L cη pη B C₀ R₀), ∀ j, ∀ (y v : Pos d),
      |ℓ ^ d * comp ϖ j (ℓ • y, v) - G u (y - ℓ⁻¹ • (ϖ j).1 - u • (ϖ j).2, v - (ϖ j).2)| ≤ ε)
    (hloc : ∀ᵐ ϖ ∂(paramLaw L cη pη B C₀ R₀), ∀ j z, comp ϖ j z ≠ 0 → ‖z.1 - (ϖ j).1‖ ≤ κ * ℓ)
    {Uinf : Phase d → Pos d} (z : Phase d) {ωc ωp : ℝ}
    (hωc : ∀ w ∈ tsupport (G 0), c (z.1 - ℓ • (u • (z.2 - (Φ u w).2) + (Φ u w).1)) ≤ c z.1 + ωc)
    (hωp : ∀ w ∈ tsupport (G 0), p (z.2 - (Φ u w).2) ≤ p (z.2 - Uinf w) + ωp) :
    ∫⁻ ϖ, ENNReal.ofReal (sol ϖ z) ∂(paramLaw L cη pη B C₀ R₀) ≤
      ENNReal.ofReal (1 + δ) * ((ENNReal.ofReal ((c z.1 + ωc) / Zc) *
          ∫⁻ w, ENNReal.ofReal (G 0 w) * ENNReal.ofReal ((p (z.2 - Uinf w) + ωp) / Zp)) +
        ENNReal.ofReal ε * (ENNReal.ofReal Mη * ENNReal.ofReal (κ ^ d) *
          volume (Metric.closedBall (0 : Pos d) 1))) := by
  have hpow : 0 < ℓ ^ d := pow_pos hℓ d
  have hGnn : ∀ w, 0 ≤ G u w := packet_nonneg hs hG0nn hG u
  set S := Metric.closedBall z.1 (κ * ℓ)
  set F1 : Pos d × Pos d → ℝ≥0∞ := fun q =>
    ENNReal.ofReal ((ℓ ^ d)⁻¹ * G u (ℓ⁻¹ • (z.1 - q.1) - u • q.2, z.2 - q.2))
  set F2 : Pos d × Pos d → ℝ≥0∞ := fun q => ENNReal.ofReal ((ℓ ^ d)⁻¹ * (ε * S.indicator 1 q.1))
  have hF1 : Measurable F1 := (measurable_const.mul (hGu.comp (by fun_prop))).ennreal_ofReal
  have hF2 : Measurable F2 := (measurable_const.mul (measurable_const.mul
    ((measurable_const.indicator measurableSet_closedBall).comp measurable_fst))).ennreal_ofReal
  -- pointwise a.e. bound
  have hpt : ∀ᵐ ϖ ∂(paramLaw L cη pη B C₀ R₀), ENNReal.ofReal (sol ϖ z) ≤
      (L : ℝ≥0∞)⁻¹ * ∑ j, (F1 + F2) (ϖ j) := by
    filter_upwards [hsum, hclose, hloc] with ϖ h1 h2 h3
    have hb : ∀ j, comp ϖ j z ≤ (ℓ ^ d)⁻¹ * G u (ℓ⁻¹ • (z.1 - (ϖ j).1) - u • (ϖ j).2, z.2 - (ϖ j).2) +
        (ℓ ^ d)⁻¹ * (ε * S.indicator 1 (ϖ j).1) := fun j =>
      comp_le_majorant hℓ hGnn hε (h2 j) (h3 j) z
    have hR0 : ∀ j, 0 ≤ (ℓ ^ d)⁻¹ * G u (ℓ⁻¹ • (z.1 - (ϖ j).1) - u • (ϖ j).2, z.2 - (ϖ j).2) +
        (ℓ ^ d)⁻¹ * (ε * S.indicator 1 (ϖ j).1) := fun j =>
      add_nonneg (mul_nonneg (inv_nonneg.2 hpow.le) (hGnn _)) (mul_nonneg (inv_nonneg.2 hpow.le)
        (mul_nonneg hε (indicator_nonneg (fun _ _ => zero_le_one) _)))
    rw [h1 z]
    calc ENNReal.ofReal (1 / (L : ℝ) * ∑ j, comp ϖ j z)
        ≤ ENNReal.ofReal (1 / (L : ℝ) * ∑ j, ((ℓ ^ d)⁻¹ * G u (ℓ⁻¹ • (z.1 - (ϖ j).1) - u • (ϖ j).2,
            z.2 - (ϖ j).2) + (ℓ ^ d)⁻¹ * (ε * S.indicator 1 (ϖ j).1))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hb j)
            (by positivity))
      _ = (L : ℝ≥0∞)⁻¹ * ∑ j, ENNReal.ofReal ((ℓ ^ d)⁻¹ * G u (ℓ⁻¹ • (z.1 - (ϖ j).1) - u • (ϖ j).2,
            z.2 - (ϖ j).2) + (ℓ ^ d)⁻¹ * (ε * S.indicator 1 (ϖ j).1)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun j _ => hR0 j,
            one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hL), ENNReal.ofReal_natCast]
      _ ≤ (L : ℝ≥0∞)⁻¹ * ∑ j, (F1 + F2) (ϖ j) := by
          gcongr with j
          exact ENNReal.ofReal_add_le
  calc ∫⁻ ϖ, ENNReal.ofReal (sol ϖ z) ∂(paramLaw L cη pη B C₀ R₀)
      ≤ ∫⁻ ϖ, (L : ℝ≥0∞)⁻¹ * ∑ j, (F1 + F2) (ϖ j) ∂(paramLaw L cη pη B C₀ R₀) :=
        lintegral_mono_ae hpt
    _ ≤ ENNReal.ofReal (1 + δ) * ∫⁻ q, (F1 + F2) q
          ∂((KineticRiesz.LaneG.densLaw cη).prod (KineticRiesz.LaneG.densLaw pη)) :=
        lintegral_paramLaw_avg_le hL hdel (hF1.add hF2)
    _ ≤ _ := by
        refine mul_le_mul' le_rfl ?_
        rw [lintegral_densLaw_prod hcη hpηm (hF1.add hF2)]
        simp only [Pi.add_apply, mul_add]
        rw [lintegral_add_left (f := fun q : Pos d × Pos d =>
          ENNReal.ofReal (cη q.1) * ENNReal.ofReal (pη q.2) * F1 q)
          (((hcη.comp measurable_fst).ennreal_ofReal.mul
          (hpηm.comp measurable_snd).ennreal_ofReal).mul hF1)]
        exact add_le_add (mean_core hs hG hA hu hGu hℓ hcη hpηm hZc hZp hcle hple hωc hωp)
          (lintegral_err_le hcη hpη hMη hℓ hκ z.1)

end KineticRiesz.Impl.LaneH
