module

public import KineticRiesz.Impl.LaneH.GavgMeanFin

/-! # Lane H checked helper: lem:gavg chain, node G7 (the mean), part 6: one branch at a point of `K_η`
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidate, not an anchor.
`branch_bound`: `E_π sol(uℓ)(z) ≤ (1+ε) c(x) E p(v - U)` once the moduli and small parameters are
below their thresholds (l.7817-7834). Used twice: for `u = -A`, `U = U₋` at `z`, and for `u = A`,
`U = U₊` at `Sz` (then `fCirc_swap`). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff
open KineticRiesz KineticRiesz.LaneH

variable {d : ℕ} {s : ℝ}

theorem herr_of {a P om Mc Mp e : ℝ} (ha : a ≤ Mc) (hP : P ≤ Mp)
    (hom0 : 0 ≤ om) (hom1 : om ≤ 1) (hom : om * (Mc + Mp + 1) ≤ e) :
    (a + om) * (P + om) ≤ a * P + e := by
  nlinarith [mul_le_mul_of_nonneg_left hP hom0, mul_le_mul_of_nonneg_left ha hom0,
    mul_le_mul_of_nonneg_left hom1 hom0]

theorem branch_bound (hs : 0 < s ∧ s < d) {G : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} (hG0m : Measurable (G 0)) (hG0nn : ∀ z, 0 ≤ G 0 z)
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ)
    {A u : ℝ} (hA : 0 < A) (hu : u ∈ Icc (-A) A) {L : ℕ} (hL : 1 ≤ L)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {cη pη c p : Pos d → ℝ} (hcη : Measurable cη) (hpη : IsProbDens pη)
    (hpηm : Measurable pη) {Zc Zp : ℝ} (hZc : 0 < Zc) (hZp : 0 < Zp)
    (hcle : ∀ x, cη x ≤ c x / Zc) (hple : ∀ x, pη x ≤ p x / Zp) {Mη : ℝ} (hMη : ∀ y, cη y ≤ Mη)
    (hMη0 : 0 ≤ Mη) {B C₀ R₀ δ : ℝ} (hδ0 : 0 ≤ δ)
    (hdel : (paramLaw L cη pη B C₀ R₀).map (fun ϖ (i : Fin 1) => ϖ (Fin.castLE hL i)) ≤
      ENNReal.ofReal (1 + δ) • Measure.pi (fun _ : Fin 1 =>
        (KineticRiesz.LaneG.densLaw cη).prod (KineticRiesz.LaneG.densLaw pη)))
    {sol : (Fin L → Pos d × Pos d) → Phase d → ℝ}
    {comp : (Fin L → Pos d × Pos d) → Fin L → Phase d → ℝ} {εL κ : ℝ} (hεL : 0 ≤ εL) (hκ : 0 ≤ κ)
    (hsum : ∀ᵐ ϖ ∂(paramLaw L cη pη B C₀ R₀), ∀ z, sol ϖ z = (1 / (L : ℝ)) * ∑ j, comp ϖ j z)
    (hclose : ∀ᵐ ϖ ∂(paramLaw L cη pη B C₀ R₀), ∀ j, ∀ (y v : Pos d),
      |ℓ ^ d * comp ϖ j (ℓ • y, v) - G u (y - ℓ⁻¹ • (ϖ j).1 - u • (ϖ j).2, v - (ϖ j).2)| ≤ εL)
    (hloc : ∀ᵐ ϖ ∂(paramLaw L cη pη B C₀ R₀), ∀ j z, comp ϖ j z ≠ 0 → ‖z.1 - (ϖ j).1‖ ≤ κ * ℓ)
    {U : Phase d → Pos d} (hU : AEMeasurable U (densMeas (G 0)))
    [IsProbabilityMeasure ((densMeas (G 0)).map U)] (hpc : Continuous p) (hpnn : ∀ y, 0 ≤ p y)
    {Mp : ℝ} (hpM : ∀ y, p y ≤ Mp) (z : Phase d) {om : ℝ} (hom0 : 0 ≤ om)
    (hωc : ∀ w ∈ tsupport (G 0), c (z.1 - ℓ • (u • (z.2 - (Φ u w).2) + (Φ u w).1)) ≤ c z.1 + om)
    (hωp : ∀ w ∈ tsupport (G 0), p (z.2 - (Φ u w).2) ≤ p (z.2 - U w) + om)
    {m ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hZ : 1 / (Zc * Zp) ≤ 1 + ε / 8) (hδ : δ ≤ ε / 8)
    (hcnn : 0 ≤ c z.1)
    (herr : (c z.1 + om) * ((∫ y, p (z.2 - y) ∂((densMeas (G 0)).map U)) + om) ≤
      c z.1 * (∫ y, p (z.2 - y) ∂((densMeas (G 0)).map U)) + ε * m / 8)
    (he : εL * (Mη * κ ^ d * (volume (Metric.closedBall (0 : Pos d) 1)).toReal) ≤ ε * m / 8)
    (hm : m ≤ c z.1 * ∫ y, p (z.2 - y) ∂((densMeas (G 0)).map U)) :
    ∫⁻ ϖ, ENNReal.ofReal (sol ϖ z) ∂(paramLaw L cη pη B C₀ R₀) ≤
      ENNReal.ofReal ((1 + ε) * (c z.1 * ∫ y, p (z.2 - y) ∂((densMeas (G 0)).map U))) := by
  set μ := (densMeas (G 0)).map U
  set P := ∫ y, p (z.2 - y) ∂μ
  have hP0 : 0 ≤ P := integral_nonneg fun y => hpnn _
  have hGu : Measurable (G u) := (packet_continuous hG u).measurable
  have hb := mean_branch_le hs hG0nn hG hA hu hGu hL hℓ hcη hpη hpηm hZc hZp hcle hple hMη hdel
    hεL hκ hsum hclose hloc z hωc hωp
  refine hb.trans ?_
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
    ← ENNReal.ofReal_mul hεL, ← ENNReal.ofReal_mul ha',
    ← ENNReal.ofReal_add (mul_nonneg ha' hb') (by positivity),
    ← ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ 1 + δ)]
  refine ENNReal.ofReal_le_ofReal ?_
  exact branch_real hε hε1 hZc hZp hZ hδ (by linarith) (by linarith) herr (by positivity) he hm

end KineticRiesz.Impl.LaneH
