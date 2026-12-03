import Mathlib
import TerminalFieldCoulomb.Banuelos.EuclideanStrong
import TerminalFieldCoulomb.Banuelos.KernelRegularity
import TerminalFieldCoulomb.Banuelos.Duality

open MeasureTheory Set Metric Convolution ContinuousLinearMap
open scoped ENNReal

namespace TerminalFieldCoulomb.Banuelos
variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The convolution `K ⋆ f` only depends on the a.e. class of `f` (everywhere equality). -/
theorem conv_congr_ae {K f f' : 𝔼 → ℝ} (h : f =ᵐ[volume] f') :
    K ⋆[mul ℝ ℝ] f = K ⋆[mul ℝ ℝ] f' := by
  funext x
  rw [conv_eq_integral_euclid, conv_eq_integral_euclid]
  exact integral_congr_ae (h.mono fun y hy => by simp [hy])

/-- The integrand of the Fubini duality is integrable on the product. -/
theorem integrable_duality_integrand {K f g : 𝔼 → ℝ} (hK : AEStronglyMeasurable K volume)
    (hK2 : ∫⁻ t, ‖K t‖ₑ ^ 2 ≠ ∞) (hf : AEStronglyMeasurable f volume) (hf1 : ∫⁻ t, ‖f t‖ₑ ≠ ∞)
    (hg : AEStronglyMeasurable g volume) (hg2 : ∫⁻ t, ‖g t‖ₑ ^ 2 ≠ ∞) :
    Integrable (fun z : 𝔼 × 𝔼 => K (z.1 - z.2) * f z.2 * g z.1) (volume.prod volume) := by
  have hK' : AEStronglyMeasurable (fun z : 𝔼 × 𝔼 => K (z.1 - z.2)) (volume.prod volume) :=
    hK.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant volume volume)
  have hf' : AEStronglyMeasurable (fun z : 𝔼 × 𝔼 => f z.2) (volume.prod volume) :=
    hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hg' : AEStronglyMeasurable (fun z : 𝔼 × 𝔼 => g z.1) (volume.prod volume) :=
    hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hF : AEStronglyMeasurable (fun z : 𝔼 × 𝔼 => K (z.1 - z.2) * f z.2 * g z.1) (volume.prod volume) :=
    (hK'.mul hf').mul hg'
  refine ⟨hF, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hF.enorm]
  set Φ : 𝔼 → ℝ≥0∞ := fun x => ∫⁻ t, ‖K t‖ₑ * ‖f (x - t)‖ₑ with hΦ
  have hKe : AEMeasurable (fun t => ‖K t‖ₑ) volume := hK.enorm
  have hfe : AEMeasurable (fun t => ‖f t‖ₑ) volume := hf.enorm
  have hge : AEMeasurable (fun t => ‖g t‖ₑ) volume := hg.enorm
  have hinner : ∀ x : 𝔼, ∫⁻ y, ‖K (x - y) * f y * g x‖ₑ = Φ x * ‖g x‖ₑ := by
    intro x
    have h1 : AEMeasurable (fun y => ‖K (x - y)‖ₑ * ‖f y‖ₑ) volume :=
      (hKe.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_left_of_right_invariant volume x)).mul hfe
    simp only [enorm_mul]
    rw [lintegral_mul_const'' _ h1, hΦ]
    congr 1
    rw [← lintegral_sub_left_eq_self (fun y => ‖K (x - y)‖ₑ * ‖f y‖ₑ) x]
    simp
  simp only [hinner]
  have hΦm : AEMeasurable Φ volume := by
    have : AEMeasurable (fun p : 𝔼 × 𝔼 => ‖K p.2‖ₑ * ‖f (p.1 - p.2)‖ₑ) (volume.prod volume) :=
      (hKe.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
        (hfe.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant volume volume))
    exact this.lintegral_prod_right'
  have hΦ2 : ∫⁻ x, Φ x ^ 2 ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hK2 (ENNReal.pow_ne_top hf1))
      (lintegral_conv_enorm_sq_le_euclid hK hf)
  have hCS := lintegral_mul_sq_le volume hΦm hge
  have hlt : (∫⁻ x, Φ x * ‖g x‖ₑ) ^ 2 < ∞ :=
    lt_of_le_of_lt hCS (ENNReal.mul_lt_top hΦ2.lt_top hg2.lt_top)
  by_contra hcon
  rw [not_lt, top_le_iff] at hcon
  rw [hcon] at hlt
  simp at hlt

/-- **Fubini duality** `∫ (K ⋆ f) g = ∫ f (K̃ ⋆ g)` for `K, g ∈ L²`, `f ∈ L¹`, `K̃(x) = K(-x)`. -/
theorem integral_conv_mul_eq {K f g : 𝔼 → ℝ} (hK : AEStronglyMeasurable K volume)
    (hK2 : ∫⁻ t, ‖K t‖ₑ ^ 2 ≠ ∞) (hf : AEStronglyMeasurable f volume) (hf1 : ∫⁻ t, ‖f t‖ₑ ≠ ∞)
    (hg : AEStronglyMeasurable g volume) (hg2 : ∫⁻ t, ‖g t‖ₑ ^ 2 ≠ ∞) :
    ∫ x, (K ⋆[mul ℝ ℝ] f) x * g x = ∫ y, f y * (reflect K ⋆[mul ℝ ℝ] g) y := by
  have hI := integrable_duality_integrand hK hK2 hf hf1 hg hg2
  have e1 : ∀ x, (K ⋆[mul ℝ ℝ] f) x * g x = ∫ y, K (x - y) * f y * g x := fun x => by
    rw [conv_eq_integral_euclid, integral_mul_const]
  have e2 : ∀ y, f y * (reflect K ⋆[mul ℝ ℝ] g) y = ∫ x, K (x - y) * f y * g x := fun y => by
    rw [conv_eq_integral_euclid, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [reflect, neg_sub]; ring
  simp only [e1, e2]
  exact integral_integral_swap (f := fun x y => K (x - y) * f y * g x) hI


/-- Bounded measurable functions supported in a ball belong to every `L^r`. -/
theorem memLp_of_test {g : 𝔼 → ℝ} (hg : Measurable g) {N : ℝ}
    (h : ∀ x, |g x| ≤ N ∧ (N < ‖x‖ → g x = 0)) (r : ℝ≥0∞) : MemLp g r volume := by
  have hN : 0 ≤ N := (abs_nonneg _).trans (h 0).1
  have hs : MeasurableSet (closedBall (0 : 𝔼) N) := measurableSet_closedBall
  refine (memLp_indicator_const (μ := volume) r hs N (Or.inr measure_closedBall_lt_top.ne)).mono
    hg.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ closedBall (0 : 𝔼) N
  · rw [indicator_of_mem hx]
    simpa [Real.norm_eq_abs, abs_of_nonneg hN] using (h x).1
  · have : N < ‖x‖ := by simpa [mem_closedBall, dist_zero_right] using hx
    simp [(h x).2 this]

/-- Fatou step: if truncations `w N` stabilise pointwise to `u` and have `L^p` integrals `≤ M`, so does `u`. -/
theorem lintegral_le_of_eventually_eq {u : 𝔼 → ℝ} {w : ℕ → 𝔼 → ℝ} (hw : ∀ N, Measurable (w N))
    (hlim : ∀ x, ∀ᶠ N in Filter.atTop, w N x = u x) {p : ℝ} {M : ℝ≥0∞}
    (h : ∀ N, ∫⁻ x, ‖w N x‖ₑ ^ p ≤ M) : ∫⁻ x, ‖u x‖ₑ ^ p ≤ M := by
  calc ∫⁻ x, ‖u x‖ₑ ^ p ≤ ∫⁻ x, Filter.atTop.liminf (fun N => ‖w N x‖ₑ ^ p) := by
        refine lintegral_mono fun x => ?_
        have : Filter.atTop.liminf (fun N => ‖w N x‖ₑ ^ p) = ‖u x‖ₑ ^ p := by
          rw [Filter.liminf_congr (v := fun _ => ‖u x‖ₑ ^ p) ((hlim x).mono fun N hN => by simp only [hN])]
          exact Filter.liminf_const _
        rw [this]
    _ ≤ Filter.atTop.liminf (fun N => ∫⁻ x, ‖w N x‖ₑ ^ p) :=
        lintegral_liminf_le' fun N => ((hw N).enorm.pow_const p).aemeasurable
    _ ≤ M := (Filter.liminf_le_limsup).trans (Filter.limsup_le_of_le (by isBoundedDefault) (Filter.Eventually.of_forall h))

/-- One truncation step of the duality argument. -/
theorem dual_step {K : 𝔼 → ℝ} (hK : AEStronglyMeasurable K volume) (hK2 : ∫⁻ t, ‖K t‖ₑ ^ 2 ≠ ∞)
    {p q C : ℝ} (hpq : p.HolderConjugate q) (hC : 0 ≤ C)
    (hdual : ∀ g : 𝔼 → ℝ, Measurable g → (∃ N : ℝ, ∀ x, |g x| ≤ N ∧ (N < ‖x‖ → g x = 0)) →
      eLpNorm (reflect K ⋆[mul ℝ ℝ] g) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal q) volume)
    {f : 𝔼 → ℝ} (hfm : AEStronglyMeasurable f volume) (hf1 : MemLp f 1 volume)
    (hfp : MemLp f (ENNReal.ofReal p) volume)
    {u : 𝔼 → ℝ} (hue : (K ⋆[mul ℝ ℝ] f) =ᵐ[volume] u)
    {w : 𝔼 → ℝ} (hw : Measurable w) {N : ℝ} (hwb : ∀ x, |w x| ≤ N ∧ (N < ‖x‖ → w x = 0))
    (huw : ∀ x, u x * (w x * |w x| ^ (p - 2)) = w x * (w x * |w x| ^ (p - 2))) :
    eLpNorm w (ENNReal.ofReal p) volume ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  haveI : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := hpq.ennrealOfReal
  have hp1 : 1 < p := hpq.lt
  have hq1 : 1 < q := hpq.symm.lt
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hpq1 : p⁻¹ + q⁻¹ = 1 := hpq.inv_add_inv_eq_one
  have hqp : (p - 1) * q = p := by
    field_simp at hpq1; nlinarith
  have hf1' : ∫⁻ t, ‖f t‖ₑ ≠ ∞ := by
    exact (memLp_one_iff_integrable.1 hf1).hasFiniteIntegral.ne
  have hN : 0 ≤ N := (abs_nonneg _).trans (hwb 0).1
  set g : 𝔼 → ℝ := fun x => w x * |w x| ^ (p - 2) with hg
  have hgm : Measurable g := hw.mul (hw.abs.pow_const _)
  have hgabs : ∀ x, |g x| = |w x| ^ (p - 1) := by
    intro x
    by_cases h0 : w x = 0
    · simp [hg, h0, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
    · have hpos : 0 < |w x| := abs_pos.2 h0
      simp only [hg, abs_mul, abs_abs]
      rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add hpos, Real.rpow_one,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hwg : ∀ x, w x * g x = |w x| ^ p := by
    intro x
    by_cases h0 : w x = 0
    · simp [hg, h0, Real.zero_rpow hp0.ne']
    · have hpos : 0 < |w x| := abs_pos.2 h0
      have : |w x| ^ p = |w x| ^ (1 : ℝ) * |w x| ^ (1 : ℝ) * |w x| ^ (p - 2) := by
        rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]; congr 1; ring
      rw [this, Real.rpow_one]
      simp only [hg]
      rw [← mul_assoc, ← abs_mul_abs_self (w x)]
  have hgb : ∀ x, |g x| ≤ max N (N ^ (p - 1)) ∧ (max N (N ^ (p - 1)) < ‖x‖ → g x = 0) := by
    intro x
    refine ⟨?_, fun hx => ?_⟩
    · rw [hgabs]
      exact (Real.rpow_le_rpow (abs_nonneg _) (hwb x).1 (by linarith)).trans (le_max_right _ _)
    · have : w x = 0 := (hwb x).2 ((le_max_left _ _).trans_lt hx)
      simp [hg, this]
  have hgL : ∀ r, MemLp g r volume := fun r => memLp_of_test hgm hgb r
  have hwL : ∀ r, MemLp w r volume := fun r => memLp_of_test hw hwb r
  -- enorm identity
  have hq_eq : ∀ x, ‖g x‖ₑ ^ q = ‖w x‖ₑ ^ p := by
    intro x
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, hgabs,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, ← Real.rpow_mul (abs_nonneg _), hqp]
  set J : ℝ≥0∞ := ∫⁻ x, ‖w x‖ₑ ^ p with hJ
  have hgnorm : eLpNorm g (ENNReal.ofReal q) volume = J ^ (1 / q) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq0) (by simp) hgm.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofReal hq0.le]
    congr 1
    exact lintegral_congr hq_eq
  have hwnorm : eLpNorm w (ENNReal.ofReal p) volume = J ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) (by simp) hw.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofReal hp0.le]
    rfl
  have hJtop : J ≠ ∞ := by
    have h1 := (hgL (ENNReal.ofReal q)).eLpNorm_ne_top
    rw [hgnorm] at h1
    intro hJ'
    rw [hJ', ENNReal.top_rpow_of_pos (one_div_pos.2 hq0)] at h1
    exact h1 rfl
  set I : ℝ := J.toReal with hI
  have hI0 : 0 ≤ I := ENNReal.toReal_nonneg
  -- I = ∫ w g
  have hIint : I = ∫ x, w x * g x := by
    have hint : Integrable (fun x => ‖w x‖ ^ p) volume := by
      have := (hwL (ENNReal.ofReal p)).integrable_norm_rpow (by simpa using hp0) (by simp)
      simpa [ENNReal.toReal_ofReal hp0.le] using this
    have : ∫ x, w x * g x = ∫ x, ‖w x‖ ^ p := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hwg, Real.norm_eq_abs]
    rw [this, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => by positivity)
      hint.1]
    rw [hI, hJ]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, Real.norm_eq_abs]
  -- duality
  have hdualeq : ∫ x, (K ⋆[mul ℝ ℝ] f) x * g x = ∫ y, f y * (reflect K ⋆[mul ℝ ℝ] g) y := by
    refine integral_conv_mul_eq hK hK2 hfm hf1' hgm.aestronglyMeasurable ?_
    exact lintegral_enorm_sq_ne_top_of_memLp (hgL 2)
  have hLHS : ∫ x, (K ⋆[mul ℝ ℝ] f) x * g x = I := by
    rw [hIint]
    refine integral_congr_ae ?_
    filter_upwards [hue] with x hx
    rw [hx]; exact huw x
  have hKg : MemLp (reflect K ⋆[mul ℝ ℝ] g) (ENNReal.ofReal q) volume := by
    rw [memLp_iff]
    refine lt_of_le_of_lt (hdual g hgm ⟨_, hgb⟩) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    exact (hgL _).eLpNorm_lt_top
  have hH := abs_integral_mul_le hfp hKg
  have hchain : I ≤ (eLpNorm f (ENNReal.ofReal p) volume).toReal * (C * I ^ (1 / q)) := by
    have e : I = ∫ y, f y * (reflect K ⋆[mul ℝ ℝ] g) y := hLHS.symm.trans hdualeq
    refine (e.trans_le (le_abs_self _)).trans (hH.trans ?_)
    gcongr
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hgL _).eLpNorm_ne_top)
      (hdual g hgm ⟨_, hgb⟩)
    refine h1.trans (le_of_eq ?_)
    rw [ENNReal.toReal_mul, hgnorm, ENNReal.toReal_ofReal hC]
    have e1 : (J ^ (1 / q)).toReal = I ^ (1 / q) := (ENNReal.toReal_rpow _ _).symm
    rw [e1]
  set F : ℝ := (eLpNorm f (ENNReal.ofReal p) volume).toReal with hF
  have hF0 : 0 ≤ F := ENNReal.toReal_nonneg
  have hIp : I ^ (1 / p) ≤ F * C := by
    rcases hI0.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by positivity)]; positivity
    · have hq' : 0 < I ^ (1 / q) := Real.rpow_pos_of_pos hpos _
      have hsplit : I = I ^ (1 / p) * I ^ (1 / q) := by
        rw [← Real.rpow_add hpos, one_div, one_div, hpq1, Real.rpow_one]
      have : I ^ (1 / p) * I ^ (1 / q) ≤ (F * C) * I ^ (1 / q) := by
        calc I ^ (1 / p) * I ^ (1 / q) = I := hsplit.symm
          _ ≤ F * (C * I ^ (1 / q)) := hchain
          _ = _ := by ring
      exact le_of_mul_le_mul_right this hq'
  rw [hwnorm]
  have hfin1 : J ^ (1 / p) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hJtop
  have hfin2 : ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfp.eLpNorm_ne_top
  rw [← ENNReal.toReal_le_toReal hfin1 hfin2, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]
  have e2 : (J ^ (1 / p)).toReal = I ^ (1 / p) := (ENNReal.toReal_rpow _ _).symm
  rw [e2]
  calc I ^ (1 / p) ≤ F * C := hIp
    _ = _ := by rw [hF]; ring

/-- **Duality transfer.**  If the reflected kernel `K̃` satisfies the `L^q → L^q` bound `C` on
bounded measurable functions supported in a ball, then `K` satisfies the `L^p → L^p` bound `C`
(`p`, `q` conjugate) on `L¹ ∩ L^p`.  No a priori `K ⋆ f ∈ L^p` is needed (truncation argument). -/
theorem strong_of_dual {K : 𝔼 → ℝ} (hKm : Measurable K) (hK2 : ∫⁻ t, ‖K t‖ₑ ^ 2 ≠ ∞)
    {p q C : ℝ} (hpq : p.HolderConjugate q) (hC : 0 ≤ C)
    (hdual : ∀ g : 𝔼 → ℝ, Measurable g → (∃ N : ℝ, ∀ x, |g x| ≤ N ∧ (N < ‖x‖ → g x = 0)) →
      eLpNorm (reflect K ⋆[mul ℝ ℝ] g) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal q) volume)
    {f : 𝔼 → ℝ} (hfm : AEStronglyMeasurable f volume) (hf1 : MemLp f 1 volume)
    (hfp : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm (K ⋆[mul ℝ ℝ] f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by have := hpq.lt; linarith
  have hu : AEStronglyMeasurable (K ⋆[mul ℝ ℝ] f) volume :=
    hKm.aestronglyMeasurable.convolution (mul ℝ ℝ) hfm
  set u : 𝔼 → ℝ := hu.mk _ with hudef
  have hum : Measurable u := hu.stronglyMeasurable_mk.measurable
  have hue : (K ⋆[mul ℝ ℝ] f) =ᵐ[volume] u := hu.ae_eq_mk
  rw [eLpNorm_congr_ae hue]
  set M : ℝ≥0∞ := ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume with hM
  set S : ℕ → Set 𝔼 := fun N => {x | ‖x‖ ≤ N ∧ |u x| ≤ N} with hS
  have hSm : ∀ N, MeasurableSet (S N) := fun N =>
    (measurableSet_le measurable_norm measurable_const).inter
      (measurableSet_le hum.abs measurable_const)
  set w : ℕ → 𝔼 → ℝ := fun N => (S N).indicator u with hw
  have hwm : ∀ N, Measurable (w N) := fun N => hum.indicator (hSm N)
  have hwb : ∀ (N : ℕ) x, |w N x| ≤ (N : ℝ) ∧ ((N : ℝ) < ‖x‖ → w N x = 0) := by
    intro N x
    by_cases hx : x ∈ S N
    · simp only [hw, indicator_of_mem hx]
      exact ⟨hx.2, fun h => absurd hx.1 (not_le.2 h)⟩
    · simp only [hw, indicator_of_notMem hx]
      exact ⟨by simp, fun _ => trivial⟩
  have huw : ∀ (N : ℕ) x, u x * (w N x * |w N x| ^ (p - 2)) = w N x * (w N x * |w N x| ^ (p - 2)) := by
    intro N x
    by_cases hx : x ∈ S N
    · simp only [hw, indicator_of_mem hx]
    · simp [hw, indicator_of_notMem hx]
  have hstep : ∀ N : ℕ, eLpNorm (w N) (ENNReal.ofReal p) volume ≤ M := fun N =>
    dual_step hKm.aestronglyMeasurable hK2 hpq hC hdual hfm hf1 hfp hue (hwm N) (hwb N) (huw N)
  have hlp : ∀ N : ℕ, ∫⁻ x, ‖w N x‖ₑ ^ p ≤ M ^ p := by
    intro N
    have h1 := ENNReal.rpow_le_rpow (hstep N) hp0.le
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) (by simp)
      (hwm N).aestronglyMeasurable] at h1
    simp only [ENNReal.toReal_ofReal hp0.le] at h1
    rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one] at h1
  have hlim : ∀ x, ∀ᶠ N in Filter.atTop, w N x = u x := by
    intro x
    obtain ⟨N0, hN0⟩ := exists_nat_ge (max ‖x‖ |u x|)
    filter_upwards [Filter.eventually_ge_atTop N0] with N hN
    have : x ∈ S N := ⟨(le_max_left _ _).trans (hN0.trans (by exact_mod_cast hN)),
      (le_max_right _ _).trans (hN0.trans (by exact_mod_cast hN))⟩
    simp only [hw, indicator_of_mem this]
  have hfat := lintegral_le_of_eventually_eq hwm hlim hlp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) (by simp) hum.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofReal hp0.le]
  calc (∫⁻ x, ‖u x‖ₑ ^ p) ^ (1 / p) ≤ (M ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hfat (by positivity)
    _ = M := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

end TerminalFieldCoulomb.Banuelos
