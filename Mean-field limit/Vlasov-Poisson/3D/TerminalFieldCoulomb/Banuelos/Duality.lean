import Mathlib

/-!
# Bañuelos, Thm 2.17 / Remark 7.2: `L^p`–`L^q` norming (supporting estimate `b_duality`)

Source: `external:banuelos2020#Thm2.17` (`(L^p)* = L^q`, `‖L‖ = ‖g‖_q`, `σ`-finite, `1 ≤ p < ∞`), used
in Thm 7.2 only through Remark 7.2: *the supremum may be taken over `C_0^∞`*.

What is proved here (real-valued functions, `1 < p < ∞`, `q` the conjugate exponent):

* `abs_integral_mul_le`: Hölder, `|∫ h g| ≤ ‖h‖_p ‖g‖_q`;
* `exists_norming`: for `h ∈ L^p` with `‖h‖_p ≠ 0` there is `g₀ ∈ L^q`, `‖g₀‖_q = 1`, `∫ h g₀ = ‖h‖_p`;
* `duality_norming` (on a finite-dimensional real normed space with Haar measure, in particular `ℝ³`):
  `‖h‖_p = sup { |∫ h g| : g ∈ C_c^∞, ‖g‖_q ≤ 1 }` (`IsLUB`).

NOT proved here: the Riesz representation `(L^p)* = L^q` itself, and the endpoint `p = 1`
(`q = ∞`); neither is consumed by Thm 7.2 (which uses the norming formula for `p' ∈ (1,∞)`).
-/

namespace TerminalFieldCoulomb.Banuelos

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

section General

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Hölder: `|∫ h g| ≤ ‖h‖_p ‖g‖_q`. -/
theorem abs_integral_mul_le {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] {h g : α → ℝ}
    (hh : MemLp h p μ) (hg : MemLp g q μ) :
    |∫ x, h x * g x ∂μ| ≤ (eLpNorm h p μ).toReal * (eLpNorm g q μ).toReal := by
  have hmul : MemLp (h * g) 1 μ := MemLp.mul (r := 1) hh hg
  have h1 : eLpNorm (h * g) 1 μ ≤ eLpNorm h p μ * eLpNorm g q μ := by
    have := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := 1) hh.aestronglyMeasurable hg.aestronglyMeasurable
    simpa [smul_eq_mul] using this
  have h2 : |∫ x, h x * g x ∂μ| ≤ (eLpNorm (h * g) 1 μ).toReal := by
    calc |∫ x, h x * g x ∂μ| = ‖∫ x, h x * g x ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖h x * g x‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ x, ‖(h * g) x‖ ∂μ := rfl
      _ = (eLpNorm (h * g) 1 μ).toReal := by
          rw [integral_norm_eq_lintegral_enorm hmul.aestronglyMeasurable,
            eLpNorm_one_eq_lintegral_enorm]
          all_goals exact hmul.aestronglyMeasurable
  refine h2.trans ?_
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hh.eLpNorm_ne_top hg.eLpNorm_ne_top) h1

/-- The norming function of `h ∈ L^p`: `g = ‖h‖^{p-1} sgn h / ‖h‖_p^{p-1}`. -/
theorem exists_norming {p q : ℝ} (hpq : p.HolderConjugate q) {h : α → ℝ}
    (hh : MemLp h (ENNReal.ofReal p) μ) (h0 : eLpNorm h (ENNReal.ofReal p) μ ≠ 0) :
    ∃ g : α → ℝ, MemLp g (ENNReal.ofReal q) μ ∧ eLpNorm g (ENNReal.ofReal q) μ = 1 ∧
      ∫ x, h x * g x ∂μ = (eLpNorm h (ENNReal.ofReal p) μ).toReal := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hp1 : 1 < p := hpq.lt
  have hpm : 0 < p - 1 := by linarith
  have hP0 : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  have hQ0 : ENNReal.ofReal q ≠ 0 := by simpa using hq0
  have hPt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hQt : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hPr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hQr : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  set A : ℝ := (eLpNorm h (ENNReal.ofReal p) μ).toReal with hA
  have hApos : 0 < A := ENNReal.toReal_pos h0 hh.eLpNorm_ne_top
  have hnorm := hh.eLpNorm_eq_integral_rpow_norm hP0 hPt
  rw [hPr] at hnorm
  have hI0 : 0 ≤ ∫ x, ‖h x‖ ^ p ∂μ := integral_nonneg fun x => by positivity
  have hI : ∫ x, ‖h x‖ ^ p ∂μ = A ^ p := by
    have : A = (∫ x, ‖h x‖ ^ p ∂μ) ^ p⁻¹ := by
      rw [hA, hnorm, ENNReal.toReal_ofReal (by positivity)]
    rw [this, ← Real.rpow_mul hI0, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  have hint : Integrable (fun x => ‖h x‖ ^ p) μ := by
    simpa [hPr] using hh.integrable_norm_rpow hP0 hPt
  set c : ℝ := (A ^ (p - 1))⁻¹ with hc
  have hcpos : 0 < c := by positivity
  set g : α → ℝ := fun x => c * (‖h x‖ ^ (p - 1) * (h x / ‖h x‖)) with hg
  have hgnorm : ∀ x, ‖g x‖ ^ q = (c ^ q) * ‖h x‖ ^ p := by
    intro x
    by_cases hx : h x = 0
    · simp [hg, hx, Real.zero_rpow hp0.ne', Real.zero_rpow hq0.ne']
    · have hx' : 0 < ‖h x‖ := norm_pos_iff.mpr hx
      have e : ‖g x‖ = c * ‖h x‖ ^ (p - 1) := by
        simp only [hg, norm_mul, Real.norm_of_nonneg hcpos.le, norm_div, norm_norm,
          Real.norm_of_nonneg (Real.rpow_nonneg hx'.le _)]
        rw [div_self hx'.ne', mul_one]
      rw [e, Real.mul_rpow hcpos.le (by positivity), ← Real.rpow_mul hx'.le, hpq.sub_one_mul_conj]
  have hcq : c ^ q = (A ^ p)⁻¹ := by
    rw [hc, Real.inv_rpow (by positivity), ← Real.rpow_mul hApos.le, hpq.sub_one_mul_conj]
  have hgint : Integrable (fun x => ‖g x‖ ^ ((ENNReal.ofReal q).toReal)) μ := by
    simp only [hQr, hgnorm]
    exact hint.const_mul _
  have hgmeas : AEStronglyMeasurable g μ := by
    have h1 := hh.aestronglyMeasurable.aemeasurable
    have : AEMeasurable g μ :=
      aemeasurable_const.mul ((h1.norm.pow_const (p - 1)).mul (h1.div h1.norm))
    exact this.aestronglyMeasurable
  have hgmem : MemLp g (ENNReal.ofReal q) μ := by
    refine (memLp_norm_rpow_iff (p := ENNReal.ofReal q) (q := ENNReal.ofReal q) hgmeas hQ0 hQt).1 ?_
    rw [ENNReal.div_self hQ0 hQt, memLp_one_iff_integrable]
    exact hgint
  refine ⟨g, hgmem, ?_, ?_⟩
  · have := hgmem.eLpNorm_eq_integral_rpow_norm hQ0 hQt
    rw [this, hQr]
    have : ∫ x, ‖g x‖ ^ q ∂μ = 1 := by
      simp only [hgnorm]
      rw [integral_const_mul, hI, hcq, inv_mul_cancel₀ (by positivity)]
    rw [this]; simp
  · have e : ∀ x, h x * g x = c * ‖h x‖ ^ p := by
      intro x
      by_cases hx : h x = 0
      · simp [hg, hx, Real.zero_rpow hp0.ne']
      · have hx' : 0 < ‖h x‖ := norm_pos_iff.mpr hx
        have : h x * h x = ‖h x‖ * ‖h x‖ := by
          rw [Real.norm_eq_abs, abs_mul_abs_self]
        have e2 : ‖h x‖ ^ p = ‖h x‖ ^ (p - 1) * ‖h x‖ := by
          rw [← Real.rpow_add_one hx'.ne']; ring_nf
        simp only [hg]
        rw [e2]
        field_simp
        linarith [this]
    simp only [e]
    rw [integral_const_mul, hI, hc, ← Real.rpow_neg hApos.le, ← Real.rpow_add hApos,
      show -(p - 1) + p = 1 by ring, Real.rpow_one]

end General

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

/-- **Duality (norming) with `C_c^∞` test functions** (Bañuelos Thm 2.17 with Remark 7.2):
for `1 < p < ∞` and `q` conjugate, `‖h‖_p = sup { |∫ h g| : g ∈ C_c^∞, ‖g‖_q ≤ 1 }`. -/
theorem duality_norming {p q : ℝ} (hpq : p.HolderConjugate q) {h : E → ℝ}
    (hh : MemLp h (ENNReal.ofReal p) μ) :
    IsLUB {r : ℝ | ∃ g : E → ℝ, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧
        eLpNorm g (ENNReal.ofReal q) μ ≤ 1 ∧ r = |∫ x, h x * g x ∂μ|}
      (eLpNorm h (ENNReal.ofReal p) μ).toReal := by
  haveI : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) :=
    Real.HolderConjugate.ennrealOfReal hpq
  have hq0 : 0 < q := hpq.symm.pos
  have hQt : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hQ1 : 1 ≤ ENNReal.ofReal q := by
    have := hpq.symm.lt
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal this.le
  set A : ℝ := (eLpNorm h (ENNReal.ofReal p) μ).toReal with hA
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  refine ⟨?_, ?_⟩
  · rintro r ⟨g, hgc, hgd, hg1, rfl⟩
    have hgm : MemLp g (ENNReal.ofReal q) μ := hgd.continuous.memLp_of_hasCompactSupport hgc
    have h1 := abs_integral_mul_le hh hgm
    have h2 : (eLpNorm g (ENNReal.ofReal q) μ).toReal ≤ 1 :=
      ENNReal.toReal_mono ENNReal.one_ne_top hg1 |>.trans (by simp)
    calc _ ≤ A * (eLpNorm g (ENNReal.ofReal q) μ).toReal := h1
      _ ≤ A * 1 := by gcongr
      _ = A := mul_one A
  · intro u hu
    by_cases h0 : eLpNorm h (ENNReal.ofReal p) μ = 0
    · have : A = 0 := by rw [hA, h0]; simp
      have h00 : (0 : ℝ) ∈ {r : ℝ | ∃ g : E → ℝ, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧
        eLpNorm g (ENNReal.ofReal q) μ ≤ 1 ∧ r = |∫ x, h x * g x ∂μ|} :=
        ⟨0, HasCompactSupport.zero, contDiff_const, by simp, by simp⟩
      rw [this]; exact hu h00
    · obtain ⟨g₀, hg₀m, hg₀n, hg₀i⟩ := exists_norming hpq hh h0
      refine le_of_forall_pos_le_add fun ε hε => ?_
      set δ : ℝ := ε / (2 * (A + 1)) with hδ
      have hδpos : 0 < δ := by positivity
      obtain ⟨g', hg'c, hg'd, hg'n⟩ := MemLp.exist_eLpNorm_sub_le hQt hQ1 hg₀m hδpos
      have hg'm : MemLp g' (ENNReal.ofReal q) μ := hg'd.continuous.memLp_of_hasCompactSupport hg'c
      have hdm : MemLp (g₀ - g') (ENNReal.ofReal q) μ := hg₀m.sub hg'm
      have hnorm' : eLpNorm g' (ENNReal.ofReal q) μ ≤ 1 + ENNReal.ofReal δ := by
        have : g' = g₀ - (g₀ - g') := by simp
        calc eLpNorm g' (ENNReal.ofReal q) μ = eLpNorm (g₀ - (g₀ - g')) (ENNReal.ofReal q) μ := by
              rw [← this]
          _ ≤ eLpNorm g₀ (ENNReal.ofReal q) μ + eLpNorm (g₀ - g') (ENNReal.ofReal q) μ :=
              eLpNorm_sub_le hQ1
          _ ≤ 1 + ENNReal.ofReal δ := by rw [hg₀n]; gcongr
      set g : E → ℝ := (1 + δ)⁻¹ • g' with hg
      have hgc : HasCompactSupport g := hg'c.smul_left
      have hgd : ContDiff ℝ ∞ g := contDiff_const.smul hg'd
      have hgn : eLpNorm g (ENNReal.ofReal q) μ ≤ 1 := by
        have hpos : 0 ≤ (1 + δ)⁻¹ := by positivity
        calc eLpNorm g (ENNReal.ofReal q) μ
            = ENNReal.ofReal (1 + δ)⁻¹ * eLpNorm g' (ENNReal.ofReal q) μ := by
              rw [hg, eLpNorm_const_smul, Real.enorm_eq_ofReal hpos]
          _ ≤ ENNReal.ofReal (1 + δ)⁻¹ * (1 + ENNReal.ofReal δ) := by gcongr
          _ = 1 := by
              rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hδpos.le,
                ← ENNReal.ofReal_mul hpos, inv_mul_cancel₀ (by positivity)]
      -- integrals
      have hi0 : Integrable (fun x => h x * g₀ x) μ :=
        memLp_one_iff_integrable.1 (MemLp.mul (r := 1) hh hg₀m)
      have hi1 : Integrable (fun x => h x * g' x) μ :=
        memLp_one_iff_integrable.1 (MemLp.mul (r := 1) hh hg'm)
      have hi2 : Integrable (fun x => h x * (g₀ - g') x) μ :=
        memLp_one_iff_integrable.1 (MemLp.mul (r := 1) hh hdm)
      have hE : |∫ x, h x * (g₀ - g') x ∂μ| ≤ A * δ := by
        refine (abs_integral_mul_le hh hdm).trans ?_
        have : (eLpNorm (g₀ - g') (ENNReal.ofReal q) μ).toReal ≤ δ :=
          (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg'n).trans (by rw [ENNReal.toReal_ofReal hδpos.le])
        gcongr
      have hsplit : ∫ x, h x * g' x ∂μ = A - ∫ x, h x * (g₀ - g') x ∂μ := by
        have hA' : ∫ x, h x * g₀ x ∂μ = A := hg₀i
        rw [← hA']
        have : (fun x => h x * g' x) = fun x => h x * g₀ x - h x * (g₀ - g') x := by
          funext x; simp [mul_sub]
        rw [this, integral_sub hi0 hi2]
      have hlow : A - A * δ ≤ ∫ x, h x * g' x ∂μ := by
        rw [hsplit]; linarith [(abs_le.1 hE).2]
      have hgint : ∫ x, h x * g x ∂μ = (1 + δ)⁻¹ * ∫ x, h x * g' x ∂μ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [hg, Pi.smul_apply, smul_eq_mul]; ring
      have hu' := hu ⟨g, hgc, hgd, hgn, rfl⟩
      have h1 : (1 + δ)⁻¹ * (A - A * δ) ≤ ∫ x, h x * g x ∂μ := by
        rw [hgint]; gcongr
      have h2 : A - ε ≤ (1 + δ)⁻¹ * (A - A * δ) := by
        have hd : 2 * A * δ ≤ ε := by
          rw [hδ]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
        rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        nlinarith [mul_pos hε hδpos]
      linarith [le_abs_self (∫ x, h x * g x ∂μ)]

end Euclidean

end TerminalFieldCoulomb.Banuelos
