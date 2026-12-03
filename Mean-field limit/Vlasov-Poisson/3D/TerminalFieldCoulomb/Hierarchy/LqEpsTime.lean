import Mathlib
import TerminalFieldCoulomb.Hierarchy.LqEpsLimit

/-!
# The fixed-`χ` limit identity (`hier_smooth_regularity`, the corresponding source passage; A46)

From the per-`ε` integrated identities (abstract form of `energy_identity_marked'` at `Θ_ε`,
`energy_identity_thetaEps_of`) to
`∫χ F_t^q − ∫χ F_0^q = ∫_{(0,t]} ∫ (χ · a(r,·) + bd(χ; r,·))`, with the bulk integrand
`lqA` independent of `χ` and ALL `Dχ`-carrying terms in `lqBd`.
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

section Time

variable {k : ℕ} {ψ : Space → ℝ} {ζ a : ℝ} {N : ℕ} {E : ℝ → Space → Space}

theorem lq_fixed_chi_limit {T ν : ℝ} (hT : 0 ≤ T) (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ) (ha : 0 < a)
    (hE : Continuous (uncurry E))
    {Hc : ℝ → (Fin k → Phase1) → ℝ} {Jc Cc : ℝ → (Fin k → Phase1) → Fin k → Space}
    {Bc Mc : ℝ → (Fin k → Phase1) → ℝ}
    (hHc : Continuous (uncurry Hc))
    (hHd : Continuous fun p : ℝ × (Fin k → Phase1) => fderiv ℝ (Hc p.1) p.2)
    (hH2 : ∀ s, ContDiff ℝ 2 (Hc s)) (hH0 : ∀ s ∈ Icc 0 T, ∀ Z, 0 ≤ Hc s Z)
    (hJm : ∀ i, Measurable fun p : ℝ × (Fin k → Phase1) => Jc p.1 p.2 i)
    (hCm : ∀ i, Measurable fun p : ℝ × (Fin k → Phase1) => Cc p.1 p.2 i)
    (hBm : Measurable fun p : ℝ × (Fin k → Phase1) => Bc p.1 p.2)
    (hMc : Continuous (uncurry Mc))
    (hbd : ∀ r ∈ Icc 0 T, ∀ᵐ Z ∂(volume : Measure (Fin k → Phase1)),
      (∀ i, ‖Jc r Z i‖ ≤ Mc r Z ∧ ‖Cc r Z i‖ ≤ Mc r Z) ∧ |Bc r Z| ≤ Mc r Z)
    {φ χ : (Fin k → Phase1) → ℝ} (hφ : ContDiff ℝ 2 φ) (hχ : ContDiff ℝ 2 χ)
    (hχc : HasCompactSupport χ) {q : ℝ} (hq : 2 ≤ q)
    (hpre : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T,
      (∫ z, χ z * thetaEps q ε (Real.exp (φ z) * Hc t z)) -
          ∫ z, χ z * thetaEps q ε (Real.exp (φ z) * Hc 0 z) =
        ∫ r in Ioc 0 t, lqEllAt ν φ (Hc r) χ (retField ψ ζ a N E r) (Jc r) (Cc r) (Bc r)
          (thP1 q ε) (thP2 q ε) (thPΦ q ε) (thPG q ε))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ z, χ z * (Real.exp (φ z) * Hc t z) ^ q) - ∫ z, χ z * (Real.exp (φ z) * Hc 0 z) ^ q =
      ∫ r in Ioc 0 t, lqEllInt ν φ χ ψ ζ a N E Hc Jc Cc Bc (fun x => q * x ^ (q - 1))
        (fun x => q * (q - 1) * x ^ (q - 2)) (fun x => (q - 2) * x ^ q)
        (fun x => (q - 1) * x ^ q) r := by
  have hmc := isAddHaar_volume_markCarrier k
  obtain ⟨c, hmeas, hbound, hlink, hlim⟩ := lq_slice_family hψ hζ ha hE hHc hHd hH2 hH0 hJm hCm hBm
    hMc hbd hφ hχ hχc hq
  have hKc : IsCompact (tsupport χ) := hχc
  have hχi : Integrable χ (volume : Measure (Fin k → Phase1)) :=
    hχ.continuous.integrable_of_hasCompactSupport hχc
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε using ⟨hε.1, hε.2.le⟩
  have hIcc : ∀ s ∈ Icc 0 t, s ∈ Icc 0 T := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  have hLHS : ∀ s ∈ Icc 0 T, Tendsto (fun ε : ℝ => ∫ z, χ z * thetaEps q ε
      (Real.exp (φ z) * Hc s z)) (𝓝[>] 0) (𝓝 (∫ z, χ z * (Real.exp (φ z) * Hc s z) ^ q)) := by
    intro s hs
    have hF : Continuous fun z => Real.exp (φ z) * Hc s z :=
      (Real.continuous_exp.comp hφ.continuous).mul (hHc.comp (continuous_const.prodMk continuous_id))
    obtain ⟨R, hR⟩ := hKc.exists_bound_of_continuousOn hF.continuousOn
    exact tendsto_integral_chi_thetaEps (μ := volume) hq hχ.continuous hχi hF
      (fun z _ => mul_nonneg (Real.exp_pos _).le (hH0 s hs z)) (R := R)
      (fun z hz => by simpa [Real.norm_eq_abs] using hR z hz)
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  -- time dominated convergence
  have hR : Tendsto (fun ε : ℝ => ∫ r in Ioc 0 t, ∫ z, ∑ j, lqCoefs ν φ (Hc r) χ
      (retField ψ ζ a N E r) (Jc r) (Cc r) (Bc r) j z * lqPfam q ε j (expWt φ (Hc r) z))
      (𝓝[>] 0) (𝓝 (∫ r in Ioc 0 t, ∫ z, ∑ j, lqCoefs ν φ (Hc r) χ
      (retField ψ ζ a N E r) (Jc r) (Cc r) (Bc r) j z * lqPlim q j (expWt φ (Hc r) z))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => c) ?_ ?_ ?_ ?_
    · filter_upwards [ev] with ε hε using (hmeas ε hε).aestronglyMeasurable
    · filter_upwards [ev] with ε hε
      refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr => ?_)
      rw [Real.norm_eq_abs]
      exact hbound ε hε r (hIcc r ⟨hr.1.le, hr.2⟩)
    · exact integrableOn_const (by simp) |>.integrable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr => ?_)
      exact hlim r (hIcc r ⟨hr.1.le, hr.2⟩)
  have hL : Tendsto (fun ε : ℝ => (∫ z, χ z * thetaEps q ε (Real.exp (φ z) * Hc t z)) -
      ∫ z, χ z * thetaEps q ε (Real.exp (φ z) * Hc 0 z)) (𝓝[>] 0)
      (𝓝 ((∫ z, χ z * (Real.exp (φ z) * Hc t z) ^ q) -
        ∫ z, χ z * (Real.exp (φ z) * Hc 0 z) ^ q)) := (hLHS t ht).sub (hLHS 0 h0T)
  have heq : (fun ε : ℝ => (∫ z, χ z * thetaEps q ε (Real.exp (φ z) * Hc t z)) -
      ∫ z, χ z * thetaEps q ε (Real.exp (φ z) * Hc 0 z)) =ᶠ[𝓝[>] 0]
      fun ε => ∫ r in Ioc 0 t, ∫ z, ∑ j, lqCoefs ν φ (Hc r) χ
      (retField ψ ζ a N E r) (Jc r) (Cc r) (Bc r) j z * lqPfam q ε j (expWt φ (Hc r) z) := by
    filter_upwards [ev] with ε hε
    rw [hpre ε hε t ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    exact hlink ε hε r (hIcc r ⟨hr.1.le, hr.2⟩)
  have := tendsto_nhds_unique (hL.congr' heq) hR
  rw [this]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  unfold lqEllInt
  refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
  exact (chi_lqA_add_lqBd_eq ν φ (Hc r) χ (retField ψ ζ a N E r) (Jc r) (Cc r) (Bc r)
    (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2)) (fun x => (q - 2) * x ^ q)
    (fun x => (q - 1) * x ^ q) Z).symm

end Time

end TerminalFieldCoulomb.Hierarchy
