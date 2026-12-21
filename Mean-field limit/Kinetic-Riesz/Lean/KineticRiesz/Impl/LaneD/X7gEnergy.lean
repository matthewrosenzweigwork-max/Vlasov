module

public import KineticRiesz.Impl.LaneD.X7gKin
public import KineticRiesz.Impl.LaneD.X7gPair
public import KineticRiesz.Impl.LaneD.X7gComb
public import KineticRiesz.Impl.LaneD.X7gBallInt

/-!
# X7g node GP.3, step (d): energy conservation (source l.8772-8790)

Along a smooth solution on `[0,b]` with characteristic flow `Φ = (X, V)` (κ = 1), compactly supported `f₀`,
`0 < s`, `s + 1 < d`: `E(t)/2 + U(t)` is constant, in initial coordinates (`X7gLag`):
`∫ |V_t|² f₀ + ∬ g_s(X_t z - X_t z') f₀ f₀ = ∫ |v|² f₀ + ∬ g_s(x - x') f₀ f₀`.
Route (l.8783): cut `g_s` off inside radius `ε` (`k_ε = ψ_ε g_s`), differentiate in initial coordinates
(`X7gKin`, `X7gPair`), bound the defect rate (`X7gComb`) by `C ∫_{|y| ≤ 2ε} |y|^{-1-s}` (`X7gBallInt`: `→ 0`), and
let `ε → 0` in the pair energy by dominated convergence. For `f₀ ≥ 0`, positivity of `g_s` (`s > 0`) bounds the
kinetic energy by the initial energy.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneD.X7g

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

variable {d : ℕ}

/-- **GP.3d (energy conservation, l.8776-8790: "Thus `E/2 + U` is constant").** Along a smooth solution on
`[0,b]` with characteristic flow `Φ` (κ = 1), compactly supported `f₀`, `0 < s`, `s + 1 < d`:
`∫ |V_t|² f₀ + ∬ g_s(X_t z - X_t z') f₀ f₀ = ∫ |v|² f₀ + ∬ g_s(x - x') f₀ f₀`. -/
theorem energy_conservation {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < d)
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) (hc₀ : HasCompactSupport f₀) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) b) :
    (∫ z, ‖(Φ t z).2‖ ^ 2 * f₀ z) +
        ∫ q : Phase d × Phase d, rieszPotential s ((Φ t q.1).1 - (Φ t q.2).1) * (f₀ q.1 * f₀ q.2) =
      (∫ z, ‖z.2‖ ^ 2 * f₀ z) +
        ∫ q : Phase d × Phase d, rieszPotential s (q.1.1 - q.2.1) * (f₀ q.1 * f₀ q.2) := by
  have hd : 1 ≤ d := LaneE.SingIBP.one_le_d_of hs0.le hsd
  have hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, by linarith⟩
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  have hΦ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) f 0 b Φ := hΦ
  obtain ⟨Y, -, hYc, -, -, -, hΦY, -⟩ := LaneH.charFlow_eq_flow_mp hs hb le_rfl hb.le hf hΦ
  have hf0c : Continuous f₀ := by
    have h0 := (LaneD.SpatialDecay.contDiff_slice (show (0 : ℝ) ∈ Icc (0 : ℝ) b from ⟨le_rfl, hb.le⟩)
      hf'.smooth).continuous
    rwa [hf'.initial] at h0
  obtain ⟨R0, hR0⟩ : ∃ R : ℝ, ∀ p ∈ Icc (0 : ℝ) b ×ˢ tsupport f₀, ‖Y p.1 p.2‖ ≤ R :=
    (isCompact_Icc.prod hc₀).exists_bound_of_continuousOn hYc.continuousOn
  set R : ℝ := max R0 0 with hRdef
  obtain ⟨Cp, hCp0, hpush⟩ := lintegral_flow_le hs hb hf hΦ hc₀
  obtain ⟨C, hC0, hCb⟩ := deriv_sum_bound hs0 hsd hb hf hΦ hc₀
  have hgm : Measurable (rieszPotential (d := d) s) := LaneD.FieldConv.measurable_rieszPotential s
  have hg0 : rieszPotential (d := d) s 0 = 0 := by
    simp [rieszPotential, hs0.ne', Real.zero_rpow (neg_ne_zero.2 hs0.ne')]
  set k : ℕ → Pos d → ℝ := fun n y => LaneE.SingIBP.cutε (LaneE.SingIBP.epsSeq n) y • rieszPotential s y
    with hkdef
  have hk : ∀ n, ContDiff ℝ 1 (k n) := fun n =>
    LaneE.SingIBP.contDiff_cut_smul (LaneE.SingIBP.contDiffOn_rieszPotential s) (LaneE.SingIBP.epsSeq_pos n)
  -- (1) the cut-off energy defect tends to zero
  set Pk : ℕ → ℝ → ℝ := fun n τ => ∫ q : Phase d × Phase d,
    k n ((Φ τ q.1).1 - (Φ τ q.2).1) * (f₀ q.1 * f₀ q.2) with hPk
  set I : ℕ → ℝ := fun n => (∫⁻ y in closedBall (0 : Pos d) (2 * LaneE.SingIBP.epsSeq n),
    ENNReal.ofReal (‖y‖ ^ (-(s + 1)))).toReal with hIdef
  have hD : ∀ n, |((∫ z, ‖(Φ t z).2‖ ^ 2 * f₀ z) + Pk n t) -
      ((∫ z, ‖z.2‖ ^ 2 * f₀ z) + Pk n 0)| ≤ C * I n * t := fun n => by
    obtain ⟨hK1, hK2⟩ := kinetic_lagrange hs hb hf hΦ hc₀ ht
    obtain ⟨hP1, hP2⟩ := pair_lagrange hs hb hf hΦ hc₀ (hk n) ht
    have hP0 : Pk n 0 = ∫ q : Phase d × Phase d, k n (q.1.1 - q.2.1) * (f₀ q.1 * f₀ q.2) := by
      simp only [hPk, hΦ'.1]
    rw [hP0, hK1, show Pk n t = _ from hP1]
    have := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := 0) (b := t) (C := C * I n)
      (f := fun u => (∫ z, 2 * inner ℝ (Φ u z).2 (rieszFieldSmooth s (f u) (Φ u z).1) * f₀ z) +
        ∫ q : Phase d × Phase d,
          fderiv ℝ (k n) ((Φ u q.1).1 - (Φ u q.2).1) ((Φ u q.1).2 - (Φ u q.2).2) * (f₀ q.1 * f₀ q.2))
      (Filter.Eventually.of_forall fun u hu => by
        rw [uIoc_of_le ht.1] at hu
        exact hCb _ (LaneE.SingIBP.epsSeq_pos n) u ⟨hu.1.le, hu.2.trans ht.2⟩)
    rw [sub_zero, abs_of_nonneg ht.1] at this
    have heq : (∫ z, ‖z.2‖ ^ 2 * f₀ z) + (∫ u in (0 : ℝ)..t,
        ∫ z, 2 * inner ℝ (Φ u z).2 (rieszFieldSmooth s (f u) (Φ u z).1) * f₀ z) +
        ((∫ q : Phase d × Phase d, k n (q.1.1 - q.2.1) * (f₀ q.1 * f₀ q.2)) +
          ∫ u in (0 : ℝ)..t, ∫ q : Phase d × Phase d,
            fderiv ℝ (k n) ((Φ u q.1).1 - (Φ u q.2).1) ((Φ u q.1).2 - (Φ u q.2).2) * (f₀ q.1 * f₀ q.2)) -
        ((∫ z, ‖z.2‖ ^ 2 * f₀ z) + ∫ q : Phase d × Phase d, k n (q.1.1 - q.2.1) * (f₀ q.1 * f₀ q.2)) =
        (∫ u in (0 : ℝ)..t, ∫ z, 2 * inner ℝ (Φ u z).2 (rieszFieldSmooth s (f u) (Φ u z).1) * f₀ z) +
          ∫ u in (0 : ℝ)..t, ∫ q : Phase d × Phase d,
            fderiv ℝ (k n) ((Φ u q.1).1 - (Φ u q.2).1) ((Φ u q.1).2 - (Φ u q.2).2) * (f₀ q.1 * f₀ q.2) := by
      ring
    rw [← intervalIntegral.integral_add hK2 hP2] at heq
    rw [heq, ← Real.norm_eq_abs]
    exact this
  have hI : Tendsto I atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => 2 * LaneE.SingIBP.epsSeq n) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
      · simpa using LaneE.SingIBP.tendsto_epsSeq.const_mul 2
      · exact mul_pos two_pos (LaneE.SingIBP.epsSeq_pos n)
    have h3 := (tendsto_lintegral_closedBall_rpow (d := d) hs0.le hsd).comp h2
    have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
    simpa [hIdef, Function.comp_def] using h4
  have hDlim : Tendsto (fun n => ((∫ z, ‖(Φ t z).2‖ ^ 2 * f₀ z) + Pk n t) -
      ((∫ z, ‖z.2‖ ^ 2 * f₀ z) + Pk n 0)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => C * I n * t) (fun n => by rw [Real.norm_eq_abs]; exact hD n) ?_
    simpa using (hI.const_mul C).mul_const t
  -- (2) the cut-off pair energy converges to the pair energy
  have hlim : ∀ τ ∈ Icc (0 : ℝ) b, Tendsto (fun n => Pk n τ) atTop
      (𝓝 (∫ q : Phase d × Phase d, rieszPotential s ((Φ τ q.1).1 - (Φ τ q.2).1) * (f₀ q.1 * f₀ q.2))) := by
    intro τ hτ
    have hΦτ : Φ τ = Y τ := funext (hΦY τ hτ)
    have hYτ : Continuous (Y τ) := hYc.comp (continuous_const.prodMk continuous_id)
    obtain ⟨X, hXdef⟩ : ∃ X : Phase d → Pos d, ∀ z, X z = (Y τ z).1 := ⟨_, fun _ => rfl⟩
    have hXc : Continuous X := by
      rw [show X = fun z => (Y τ z).1 from funext hXdef]; exact hYτ.fst
    have hXR : ∀ z ∈ tsupport f₀, ‖X z‖ ≤ R := fun z hz =>
      by rw [hXdef]; exact (norm_fst_le _).trans ((hR0 (τ, z) ⟨hτ, hz⟩).trans (le_max_left _ _))
    have hpushτ : ∀ x : Pos d, ∀ h : Pos d → ℝ≥0∞, Measurable h →
        ∫⁻ z, ENNReal.ofReal |f₀ z| * h (x - X z) ≤ ENNReal.ofReal Cp * ∫⁻ y, h y := fun x h hh => by
      have := hpush τ hτ x h hh
      simpa only [hΦτ, hXdef] using this
    simp only [hPk, hΦτ, ← hXdef]
    -- the dominating function
    set bd : Phase d × Phase d → ℝ := fun q => |rieszPotential s (X q.1 - X q.2)| * |f₀ q.1 * f₀ q.2|
      with hbd
    set B : Set (Pos d) := closedBall 0 (2 * R) with hBdef
    set h : Pos d → ℝ≥0∞ := B.indicator fun y => ENNReal.ofReal |rieszPotential s y| with hhdef
    have hhm : Measurable h := (ENNReal.measurable_ofReal.comp hgm.abs).indicator measurableSet_closedBall
    have hhfin : ∫⁻ y, h y < ⊤ := by
      rw [hhdef, lintegral_indicator measurableSet_closedBall]
      have hi := ((LaneE.SingIBP.locallyIntegrable_rieszPotential (d := d) hs0.le hsd).integrableOn_isCompact
        (isCompact_closedBall 0 (2 * R)))
      refine lt_of_le_of_lt (le_of_eq ?_) hi.2
      refine lintegral_congr fun y => ?_
      rw [← ofReal_norm, Real.norm_eq_abs]
    have hbdm : Measurable bd :=
      ((hgm.comp ((hXc.comp continuous_fst).sub (hXc.comp continuous_snd)).measurable).abs).mul
        (((hf0c.comp continuous_fst).mul (hf0c.comp continuous_snd)).measurable.abs)
    have hbdi : Integrable bd := by
      refine ⟨hbdm.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hf0i : Integrable f₀ := hf0c.integrable_of_hasCompactSupport hc₀
      have hpt : ∀ q : Phase d × Phase d, ‖bd q‖ₑ ≤
          ENNReal.ofReal |f₀ q.1| * (ENNReal.ofReal |f₀ q.2| * h (X q.1 - X q.2)) := fun q => by
        by_cases h0 : f₀ q.1 * f₀ q.2 = 0
        · show ‖|rieszPotential s (X q.1 - X q.2)| * |f₀ q.1 * f₀ q.2|‖ₑ ≤ _
          rw [h0]; simp
        · have h1 : q.1 ∈ tsupport f₀ := subset_tsupport _ (left_ne_zero_of_mul h0)
          have h2 : q.2 ∈ tsupport f₀ := subset_tsupport _ (right_ne_zero_of_mul h0)
          have hm : X q.1 - X q.2 ∈ B := by
            rw [hBdef, mem_closedBall_zero_iff]
            have := norm_sub_le (X q.1) (X q.2)
            linarith [hXR q.1 h1, hXR q.2 h2]
          rw [hhdef, indicator_of_mem hm, hbd]
          simp only
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _),
            ← ENNReal.ofReal_mul (abs_nonneg _)]
          apply le_of_eq; congr 1
          simp only [abs_mul, abs_abs]; ring
      calc ∫⁻ q, ‖bd q‖ₑ ≤ ∫⁻ q : Phase d × Phase d,
            ENNReal.ofReal |f₀ q.1| * (ENNReal.ofReal |f₀ q.2| * h (X q.1 - X q.2)) := lintegral_mono hpt
        _ = ∫⁻ z, ENNReal.ofReal |f₀ z| * ∫⁻ z', ENNReal.ofReal |f₀ z'| * h (X z - X z') := by
            rw [Measure.volume_eq_prod, lintegral_prod _ (by
              exact ((ENNReal.measurable_ofReal.comp (hf0c.measurable.abs.comp measurable_fst)).mul
                ((ENNReal.measurable_ofReal.comp (hf0c.measurable.abs.comp measurable_snd)).mul
                  (hhm.comp ((hXc.comp continuous_fst).sub (hXc.comp continuous_snd)).measurable))).aemeasurable)]
            refine lintegral_congr fun z => ?_
            simp only
            exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ∫⁻ z, ENNReal.ofReal |f₀ z| * (ENNReal.ofReal Cp * ∫⁻ y, h y) :=
            lintegral_mono fun z => by gcongr; exact hpushτ (X z) h hhm
        _ = (∫⁻ z, ENNReal.ofReal |f₀ z|) * (ENNReal.ofReal Cp * ∫⁻ y, h y) :=
            lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hhfin.ne)
        _ < ⊤ := by
            refine ENNReal.mul_lt_top ?_ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hhfin)
            have := hf0i.abs.2
            rw [HasFiniteIntegral] at this
            refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun z => ?_)) this
            rw [Real.enorm_eq_ofReal_abs, abs_abs]
    refine tendsto_integral_of_dominated_convergence bd (fun n => ?_) hbdi (fun n => ?_) ?_
    · exact (((hk n).continuous.comp ((hXc.comp continuous_fst).sub (hXc.comp continuous_snd))).mul
        ((hf0c.comp continuous_fst).mul (hf0c.comp continuous_snd))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun q => ?_
      simp only [hbd, hkdef, smul_eq_mul, Real.norm_eq_abs, abs_mul]
      gcongr
      calc |LaneE.SingIBP.cutε (LaneE.SingIBP.epsSeq n) (X q.1 - X q.2)| *
            |rieszPotential s (X q.1 - X q.2)| ≤ 1 * |rieszPotential s (X q.1 - X q.2)| :=
            mul_le_mul_of_nonneg_right (LaneE.SingIBP.abs_cutε_le_one _ _) (abs_nonneg _)
        _ = _ := one_mul _
    · refine Filter.Eventually.of_forall fun q => ?_
      by_cases hy : X q.1 - X q.2 = 0
      · simp only [hkdef, hy, hg0, smul_zero, zero_mul]
        exact tendsto_const_nhds
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [LaneE.SingIBP.eventually_cutε_eq_one hy] with n hn
        simp only [hkdef, hn, one_smul]
  -- (3) conclude
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) b := ⟨le_rfl, hb.le⟩
  have hlim0 := hlim 0 h0mem
  simp only [hΦ'.1] at hlim0
  have hDlim' : Tendsto (fun n => ((∫ z, ‖(Φ t z).2‖ ^ 2 * f₀ z) + Pk n t) -
      ((∫ z, ‖z.2‖ ^ 2 * f₀ z) + Pk n 0)) atTop
      (𝓝 (((∫ z, ‖(Φ t z).2‖ ^ 2 * f₀ z) +
          ∫ q : Phase d × Phase d, rieszPotential s ((Φ t q.1).1 - (Φ t q.2).1) * (f₀ q.1 * f₀ q.2)) -
        ((∫ z, ‖z.2‖ ^ 2 * f₀ z) +
          ∫ q : Phase d × Phase d, rieszPotential s (q.1.1 - q.2.1) * (f₀ q.1 * f₀ q.2)))) := by
    have h0' : Tendsto (fun n => Pk n 0) atTop
        (𝓝 (∫ q : Phase d × Phase d, rieszPotential s (q.1.1 - q.2.1) * (f₀ q.1 * f₀ q.2))) := by
      exact hlim0
    exact (tendsto_const_nhds.add (hlim t ht)).sub (tendsto_const_nhds.add h0')
  have := tendsto_nhds_unique hDlim' hDlim
  linarith

/-- **GP.3d, consequence (l.8790: "For `c > 0` use positivity").** For nonnegative data the kinetic energy along
the flow is bounded by the initial energy: `∫ |V_t|² f₀ ≤ ∫ |v|² f₀ + ∬ g_s(x - x') f₀ f₀`. -/
theorem kinetic_le_initial_energy {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < d)
    {f₀ : Phase d → ℝ} (hf0 : ∀ z, 0 ≤ f₀ z) {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) (hc₀ : HasCompactSupport f₀) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) b) :
    ∫ z, ‖(Φ t z).2‖ ^ 2 * f₀ z ≤
      (∫ z, ‖z.2‖ ^ 2 * f₀ z) +
        ∫ q : Phase d × Phase d, rieszPotential s (q.1.1 - q.2.1) * (f₀ q.1 * f₀ q.2) := by
  have h := energy_conservation hs0 hsd hb hf hΦ hc₀ ht
  have hU : 0 ≤ ∫ q : Phase d × Phase d,
      rieszPotential s ((Φ t q.1).1 - (Φ t q.2).1) * (f₀ q.1 * f₀ q.2) := by
    refine integral_nonneg fun q => mul_nonneg ?_ (mul_nonneg (hf0 q.1) (hf0 q.2))
    simp only [rieszPotential, hs0.ne', ↓reduceIte]
    exact div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hs0.le
  linarith

end KineticRiesz.Impl.LaneD.X7g
