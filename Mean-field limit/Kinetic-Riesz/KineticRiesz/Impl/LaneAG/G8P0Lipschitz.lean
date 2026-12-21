module

public import KineticRiesz.Impl.LaneC.PropGradientFineDefect
public import KineticRiesz.Impl.LaneA.KernelGradBound

/-!
# prop:gradient G8 leaf `g8_p0_lipschitz` (lane AG)

The `v`-marginals `p0(x) = ∫ p(x, v) dv` of the two weights of the second range, in the `u`-frame
(`p = f_u`, resp. `p = f_u ℓ_u[b]`), are Lipschitz in `x`, uniformly in `b ∈ (0, 1]` and `u ∈ [0, T]`
(source l.2712-2716: `‖∇ p0‖_∞ ≤ C`).

Proof. Generic lemma `g8_marginal_lip`: `p` continuous, `‖p‖ ≤ C ω`, a.e. differentiable with a.e.
`‖Dp‖ ≤ C ω`, Lipschitz on balls; for `‖x - x'‖ ≤ 1` the a.e. mean value along the constant shift
`(x' - x, 0)` (`exists_eps_ae_mean_value` with `ε = 0`), the weight comparison `ω(y + (v, 0)) ≤ e^Cw ω(y)`
and continuity give `‖p(y + (ξ, 0)) - p(y)‖ ≤ C e^Cw ω(y) ‖ξ‖` for every `y`, which is integrated over the
slice with `∫ ω(x, v) dv ≤ Mw`; for `‖x - x'‖ ≥ 1` the crude bound `‖∫ p(x, ·)‖ ≤ C Mw` is used.
The leaf then follows from `hsol.weighted` (first weight) and `scorebounds` clauses 5-6 (second weight).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneAG

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneC.PropGradientAux
open scoped ENNReal NNReal InnerProductSpace

variable {d : ℕ} {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

/-- Generic translation estimate for the `v`-marginal of a locally Lipschitz density dominated by a
weight `ω` (with weight comparison under unit position shifts and a uniform `v`-marginal bound):
`‖∫ p(x,v) dv - ∫ p(x',v) dv‖ ≤ Cp Mw (2 + e^Cw) ‖x - x'‖`. -/
theorem g8_marginal_lip {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {ω : Phase d → ℝ} (hωc : Continuous ω) (hω0 : ∀ z, 0 ≤ ω z) {Cw : ℝ}
    (hcomp : ∀ (y : Phase d) (v : Pos d), ‖v‖ ≤ 1 → ω (y + (v, 0)) ≤ Real.exp Cw * ω y)
    {Mw : ℝ} (hMw0 : 0 ≤ Mw)
    (hMw : ∀ x : Pos d, ∫⁻ v : Pos d, ENNReal.ofReal (ω (x, v)) ≤ ENNReal.ofReal Mw)
    {p : Phase d → F} {Cp : ℝ} (hCp : 0 ≤ Cp)
    (hpc : Continuous p) (hpb : ∀ z, ‖p z‖ ≤ Cp * ω z)
    (hpL : ∀ R : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K p (closedBall 0 R))
    (hpd : ∀ᵐ z, DifferentiableAt ℝ p z) (hpm : ∀ᵐ z, ‖fderiv ℝ p z‖ ≤ Cp * ω z) (x x' : Pos d) :
    ‖(∫ v, p (x, v)) - ∫ v, p (x', v)‖ ≤ Cp * Mw * (2 + Real.exp Cw) * ‖x - x'‖ := by
  have := phase_isAddHaar (d := d)
  have hcv : ∀ y : Pos d, Continuous fun v : Pos d => ((y, v) : Phase d) :=
    fun y => continuous_const.prodMk continuous_id
  have hωi : ∀ y : Pos d, Integrable (fun v => ω (y, v)) volume := fun y => by
    refine ⟨(hωc.comp (hcv y)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    calc ∫⁻ v, ‖ω (y, v)‖ₑ ∂volume = ∫⁻ v, ENNReal.ofReal (ω (y, v)) := by
          refine lintegral_congr fun v => ?_
          rw [Real.enorm_eq_ofReal (hω0 _)]
      _ ≤ ENNReal.ofReal Mw := hMw y
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hpi : ∀ y : Pos d, Integrable (fun v => p (y, v)) volume := fun y =>
    ((hωi y).const_mul Cp).mono' (hpc.comp (hcv y)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => hpb (y, v))
  have hωint : ∀ y : Pos d, ∫ v, ω (y, v) ≤ Mw := fun y => by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun v => hω0 _)
      (hωi y).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hMw0 (hMw y)
  have hmarg : ∀ y : Pos d, ‖∫ v, p (y, v)‖ ≤ Cp * Mw := fun y =>
    calc ‖∫ v, p (y, v)‖ ≤ ∫ v, Cp * ω (y, v) :=
          norm_integral_le_of_norm_le ((hωi y).const_mul Cp)
            (Filter.Eventually.of_forall fun v => hpb (y, v))
      _ = Cp * ∫ v, ω (y, v) := integral_const_mul _ _
      _ ≤ Cp * Mw := mul_le_mul_of_nonneg_left (hωint y) hCp
  have hc0 : 0 ≤ Cp * Mw := mul_nonneg hCp hMw0
  have he0 := Real.exp_pos Cw
  by_cases hx : 1 ≤ ‖x - x'‖
  · calc ‖(∫ v, p (x, v)) - ∫ v, p (x', v)‖ ≤ ‖∫ v, p (x, v)‖ + ‖∫ v, p (x', v)‖ := norm_sub_le _ _
      _ ≤ Cp * Mw + Cp * Mw := add_le_add (hmarg x) (hmarg x')
      _ ≤ Cp * Mw * (2 + Real.exp Cw) * ‖x - x'‖ := by
          have h2 : (2 : ℝ) ≤ (2 + Real.exp Cw) * ‖x - x'‖ := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left h2 hc0]
  · have hx' : ‖x - x'‖ < 1 := not_le.mp hx
    set ξ : Pos d := x' - x with hξdef
    have hξn : ‖ξ‖ = ‖x - x'‖ := norm_sub_rev _ _
    have hξ : ‖ξ‖ ≤ 1 := by rw [hξn]; exact hx'.le
    obtain ⟨ε₀, h0, hmv⟩ := exists_eps_ae_mean_value (volume : Measure (Phase d)) (F := F)
    have hmv' := hmv (fun _ => ((ξ, 0) : Phase d)) 0 (LipschitzWith.const _) zero_le p
      (fun z => Cp * ω z) hpL (measurable_const.mul hωc.measurable) hpd hpm
    have hae : ∀ᵐ y : Phase d, ‖p (y + ((ξ, 0) : Phase d)) - p y‖ ≤ Cp * Real.exp Cw * ω y * ‖ξ‖ := by
      filter_upwards [hmv'] with y hy
      have hnn : 0 ≤ Cp * Real.exp Cw * ω y * ‖ξ‖ :=
        mul_nonneg (mul_nonneg (mul_nonneg hCp he0.le) (hω0 y)) (norm_nonneg _)
      have hI : ∫⁻ s in Icc (0 : ℝ) 1,
          ENNReal.ofReal (Cp * ω (y + s • ((ξ, 0) : Phase d)) * ‖((ξ, 0) : Phase d)‖) ≤
          ENNReal.ofReal (Cp * Real.exp Cw * ω y * ‖ξ‖) := by
        calc ∫⁻ s in Icc (0 : ℝ) 1,
              ENNReal.ofReal (Cp * ω (y + s • ((ξ, 0) : Phase d)) * ‖((ξ, 0) : Phase d)‖)
            ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal (Cp * Real.exp Cw * ω y * ‖ξ‖) :=
              setLIntegral_mono measurable_const fun s hs => ENNReal.ofReal_le_ofReal (by
                have hs' : y + s • ((ξ, 0) : Phase d) = y + ((s • ξ, 0) : Phase d) := by
                  simp only [Prod.smul_mk, smul_zero]
                rw [hs', norm_inl_zero]
                have hsξ : ‖s • ξ‖ ≤ 1 := by
                  rw [norm_smul, Real.norm_of_nonneg hs.1]
                  nlinarith [hs.2, norm_nonneg ξ]
                have h1 := hcomp y (s • ξ) hsξ
                calc Cp * ω (y + ((s • ξ, 0) : Phase d)) * ‖ξ‖
                    ≤ Cp * (Real.exp Cw * ω y) * ‖ξ‖ :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hCp) (norm_nonneg _)
                  _ = Cp * Real.exp Cw * ω y * ‖ξ‖ := by ring)
          _ = ENNReal.ofReal (Cp * Real.exp Cw * ω y * ‖ξ‖) := by
              rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
      exact (ENNReal.ofReal_le_ofReal_iff hnn).1 (hy.trans hI)
    have hall : ∀ y : Phase d, ‖p (y + ((ξ, 0) : Phase d)) - p y‖ ≤ Cp * Real.exp Cw * ω y * ‖ξ‖ := by
      have hcl : IsClosed {y : Phase d | ‖p (y + ((ξ, 0) : Phase d)) - p y‖ ≤
          Cp * Real.exp Cw * ω y * ‖ξ‖} :=
        isClosed_le ((hpc.comp (continuous_id.add continuous_const)).sub hpc).norm
          (((continuous_const.mul hωc).mul continuous_const))
      have hop : IsOpen {y : Phase d | ¬ ‖p (y + ((ξ, 0) : Phase d)) - p y‖ ≤
          Cp * Real.exp Cw * ω y * ‖ξ‖} := hcl.isOpen_compl
      have hnull : volume {y : Phase d | ¬ ‖p (y + ((ξ, 0) : Phase d)) - p y‖ ≤
          Cp * Real.exp Cw * ω y * ‖ξ‖} = 0 := ae_iff.1 hae
      have hempty := (hop.measure_eq_zero_iff volume).1 hnull
      intro y
      by_contra hy
      have hmem : y ∈ {y : Phase d | ¬ ‖p (y + ((ξ, 0) : Phase d)) - p y‖ ≤
          Cp * Real.exp Cw * ω y * ‖ξ‖} := hy
      rw [hempty] at hmem
      exact hmem
    have hpt : ∀ v : Pos d, ‖p (x', v) - p (x, v)‖ ≤ Cp * Real.exp Cw * ‖ξ‖ * ω (x, v) := fun v => by
      have h1 := hall (x, v)
      have e : ((x, v) + ((ξ, 0) : Phase d)) = (x', v) := by
        simp only [Prod.mk_add_mk, add_zero, hξdef]
        rw [add_sub_cancel]
      rw [e] at h1
      calc ‖p (x', v) - p (x, v)‖ ≤ Cp * Real.exp Cw * ω (x, v) * ‖ξ‖ := h1
        _ = Cp * Real.exp Cw * ‖ξ‖ * ω (x, v) := by ring
    have hdiff : (∫ v, p (x', v)) - ∫ v, p (x, v) = ∫ v, (p (x', v) - p (x, v)) :=
      (integral_sub (hpi x') (hpi x)).symm
    calc ‖(∫ v, p (x, v)) - ∫ v, p (x', v)‖ = ‖∫ v, (p (x', v) - p (x, v))‖ := by
          rw [← hdiff, norm_sub_rev]
      _ ≤ ∫ v, Cp * Real.exp Cw * ‖ξ‖ * ω (x, v) :=
          norm_integral_le_of_norm_le ((hωi x).const_mul _) (Filter.Eventually.of_forall hpt)
      _ = Cp * Real.exp Cw * ‖ξ‖ * ∫ v, ω (x, v) := integral_const_mul _ _
      _ ≤ Cp * Real.exp Cw * ‖ξ‖ * Mw :=
          mul_le_mul_of_nonneg_left (hωint x) (mul_nonneg (mul_nonneg hCp he0.le) (norm_nonneg _))
      _ ≤ Cp * Mw * (2 + Real.exp Cw) * ‖x - x'‖ := by
          rw [← hξn]
          nlinarith [mul_nonneg hc0 (norm_nonneg ξ)]

theorem g8_p0_lipschitz {a₀ : Phase d → ℝ} {C₀ : ℝ} {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ)
    (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b ∈ Ioc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) T, ∀ x x' : Pos d,
      |(∫ v, f u (x, v)) - ∫ v, f u (x', v)| ≤ L * ‖x - x'‖ ∧
      ‖(∫ v, f u (x, v) • KineticRiesz.Impl.LaneB.Vacuum.regScore ψ b (aAt a₀ Zf u) (f u) (x, v)) -
        ∫ v, f u (x', v) • KineticRiesz.Impl.LaneB.Vacuum.regScore ψ b (aAt a₀ Zf u) (f u) (x', v)‖ ≤
        L * ‖x - x'‖ := by
  obtain ⟨Cs0, hS⟩ := KineticRiesz.Impl.LaneB.Vacuum.scorebounds hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hψ
  obtain ⟨Cf0, hCf⟩ := hsol.weighted
  obtain ⟨Cw, hCw⟩ := KineticRiesz.LaneA.weight_local_comparison hw
  obtain ⟨M, hM, hMb⟩ := KineticRiesz.LaneA.lintegral_shear_le hd hw
  set Cs := max Cs0 0 with hCsdef
  set Cf := max Cf0 0 with hCfdef
  have hCs : 0 ≤ Cs := le_max_right _ _
  have hCf0 : 0 ≤ Cf := le_max_right _ _
  set Mw : ℝ := M.toReal with hMwdef
  have hMw0 : 0 ≤ Mw := ENNReal.toReal_nonneg
  set Lc : ℝ := Mw * (2 + Real.exp Cw) with hLc
  have hLc0 : 0 ≤ Lc := by positivity
  refine ⟨(Cf + Cs) * Lc, by positivity, fun b hb u hu x x' => ?_⟩
  have hωc : Continuous (shearWeight w u) := by
    unfold shearWeight; exact hw.2.1.continuous.comp (by fun_prop)
  have hω0 : ∀ z, 0 ≤ shearWeight w u z := fun z => (hw.1 _).le
  have hcomp : ∀ (y : Phase d) (v : Pos d), ‖v‖ ≤ 1 →
      shearWeight w u (y + (v, 0)) ≤ Real.exp Cw * shearWeight w u y :=
    fun y v hv => shearWeight_shift_le hCw u y hv
  have hMw : ∀ y : Pos d, ∫⁻ v : Pos d, ENNReal.ofReal (shearWeight w u (y, v)) ≤ ENNReal.ofReal Mw := by
    intro y
    rw [hMwdef, ENNReal.ofReal_toReal hM]
    exact hMb u y
  have hfC1 : ContDiff ℝ 1 (f u) := (hsol.regular u hu).1
  have hnn := hsol.nonneg u hu
  constructor
  · have h := g8_marginal_lip (F := ℝ) hωc hω0 hcomp hMw0 hMw (p := f u) (Cp := Cf) hCf0 hfC1.continuous
      (fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn z)]
        exact ((hCf u hu).1 z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hω0 z)))
      (fun R => hfC1.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
        (isCompact_closedBall 0 R))
      (Filter.Eventually.of_forall fun z => hfC1.differentiable one_ne_zero z)
      (Filter.Eventually.of_forall fun z => ((hCf u hu).2.1 z).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hω0 z))) x x'
    rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    have : Cf * Mw * (2 + Real.exp Cw) = Cf * Lc := by rw [hLc]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
  · have hSu := hS b hb u hu
    simp only at hSu
    obtain ⟨⟨Lb, hLb⟩, -, -, -, hpb, hpd⟩ := hSu
    have hmb := smul_lipschitzOn_balls hfC1 hLb
    have h := g8_marginal_lip (F := Pos d) hωc hω0 hcomp hMw0 hMw
      (p := fun z => f u z • KineticRiesz.Impl.LaneB.Vacuum.regScore ψ b (aAt a₀ Zf u) (f u) z)
      (Cp := Cs) hCs (hfC1.continuous.smul hLb.continuous)
      (fun z => (hpb z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hω0 z)))
      hmb.1 hmb.2
      (by filter_upwards [hpd] with z hz
          exact hz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hω0 z))) x x'
    refine h.trans ?_
    have : Cs * Mw * (2 + Real.exp Cw) = Cs * Lc := by rw [hLc]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)

end KineticRiesz.Impl.LaneAG
