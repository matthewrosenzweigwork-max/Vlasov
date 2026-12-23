module

public import KineticRiesz.Impl.LaneC.LemPairRow8Win
public import KineticRiesz.Impl.LaneC.LemPairJoint
public import KineticRiesz.Impl.LaneC.LemPairProv
public import KineticRiesz.Impl.LaneB.ScoreLocalLip

/-!
# lem:pair, row 8 (PRD-14): `Row8Window` from the standing hypotheses

Consumer: `lem_pair` (via `lem_pair_of_row8`).
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal ContDiff

namespace KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz KineticRiesz.Exponents KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow

variable {d : ℕ}

/-- Kernel scale bounds for `K_r` (l.1205-1210). -/
theorem kr_bounds (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ} (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (hK : KernelBounds s CK K) (hχ : IsRadialCutoff χ) :
    ∃ Lc0 : ℝ, 0 ≤ Lc0 ∧ ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      (∀ y, ‖Kr K χ r y‖ ≤ CK * 2 ^ (1 + s) * r ^ (-(1 + s))) ∧
      ∀ y y', ‖Kr K χ r y' - Kr K χ r y‖ ≤ Lc0 * r ^ (-(2 + s)) * ‖y' - y‖ := by
  obtain ⟨Lc0, hLc0, hLip⟩ := lipschitz_Kr hd hs0 hKreg hK hχ
  have hCK := kernelBounds_nonneg hd hK
  refine ⟨Lc0, hLc0, fun r hr hr1 => ⟨fun y => ?_, fun y y' => ?_⟩⟩
  · refine (Kr_norm_le hd hs0 hK hχ hr hr1 y).trans ?_
    have h0 : 0 ≤ CK * 2 ^ (1 + s) * r ^ (-(1 + s)) := by positivity
    by_cases hy : y ∈ closedBall (0 : Pos d) (2 * r)
    · rw [indicator_of_mem hy, Pi.one_apply, mul_one]
    · rw [indicator_of_notMem hy, mul_zero]; exact h0
  · have := (hLip r hr hr1).dist_le_mul y' y
    rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at this

/-- The moment inputs (scorebounds, clause 3, with `j = p` and `j = 2p`) as functions of `p`. -/
theorem row8_moments (hd : 2 ≤ d) {K : Pos d → Pos d} {s : ℝ} (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) {CK : ℝ} (hK : KernelBounds s CK K) (hrange : EqRange d s)
    {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ Ca)
    {T : ℝ≥0} (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hf : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) (p : ℝ) :
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧ (1 < p → p < 2 → ∀ b ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T,
      ∫⁻ z, ENNReal.ofReal ((aAt a₀ Z t z + b)⁻¹ ^ p) ∂(densAt f t) ≤ ENNReal.ofReal C1 ∧
      ∫⁻ z, ENNReal.ofReal ((aAt a₀ Z t z + b)⁻¹ ^ (2 * p)) ∂(densAt f t) ≤
        ENNReal.ofReal (C2 * b ^ (-(max (2 * p - 5 / 2) 0)))) := by
  by_cases hp : 0 ≤ p
  · obtain ⟨A1, hA1⟩ := KineticRiesz.Impl.LaneB.Vacuum.scorebounds_moment hd hKreg hs0 hK hrange
      hw hf₀ ha₀ hT hf hZ p hp
    obtain ⟨A2, hA2⟩ := KineticRiesz.Impl.LaneB.Vacuum.scorebounds_moment hd hKreg hs0 hK hrange
      hw hf₀ ha₀ hT hf hZ (2 * p) (by positivity)
    refine ⟨max A1 0, max A2 0, le_max_right _ _, le_max_right _ _,
      fun hp1 hp2 b hb t ht => ⟨?_, ?_⟩⟩
    · have h1 := hA1 b hb t ht
      have hmx : max (p - 5 / 2) 0 = 0 := max_eq_right (by linarith)
      rw [hmx, neg_zero, Real.rpow_zero, mul_one] at h1
      exact h1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · have h2 := hA2 b hb t ht
      have hb0 : 0 ≤ b ^ (-(max (2 * p - 5 / 2) 0)) := Real.rpow_nonneg hb.1.le _
      exact h2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hb0))
  · exact ⟨0, 0, le_rfl, le_rfl, fun hp1 => absurd (by linarith) hp⟩

theorem aAt_projIcc {a₀ : Phase d → ℝ} {T : ℝ≥0}
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d} (u : ℝ) :
    aAt a₀ Z (projIcc 0 (T : ℝ) T.2 u : ℝ) = aAt a₀ Z u := by
  funext z
  exact congrArg (fun c => a₀ (Z ⟨0, left_mem_Icc.2 T.2⟩ c z)) (projIcc_val T.2 (projIcc 0 (T : ℝ) T.2 u))

/-- Row 8 of lem:pair (PRD-14): eq:Bp, the a.e. differentiability in the endpoint velocities,
and the second-range score-only bound, on every admissible window. -/
theorem row8 (hd : 2 ≤ d) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (a₀ : Phase d → ℝ) (Ca : ℝ)
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ Ca)
    (T : ℝ≥0) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (χ : Pos d → ℝ) (hχ : IsRadialCutoff χ) (ψ : ℝ → ℝ) (hψ : IsScoreCutoff ψ)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) :
    Row8Window K χ ψ f a₀ T Z s := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨CF, hCF⟩ := KineticRiesz.Impl.LaneA.ForceC1.forceC1 hd hKreg hs0 hK hrange hw hf
  have hFL : ∀ u ∈ Icc (0 : ℝ) T, LipschitzWith CF (vlasovForce K (f u)) := fun u hu =>
    lipschitzWith_of_nnnorm_fderiv_le ((hCF u hu).1.differentiable one_ne_zero) fun x => by
      rw [← NNReal.coe_le_coe, coe_nnnorm]; exact ((hCF u hu).2.1 x).2
  have hFB : ∀ u ∈ Icc (0 : ℝ) T, ∀ x, ‖vlasovForce K (f u) x‖ ≤ CF := fun u hu x =>
    ((hCF u hu).2.1 x).1
  obtain ⟨Cg, La', hG⟩ :=
    KineticRiesz.Impl.LaneB.Vacuum.glaeser hd hKreg hs0 hK hrange hw hf₀ ha₀ hT hf hZ
  obtain ⟨CS, hSB⟩ :=
    KineticRiesz.Impl.LaneB.Vacuum.scorebounds hd hKreg hs0 hK hrange hw hf₀ ha₀ hT hf hZ hψ
  obtain ⟨CL, hCL⟩ :=
    KineticRiesz.Impl.LaneB.Vacuum.regScore_local_lip hd hKreg hs0 hK hrange hw hf₀ ha₀ hT hf hZ hψ
  choose Cm1 Cm2 hCm1 hCm2 hCm using
    row8_moments hd hs0 hKreg hK hrange hw hf₀ ha₀ hT hf hZ
  obtain ⟨Cenv, Menv, hCenv, hMenv, hEnv⟩ := KineticRiesz.Impl.LaneB.Vacuum.envelope_L1_Linfty hw
  obtain ⟨Cw0, hW⟩ := hf.weighted
  obtain ⟨La, hLa⟩ := ha₀.1
  have hCK := kernelBounds_nonneg hd hK
  obtain ⟨M, hM0, hdχ, hMχ, h2χ⟩ := chi_data hχ
  obtain ⟨Lc0, hLc0, hKrb⟩ := kr_bounds hd hs0 hKreg hK hχ
  have hKm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hKreg.continuousOn
  set Pbar : ℝ := 2 * ((CF : ℝ) + 1) with hPbar
  obtain ⟨m, hmm, hmi, hmM, hmI, hmEnv⟩ := hEnv Pbar (by positivity)
  set mm : ℝ := max 1 (CF : ℝ) with hmm'
  set Kc : ℝ := La * Real.exp (mm * T) * Real.exp (mm * T) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set CS' : ℝ := max CS 0 with hCS'
  have hCS0 : 0 ≤ CS' := le_max_right _ _
  set C' : ℝ := max CL 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  set Cw : ℝ := max (max Cw0 Cg) 0 with hCw
  have hCw0 : 0 ≤ Cw := le_max_right _ _
  set M1 : ℝ := Cenv * (1 + Pbar) ^ d with hM1
  have hM10 : 0 ≤ M1 := by positivity
  set Kc0 : ℝ := CK * 2 ^ (1 + s) with hKc0'
  have hKc00 : 0 ≤ Kc0 := by positivity
  set k : ℝ := 1 + Kc with hk'
  have hk0 : 0 ≤ k := by positivity
  set La0 : ℝ := (La' : ℝ) with hLa0'
  have hLa0 : 0 ≤ La0 := La'.2
  set Bp : ℝ → ℝ := fun p =>
    ((18 ^ (p - 1) * Cw * occQ d (lpA d hd1) (p - 1) Menv M1 * (3 / 2) ^ d * Cm1 p) ^
        (1 / p) * (4 * (CS' + C') * Lc0 * k) +
      (18 ^ (p - 1) * Cw * occQ d (lpA d hd1) (p - 1) Menv M1 * (3 / 2) ^ d * Cm2 p) ^ (1 / p) *
        ((2 * C' * Kc0 + 2 * max (4 * M) 2 * CS' * Kc0 * La0) * k ^ 2) +
      (Cw * occQ d (lpA d hd1) p Menv M1 * (3 / 2) ^ d * Cm1 p) ^ (1 / p) *
        (4 * max (4 * M) 2 * CS' * Kc0 * k + 2)) with hBp
  set Sc : ℝ → ℝ := fun p =>
    (18 ^ (p - 1) * Cw * occQ d (lpA d hd1) (p - 1) Menv M1 * (3 / 2) ^ d * Cm2 p) ^
        (1 / p) * (2 * Kc0 * C' * k ^ 2) with hSc
  unfold Row8Window
  refine ⟨CF, fun p => max (Bp p) (Sc p), ?_⟩
  intro e N R r h b lam E u₀ t LR cutoff P hsα hN hr hr12 hrh hh hh1 hu₀ hut hth htT hlam hlb hb1
    hKR hsmall hE hEh hP
  have hr1 : r ≤ 1 := by linarith
  have ht : t ∈ Icc (0 : ℝ) T := ⟨hu₀.trans hut, htT⟩
  have hsub : ∀ u ∈ Icc u₀ t, u ∈ Icc (0 : ℝ) T := fun u hu =>
    ⟨hu₀.trans hu.1, hu.2.trans htT⟩
  have hb : 0 < b := hlam.trans_le hlb
  have hbI : b ∈ Ioc (0 : ℝ) 1 := ⟨hb, hb1⟩
  have hF' : ∀ u ∈ Icc u₀ t, LipschitzWith CF (vlasovForce K (f u)) := fun u hu =>
    hFL u (hsub u hu)
  have haA : ∀ u z, aAt a₀ Z u z ∈ Icc (0 : ℝ) 1 := fun u z => by unfold aAt; exact ha₀.2.1 _
  have ha0 : ∀ u ∈ Icc u₀ t, ∀ z, 0 ≤ aAt a₀ Z u z := fun u _ z => (haA u z).1
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE 0)
  have hsα' : 1 + s ≤ alpha d e := by linarith
  obtain ⟨hKmax, hLr⟩ := hKrb r hr hr12
  have hKr0 : ∀ y, 2 * r < ‖y‖ → Kr K χ r y = 0 := Kr_eq_zero_of_far hχ hr
  have hKrc : Continuous (Kr K χ r) := Kr_continuous hχ hKreg.continuousOn hr
  -- comparability of `σ` along the path (l.1385-1390)
  have hcomp0 : ∀ zz, ∀ u ∈ Icc u₀ t, |aAt a₀ Z u (P zz u).1 - aAt a₀ Z t zz.1| ≤ Kc * b := by
    intro zz u hu
    refine (aAt_pairPath_le hZ hFL hLa hP hu₀ ht hE hE0 zz u hu).1.trans ?_
    have htu : t - u ≤ h := by linarith [hu.1]
    have htuT : t - u ≤ T := by linarith [hu.1]
    have hexp : Real.exp (mm * (t - u)) ≤ Real.exp (mm * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htuT (by positivity))
    have hEtu : E * (t - u) ≤ b := (mul_le_mul_of_nonneg_left htu hE0).trans (hEh.trans hlb)
    calc (La : ℝ) * Real.exp (max 1 (CF : ℝ) * T) *
          (E * (t - u) * Real.exp (max 1 (CF : ℝ) * (t - u)))
        ≤ La * Real.exp (mm * T) * (b * Real.exp (mm * T)) := by
          gcongr
      _ = Kc * b := by rw [hKc]; ring
  have hcomp : ∀ ζ, ∀ u ∈ Icc u₀ t,
      (aAt a₀ Z u (P ζ u).1 + b)⁻¹ ≤ k * (aAt a₀ Z t ζ.1 + b)⁻¹ := fun ζ u hu =>
    sigma_comparable (haA t ζ.1).1 (haA u _).1 hb hKc0 (by rw [abs_sub_comm]; exact hcomp0 ζ u hu)
  -- score bounds
  have hS : ∀ u ∈ Icc u₀ t, ∀ z,
      ‖ψ (aAt a₀ Z u z / b) • velScore (f u) z‖ ≤ CS' * (aAt a₀ Z u z + b)⁻¹ := by
    intro u hu z
    have h1 := (hSB b hbI u (hsub u hu)).2.1 z
    simp only [KineticRiesz.Impl.LaneB.Vacuum.regScore,
      KineticRiesz.Impl.LaneB.Vacuum.regSigma] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (inv_nonneg.2 (by linarith [(haA u z).1])))
  have hSl : ∀ u ∈ Icc u₀ t, ∀ z z', ‖z' - z‖ ≤ b →
      ‖ψ (aAt a₀ Z u z' / b) • velScore (f u) z' - ψ (aAt a₀ Z u z / b) • velScore (f u) z‖ ≤
        C' * (aAt a₀ Z u z + b)⁻¹ ^ 2 * ‖z' - z‖ := by
    intro u hu z z' hzz
    have h1 := (hCL b hbI u (hsub u hu) z z' hzz).1
    simp only [KineticRiesz.Impl.LaneB.Vacuum.regScore,
      KineticRiesz.Impl.LaneB.Vacuum.regSigma] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (sq_nonneg _)) (norm_nonneg _))
  have haL : ∀ u ∈ Icc u₀ t, ∀ z z', |aAt a₀ Z u z' - aAt a₀ Z u z| ≤ La0 * ‖z' - z‖ := by
    intro u hu z z'
    have := ((hG u (hsub u hu)).1).dist_le_mul z' z
    rwa [Real.dist_eq, dist_eq_norm] at this
  have haC : ∀ u ∈ Icc u₀ t, Continuous (aAt a₀ Z u) := fun u hu =>
    (hG u (hsub u hu)).1.continuous
  have hRS : ∀ u ∈ Icc u₀ t, Continuous fun z => ψ (aAt a₀ Z u z / b) • velScore (f u) z := by
    intro u hu
    obtain ⟨Lb, hLb⟩ := (hSB b hbI u (hsub u hu)).1
    exact hLb.continuous
  -- a Borel version of the time integrand
  have haJ : Continuous fun p : ℝ × Phase d => aAt a₀ Z p.1 p.2 :=
    hLa.continuous.comp (flowZero_continuous hZ hFL hFB)
  have hvS := velScore_proj_measurable (f_proj_continuous hf₀ hf hZ hFL hFB hKm)
    fun t ht => ((hf.regular t ht).1.differentiable one_ne_zero)
  have hGm := fun (c : Bool) => pairG_joint_measurable (K := K) (χ := χ) (ψ := ψ) (r := r)
    (b := b) (lam := lam) (c := c) (F := fun u => f (projIcc 0 (T : ℝ) T.2 u))
    hχ hKreg.continuousOn hr hb.le hψ.1.continuousOn haJ
    (fun u z => (haA u z).1) hvS
  have hGe : ∀ (c : Bool), ∀ u ∈ Icc u₀ t, ∀ z₁ z₂,
      pairG K χ ψ r b lam c (f u) (aAt a₀ Z u) z₁ z₂ =
        pairG K χ ψ r b lam c (f (projIcc 0 (T : ℝ) T.2 (u, (z₁, z₂)).1)) (aAt a₀ Z (u, (z₁, z₂)).1)
          (u, (z₁, z₂)).2.1 (u, (z₁, z₂)).2.2 := by
    intro c u hu z₁ z₂
    have e : (projIcc 0 (T : ℝ) T.2 u : ℝ) = u :=
      congrArg Subtype.val (projIcc_of_mem _ (hsub u hu))
    simp only [e]
  have hGbd : ∀ u ∈ Icc u₀ t, ∀ (c : Bool) z₁ z₂,
      |pairG K χ ψ r b lam c (f u) (aAt a₀ Z u) z₁ z₂| ≤
        CK * 2 ^ (1 + s) * r ^ (-(1 + s)) * (CS' * b⁻¹) := fun u hu c z₁ z₂ =>
    pairG_unif_le hd hs0 hK hχ hr hr12 hb hCS0 (fun z => (haA u z).1) (hS u hu) c z₁ z₂
  have hint := pairB_integrand_intervalIntegrable hP hF' hKR hN hut hh hth
    (fun u hu => hGbd u hu cutoff) _ (hGm cutoff) (hGe cutoff)
  have hBc := pairB_continuous hχ hKreg.continuousOn hr hP hF' hKR hN hut haC hRS
    (fun u hu => hGbd u hu cutoff) _ (hGm cutoff) (hGe cutoff) hh hth
  -- measures
  have hμac : (densAt f t).prod (densAt f t) ≪ (volume : Measure (Phase d × Phase d)) := by
    rw [Measure.volume_eq_prod]
    exact (withDensity_absolutelyContinuous _ _).prod (withDensity_absolutelyContinuous _ _)
  have hμ : densAt f t = volume.withDensity fun z => ENNReal.ofReal (f t z) := rfl
  -- weights
  have hwc : Continuous w := hw.2.1.continuous
  have hwtm : Measurable (shearWeight w t) := by
    unfold shearWeight; exact (hwc.comp (by fun_prop)).measurable
  have hgm : Measurable (f t) := (hf.regular t ht).1.continuous.measurable
  have hdrift : ∀ u ∈ Icc u₀ t, ∀ zz : Phase d × Phase d,
      ‖((P zz u).1.2 - (P zz u).2.2) - (zz.1.2 - zz.2.2)‖ ≤ Pbar :=
    pair_drift_bound hP (fun u hu => hFB u (hsub u hu)) hE hh1 hth hEh hlb hb1
  have hgw : ∀ z, ENNReal.ofReal (f t z) ≤ ENNReal.ofReal (Cw * shearWeight w t z) := by
    intro z
    refine ENNReal.ofReal_le_ofReal (((hW t ht).1 z).trans ?_)
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (hw.1 _).le
  -- second-range score family
  set Rf : ℝ → Phase d → Pos d := fun u z =>
    ψ (aAt a₀ Z u z / b) • velScore (f (projIcc 0 (T : ℝ) T.2 u)) z with hRf
  have hRc : Continuous (Function.uncurry Rf) :=
    regScore_joint_continuous hd hs0 hKreg hK hrange hw hf₀ ha₀ hT hψ hf hZ hb
  have hRL : ∀ u, ∃ C₁, LipschitzWith C₁ (Rf u) := by
    intro u
    obtain ⟨Lb, hLb⟩ := (hSB b hbI _ (projIcc 0 (T : ℝ) T.2 u).2).1
    refine ⟨Lb, ?_⟩
    simp only [aAt_projIcc] at hLb
    exact hLb
  have hReq : ∀ u ∈ Icc u₀ t, ∀ z, Rf u z = ψ (aAt a₀ Z u z / b) • velScore (f u) z := by
    intro u hu z
    have e : (projIcc 0 (T : ℝ) T.2 u : ℝ) = u :=
      congrArg Subtype.val (projIcc_of_mem _ (hsub u hu))
    simp only [hRf, e]
  have hFm : ∀ u ∈ Ioc u₀ t, LipschitzWith CF (vlasovForce K (f u)) := fun u hu =>
    hF' u (Ioc_subset_Icc_self hu)
  have hPc := pairPath_continuousOn hFm hKR hN hP
  have hint3 := fun ζ vv => score_integrand_intervalIntegrable (ζ := ζ) (vv := vv) (h := h)
    hut hPc hKrc hRc hReq
  refine ⟨?_, fun p hp => ?_, fun p hp => ⟨?_, ?_⟩⟩
  · -- first range: a.e. differentiability (Rademacher)
    have h1 := ae_differentiableAt_withVel (pairB_withVel_continuous hBc)
      (fun x => pairB_withVel_locallyLipschitz (ζ := ((x.1, 0), (x.2, 0))) hP hF' hKR hN hut hth
        hsmall hh hh1 hχ hM0 hdχ hMχ h2χ hKmax hLr (by positivity) hCS0 hC'0 hLa0 hb hlam ha0
        (fun u _ z => (haA u z).2) haL hS hSl hint) hμac
    exact h1
  · -- eq:Bp
    have hDm := (measurable_fderiv_withVel (pairB_withVel_continuous hBc)).norm.aestronglyMeasurable
      (μ := (densAt f t).prod (densAt f t))
    obtain ⟨hm1, hm2⟩ := hCm p hp.1 hp.2 b hbI t ht
    rw [hμ] at hm1 hm2 hDm ⊢
    have hB := bp_window hd1 hP hF' hKR hN hut hth hsmall hh hh1 hr hr1 hrh hχ hM0 hdχ hMχ h2χ
      hKr0 hKmax hLr hKc00 hLc0 hCS0 hC'0 hLa0 hb hb1 hlam ha0 haL hS hSl hint hk0 (haC t ⟨hut, le_rfl⟩)
      (fun z => (haA t z).2) hcomp hwtm hgm hmm hmi hmM hmI (fun x v v' hv => hmEnv t x v v' hv)
      hdrift hCw0 hgw hMenv hM10 hs0 hsα' hp.1 (by linarith [hp.2]) (hCm1 p) (hCm2 p) hm1 hm2 hDm
    refine hB.trans (ENNReal.ofReal_le_ofReal ?_)
    have hX : 0 ≤ r ^ (((d : ℝ) - 1) / p + 1 - alpha d e) * h ^ (1 / p) *
        (h / r + b ^ (-(max (2 - 5 / (2 * p)) 0))) := by positivity
    refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_right
      (le_max_left (Bp p) (Sc p)) hX) (le_of_eq ?_))
    · simp only [hBp]; ring
    · ring
  · -- second range: a.e. differentiability (node 4)
    exact score_ae_diff hP hF' hKR hN hut hth hsmall hh1 hKrc hb hC'0 ha0 hSl hRc hRL hReq hμac
  · -- second range: `L^p` bound
    have hDm := (scoreDeriv_measurable (h := h) hut hPc hKrc hRc hReq).aestronglyMeasurable
      (μ := (densAt f t).prod (densAt f t))
    obtain ⟨-, hm2⟩ := hCm p hp.1 hp.2 b hbI t ht
    rw [hμ] at hm2 hDm ⊢
    have hB := score_window hd1 hP hF' hKR hN hut hth hsmall hh hh1 hr hr1 hrh hχ hKr0 hKmax
      hKc00 hC'0 hb ha0 hSl hint3 hk0 (haC t ⟨hut, le_rfl⟩) hcomp hwtm hgm hmm hmi hmM hmI
      (fun x v v' hv => hmEnv t x v v' hv) hdrift hCw0 hgw hMenv hM10 hsα' hp.1
      (by linarith [hp.2]) (hCm2 p) hm2 hDm
    refine hB.trans (ENNReal.ofReal_le_ofReal ?_)
    have hX : 0 ≤ r ^ (((d : ℝ) - 1) / p + 1 - alpha d e) * h ^ (1 / p) *
        b ^ (-(max (2 - 5 / (2 * p)) 0)) := by positivity
    refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_right
      (le_max_right (Bp p) (Sc p)) hX) (le_of_eq ?_))
    · simp only [hSc]
    · ring

end KineticRiesz.Impl.LaneC.LemPairAux
