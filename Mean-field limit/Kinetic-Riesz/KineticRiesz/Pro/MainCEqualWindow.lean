module
public import KineticRiesz.Pro.MainCSameRegular
public import KineticRiesz.Pro.MainCSameForcePower
public import KineticRiesz.Pro.MainCSameMargin
public import KineticRiesz.Impl.LaneC.LemPairProv

/-! Manuscript 1385–1390 and 1471–1553. Adapt the window computation from
MainCThreeWindow.mixed_row (itself based on LemPairRow8) to keep the local
inverse-speed majorant before applying the diagonal force estimate. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.Pro.MainC
open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow
open KineticRiesz.Impl.LaneC.LemPairAux KineticRiesz.Exponents
variable {d : ℕ}

theorem Equal.velocity_majorant (hd : 2 ≤ d) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (a₀ : Phase d → ℝ) (Ca : ℝ)
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ Ca)
    (T : ℝ≥0) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (χ : Pos d → ℝ) (hχ : IsRadialCutoff χ) (ψ : ℝ → ℝ) (hψ : IsScoreCutoff ψ)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) :
  ∃ CF : ℝ≥0, ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ {α : ℝ} {N : ℕ} {R r h b lam E u₀ t : ℝ} {LR : ℝ≥0}
    {cutoff : Bool} {P : Phase d × Phase d → ℝ → Phase d × Phase d},
    1 + s ≤ α → 2 ≤ N → 0 < r → r ≤ 1 / 2 → 0 < h → h ≤ 1 → 0 ≤ u₀ → u₀ ≤ t →
    t - u₀ ≤ h → t ≤ T → 0 < lam → lam ≤ b → b ≤ 1 → LipschitzWith LR (KR K χ R) →
    ((CF : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * h ^ 2 ≤ 1 / 32 →
    (∀ y, ‖((N : ℝ) - 1)⁻¹ • KR K χ R y‖ ≤ E) → E * h ≤ lam →
    IsPairPath K χ f N R u₀ t P →
    SameMajorized (fun ζ => ‖pairBVelDeriv K χ ψ f (aAt a₀ Z) r b lam h u₀ t cutoff P ζ‖ₑ)
      P u₀ t r α (fun w => (aAt a₀ Z t w + b)⁻¹) B := by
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
  obtain ⟨La, hLa⟩ := ha₀.1
  have hCK := kernelBounds_nonneg hd hK
  obtain ⟨M, hM0, hdχ, hMχ, h2χ⟩ := chi_data hχ
  obtain ⟨Lc0, hLc0, hKrb⟩ := kr_bounds hd hs0 hKreg hK hχ
  have hKm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hKreg.continuousOn
  set mm : ℝ := max 1 (CF : ℝ) with hmm'
  set Kc : ℝ := La * Real.exp (mm * T) * Real.exp (mm * T) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set CS' : ℝ := max CS 0 with hCS'
  have hCS0 : 0 ≤ CS' := le_max_right _ _
  set C' : ℝ := max CL 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  set Kc0 : ℝ := CK * 2 ^ (1 + s) with hKc0'
  have hKc00 : 0 ≤ Kc0 := by positivity
  set k : ℝ := 1 + Kc with hk'
  have hk0 : 0 ≤ k := by positivity
  set La0 : ℝ := (La' : ℝ) with hLa0'
  have hLa0 : 0 ≤ La0 := La'.2
  refine ⟨CF, ENNReal.ofReal (sameConstant CS' C' Kc0 M Lc0 La0 k), ENNReal.ofReal_ne_top, ?_⟩
  intro α N R r h b lam E u₀ t LR cutoff P hsα hN hr hr12 hh hh1 hu₀ hut hth htT hlam hlb hb1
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
  obtain ⟨hKmax, hLr⟩ := hKrb r hr hr12
  have hKr0 : ∀ y, 2 * r < ‖y‖ → Kr K χ r y = 0 := Kr_eq_zero_of_far hχ hr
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
  exact deriv_majorant hP hF' hKR hN hth hsmall hut hh hh1 hr hr1 hχ hM0 hdχ hMχ h2χ
    hKr0 hKmax hLr hKc00 hLc0 hCS0 hC'0 hLa0 hb hb1 hlam ha0 haL hS hSl hint hk0
    (fun z => (haA t z).2) hcomp hs0 hsα

#print axioms Equal.velocity_majorant
end KineticRiesz.Pro.MainC
