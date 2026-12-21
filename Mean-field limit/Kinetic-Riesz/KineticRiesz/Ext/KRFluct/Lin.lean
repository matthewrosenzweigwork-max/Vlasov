module
public import KineticRiesz.Ext.KRFluct.Impulse
public import KineticRiesz.Ext.KRFluct.Mean
public import KineticRiesz.Ext.KRFluct.Projection
public import KineticRiesz.Ext.KRIBP.Particle

/-! Linearization for one terminal observable on the actual trajectories. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set SchwartzMap BesselPotentialSpace
open KineticRiesz.Impl.LaneE.Criterion (isProbabilityMeasure_densMeas_sol measurable_kernel)
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
theorem linearization_eq (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    {t : Icc (0:ℝ) T} {g : Phase d → ℝ} {G : Icc (0:ℝ) t → Phase d → ℝ}
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hG : BackwardSolves K T (fun t => f t) Zf t g G)
    (hN : 2 ≤ N) {Z : Config d N} (hS : SurvivesUniquelyOn (newtonField K) T Z) :
    initFluct (f t) N g (particlePath (newtonField K) T Z t) -
      initFluct f₀ N (G ⟨0,le_rfl,t.2.1⟩) Z =
        ∫ a in (0:ℝ)..t, residual (centeredForce K (f a) (G (clampSub t a))) (hS.choose a) := by
  let u := hS.choose
  have h0 : u 0 = Z := hS.choose_spec.1.1
  have hpt : particlePath (newtonField K) T Z t = u t := by
    rw [particlePath, dite_eq_left hS]
  let V (i : Fin N) (a : ℝ) := fderiv ℝ (G (clampSub t a)) (u a i)
      (0,discrepancy K (f a) (u a) i) - linSource K (f a) (G (clampSub t a)) (u a i)
  let M := sourceMean K f t G
  have hch := particle_chain hd hK2 hs hKb hr hw hf hT hsol hZ t g G hG hS
  obtain ⟨hMi, hmean⟩ := mean_identity hd hK2 hs hKb hr hw hf hT hsol hZ hg hgc hG
  have hVi (i : Fin N) : IntervalIntegrable (V i) volume 0 t := (hch i).1
  have hV (i : Fin N) : g (u t i) - G ⟨0,le_rfl,t.2.1⟩ (u 0 i) = ∫ a in (0:ℝ)..t, V i a :=
    (hch i).2
  obtain ⟨D,hD⟩ := hG.2.1
  have hR : (∫ a in (0:ℝ)..t, residual (centeredForce K (f a) (G (clampSub t a))) (hS.choose a)) =
      ∫ a in (0:ℝ)..t, (Real.sqrt N)⁻¹ * ∑ i, (V i a + M a) := by
    apply intervalIntegral.integral_congr
    intro a ha
    rw [uIcc_of_le t.2.1] at ha
    exact residual_formula hd hK2 hs hKb hr hw hf hsol hZ ⟨a,ha.1,ha.2.trans t.2.2⟩
      _ (hG.1 (clampSub t a)) (hD _) hN (u a)
  rw [hR, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    (fun i _ => (hVi i).add hMi), hpt]
  unfold initFluct
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_add (hVi i) hMi, ← hV, h0, hmean]
  ring
theorem linearization (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {Q : (N : ℕ) → Measure (Config d N)} [∀ N, IsProbabilityMeasure (Q N)]
    (hQ : ContiguousTo Q (prodLaw f₀))
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    {q : ℝ} (hq : (d:ℝ) < q)
    (hsurv : Tendsto (fun N => Q N {Z | ¬ SurvivesOn (newtonField K) T Z}) atTop (𝓝 0))
    (t : Icc (0:ℝ) T) (g : Phase d → ℝ) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (hgc : HasCompactSupport g)
    (G : Icc (0:ℝ) t → Phase d → ℝ)
    (hG : BackwardSolves K T (fun t => f t) Zf t g G) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N => Q N {Z | ε ≤ |pairing
      ((zeta hq hf hsol N Z t : Hq d q) : 𝓢'(PhaseE d, ℂ))
        (realTest g hg hgc) - initFluct f₀ N (G ⟨0,le_rfl,t.2.1⟩) Z|}) atTop (𝓝 0) := by
  classical
  have hlim := impulse_transfer hd hK2 hs hKb hr hw hf hT0 hT hQ hsol hZ hG
    (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  have h := hsurv.add hlim
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro Z hZ'
  by_cases hS : SurvivesOn (newtonField K) T Z
  swap
  · exact Or.inl hS
  right
  have hU : SurvivesUniquelyOn (newtonField K) T Z :=
    (Impl.LaneE.Criterion.survivesUniquelyOn_iff ((N:ℝ)-1)⁻¹ hK2 hKb hs T Z).mpr hS
  simp only [mem_ofPred_eq] at hZ' ⊢
  rw [emp_survive hq hf hsol hU, linearization_eq hd hK2 hs hKb hr hw hf hT
    hsol hZ hg.continuous hgc hG hN hU, intervalIntegral.integral_of_le t.2.1,
    ← Real.norm_eq_abs] at hZ'
  refine (ENNReal.ofReal_le_ofReal hZ').trans ?_
  rw [ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hs' : Ioc (0:ℝ) t ⊆ Icc (0:ℝ) T := Ioc_subset_Icc_self.trans
    (Icc_subset_Icc_right t.2.2)
  refine le_trans ?_ (lintegral_mono_set hs')
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
  have hc : (clampT T a : ℝ) = a := congrArg Subtype.val (projIcc_of_mem T.2 (hs' ha))
  simp only [dite_eq_left (hs' ha), absResidual, particlePath, dite_eq_left hU, hc,
    ← Real.norm_eq_abs, ofReal_norm, le_refl]

#print axioms linearization
end KineticRiesz.Pro.Fluct
