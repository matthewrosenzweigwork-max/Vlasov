module
public import KineticRiesz.Impl.LaneH.SlowUltra.CompactSchedule
public import KineticRiesz.Impl.LaneH.SlowUltra.ProductDichotomy
public import KineticRiesz.Impl.LaneH.SlowUltra.Diagonal
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH KineticRiesz.LaneF
open KineticRiesz.LaneG (IsCcProbDensity densLaw)
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.LaneG.Scaling InformationTheory
open KineticRiesz.Impl.LaneH.GibbsUltra
open KineticRiesz.Impl.LaneD
open scoped ENNReal NNReal ContDiff
variable {d : ℕ}

/-- The entire compact-data conclusion on the lifespan range. The data and test
are chosen before the divergent budget; a separate column is kept for each
accuracy, and only the final diagonal depends on the budget. -/
theorem th_slow_part1_of_lifespan {hd : 2 ≤ d} {s : ℝ} (hs : 0 < s) (hsd : s < d)
    (h3 : 3 ≤ d) (hlife : EqLifeRange d s)
    {hcase : EqRange d s ∨ (3 ≤ d ∧ EqLifeRange d s)} :
    th_slow_part1_stmt d hd s hs hsd hcase := by
  classical
  obtain ⟨P⟩ := preparedCompact_exists hd hs hsd
  by_cases hPOC : ∀ (f : Phase d → ℝ) (F : ℝ → Phase d → ℝ),
      IsProbDensity f → ContDiff ℝ ∞ f → HasCompactSupport f → IsUniqueSmoothSol s f 0 P.T F →
      Tendsto (productMeanAt s P.hT.le (fun z => P.φ z.1) f) atTop (𝓝 (∫ z, P.φ z.1 * F P.T z))
  swap
  · push Not at hPOC
    obtain ⟨f,F,hf,hfS,hfK,hF,hbad⟩ := hPOC
    exact compact_product_failure_at hs hsd P.hT hf hfS hfK hF P.hφs P.hφK P.hφ01 hbad
  let a := (1*P.T^2)^(-1/(s+2))
  have ha : 0 < a := scale_pos (s := s) (lam := 1) one_pos P.hT
  have hr : P.T^2*a^(s+2) = 1 := by
    simpa only [a,one_mul] using (scale_rel (s := s) (lam := 1) hs.le one_pos P.hT)
  let D := phaseScale d ha.ne' (mul_pos ha P.hT).ne'
  let g := pushDens D P.f
  let F := fun t => pushDens D (P.F (P.T*t))
  let φ' : Pos d → ℝ := fun x => P.φ (a⁻¹ • x)
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
  have hfcc : IsCcProbDensity P.f := ⟨P.hfC,P.hfK,P.hf.1,P.hf.2.2⟩
  have hgcc : IsCcProbDensity g := isCcProbDensity_pushDens D hfcc
  have hg := isProbDensity_of_isCcProbDensity hgcc
  have hfin := vlasovEnergyFinite_of_cc (Or.inl ⟨hs,hsd⟩) hg hgcc.1.continuous hgcc.2.1
  have hF : IsUniqueSmoothSol s g 0 1 F := unique_of_compact_sol hs hsd zero_le_one hg hgcc.1
      hgcc.2.1 (unit_time_smoothSol hs hsd P.hT ha hr P.hF.1)
  have hφS : ContDiff ℝ ∞ φ' := P.hφs.comp (contDiff_const_smul _)
  have hφK : HasCompactSupport φ' := P.hφK.comp_smul (inv_ne_zero ha.ne')
  have hφ01 (x : Pos d) : 0 ≤ φ' x ∧ φ' x ≤ 1 := P.hφ01 _
  have hFT := smooth_slice_probability (Or.inl ⟨hs,hsd⟩) P.hf P.hT le_rfl P.hT.le P.hF.1
    P.T ⟨P.hT.le,le_rfl⟩
  have hFsm := (SpatialDecay.contDiff_slice ⟨P.hT.le,le_rfl⟩ P.hF.1.smooth).continuous.measurable
  have hDA (z : Phase d) : P.φ (D.symm z).1 = φ' z.1 := by
    rw [show D.symm z = (a⁻¹ • z.1,(a*P.T)⁻¹ • z.2) from phaseScale_symm_two _ _ _]
  let m := ∫ z, φ' z.1 * F 1 z
  have hE : m = ∫ z, P.φ z.1 * P.F P.T z := by
    have ht := continuum_test_pushDens D hFsm hFT.1 (φ := fun z => P.φ z.1)
    simpa only [m,hDA,F,mul_one] using ht
  let Δ := (m - 1/2)/2
  have hΔ : 0 < Δ := by dsimp [Δ]; rw [hE]; linarith [P.hGap]
  refine ⟨g,F,(fun z => φ' z.1),hgcc.1,hgcc.2.1,hg,hF,hφS.comp contDiff_fst,
    fun z => hφ01 z.1,⟨φ',hφS,hφK,rfl⟩,?_⟩
  intro b hb
  let θ : ℕ → ℝ := fun j => 1 / (↑(j+1) : ℝ)
  have hθ (j : ℕ) : 0 < θ j := by dsimp [θ]; positivity
  have hθe (j : ℕ) : ENNReal.ofReal (θ j) = 1 / (↑(j+1) : ℝ≥0∞) := by
    dsimp only [θ]
    rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_one,ENNReal.ofReal_natCast]
  let Good := fun (j N : ℕ) (C : ℝ) (q : Config d N → ℝ) =>
    IsSmoothSymCompactLaw q ∧
      (∀ i, (densLaw q).map (fun Z => Z i) = densMeas g) ∧
      (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-vlasovEnergy s g| ∂(densLaw q)) ≤
        ENNReal.ofReal (θ j) ∧
      (∀ hN : 0 < N, (∫ Z, φ' (phaseAtOne s Z ⟨0,hN⟩).1 ∂densLaw q) ≤ 1/2 + Δ) ∧
      (∀ k ≤ j+1, ∀ hk : k ≤ N, klDiv (margLE k hk (densLaw q)) (prodLaw g k) ≤
        ENNReal.ofReal (θ j)) ∧
      klDiv (densLaw q) (prodLaw g N) ≤ ENNReal.ofReal ((N:ℝ)*C)
  have H (j : ℕ) : ∃ C, ∀ᶠ N in atTop, ∃ q, Good j N C q :=
    P.small_stages h3 hs hsd hlife hPOC ha hr (j+1) (hθ j) hΔ
  choose C hC using H
  let Q : (j N : ℕ) → Config d N → ℝ := fun j N =>
    if h : ∃ q, Good j N (C j) q then h.choose else prodDensity g
  have hGood (j N : ℕ) (h : ∃ q, Good j N (C j) q) : Good j N (C j) (Q j N) := by
    have ht := h.choose_spec
    dsimp only [Q]
    rw [dite_eq_left h]
    exact ht
  have hSmooth (j N : ℕ) : IsSmoothSymCompactLaw (Q j N) := by
    by_cases h : ∃ q, Good j N (C j) q
    · exact (hGood j N h).1
    · dsimp only [Q]
      rw [dite_eq_right h]
      exact product_isSmoothSymCompactLaw hg hgcc.1 hgcc.2.1 N
  have hMarg (j N : ℕ) (i : Fin N) :
      (fLaw Q j N).map (fun Z => Z i) = densMeas g := by
    by_cases h : ∃ q, Good j N (C j) q
    · exact (hGood j N h).2.1 i
    · change (densLaw (Q j N)).map _ = _
      dsimp only [Q]
      rw [dite_eq_right h]
      rw [show (prodDensity g : Config d N → ℝ) = prodDens g N from rfl,
        densLaw_prodDens hg.1 hgcc.1.continuous.measurable]
      exact prodLaw_map_eval hg i
  let more := fun j N => ∀ hN : 0 < N,
      (∫ Z, φ' (phaseAtOne s Z ⟨0,hN⟩).1 ∂(fLaw Q j N)) ≤ 1/2+Δ
  have hSchedule : ApproxSchedule d s g Q more := by
    refine ⟨hSmooth,fun j N => ae_iff.1
      (ae_noCollision_densLaw (by omega : 1 ≤ d) (Q j N)),
      fun j N => actual_phaseAtOne_measurable hd hs (Q := Q j) N,
      fun j => ⟨C j,(hC j).mono (fun N h => (hGood j N h).2.2.2.2.2)⟩,?_,?_,?_⟩
    · intro j
      refine (hC j).mono fun N h k _ hk n hkn => ?_
      subst N
      rw [← margLE_add_eq_marg,← hθe]
      exact (hGood j _ h).2.2.2.2.1 k hk _
    · intro j
      refine (hC j).mono fun N h => ?_
      rw [← hθe]
      exact (hGood j N h).2.2.1
    · exact fun j => (hC j).mono (fun N h => (hGood j N h).2.2.2.1)
  obtain ⟨J,hJ,hQs,hEnt,hEn,hB,hMeas,hTest⟩ := choose_budget_diagonal hSchedule hfin hb
  refine ⟨fun N => Q (J N) N,hQs,⟨fun n => marg_one_eq_prodLaw (hMarg (J (1+n)) (1+n) _),hEnt⟩,
    hEn,hB,hMeas,Δ,hΔ,?_⟩
  refine ((hTest.and (eventually_gt_atTop 0)).mono fun N hN => ?_).frequently
  refine ⟨hN.2,?_⟩
  have he : m = 1/2+2*Δ := by dsimp only [Δ]; ring
  let A := ∫ Z, φ' (phaseAtOne s Z ⟨0,hN.2⟩).1 ∂(fLaw Q (J N) N)
  have hh : A ≤ 1/2+Δ := hN.1 hN.2
  have habs := neg_le_abs (A - m)
  rw [neg_sub] at habs
  exact (show Δ ≤ m-A by linarith only [he,hh]).trans habs

end KineticRiesz.Impl.LaneH.SlowUltra
