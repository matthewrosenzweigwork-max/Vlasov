module
public import KineticRiesz.Impl.LaneH.GibbsUltra.FillPatternPartner
public import KineticRiesz.Impl.LaneH.GibbsUltra.RoundMixedAxial
public import KineticRiesz.LaneG.FailureAssemblyLaw
public import KineticRiesz.LaneG.FailureAssemblyChain
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.GibbsUltra
open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneH KineticRiesz.LaneG.Scaling KineticRiesz.LaneF
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open KineticRiesz.LaneG (IsCcProbDensity)
open scoped ENNReal
variable {d N k n : ℕ}

theorem sampleLabels_scaleMap {a : ℝ} (hk : k ≤ N)
    (Q : Measure (Config d N)) (σ : Equiv.Perm (Fin N)) :
    ((Q.map (scaleMap a a)).map (fun Z i => Z (σ (Fin.castLE hk i)))) =
      (Q.map (fun Z i => Z (σ (Fin.castLE hk i)))).map (scaleMap a a) := by
  have hM : Measurable (fun (Z : Config d N) (i : Fin k) => Z (σ (Fin.castLE hk i))) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  rw [Measure.map_map hM (measurable_scaleMap a a), Measure.map_map (measurable_scaleMap a a) hM]
  rfl

theorem normalizedLabelPart_scale_le {a : ℝ} (ha : a ≠ 0) {f : Phase d → ℝ}
    (hfm : Measurable f) (hk : k ≤ N) (Q : Measure (Config d N))
    (S : Finset (Equiv.Perm (Fin N))) {C : ℝ≥0∞}
    (h : (↑S.card : ℝ≥0∞)⁻¹ • ∑ σ ∈ S, Q.map (fun Z i => Z (σ (Fin.castLE hk i))) ≤ C • prodLaw f k) :
    (↑S.card : ℝ≥0∞)⁻¹ •
         ∑ σ ∈ S, (Q.map (scaleMap a a)).map (fun Z i => Z (σ (Fin.castLE hk i))) ≤
       C • prodLaw (pushDens (phaseScale d ha ha) f) k := by
  have hm := measurable_scaleMap (d := d) (N := k) a a
  have hsum := Measure.map_finset_sum (s := S)
    (m := fun σ => Q.map (fun Z i => Z (σ (Fin.castLE hk i)))) (hf := hm.aemeasurable)
  have hh := Measure.map_mono h hm
  rw [Measure.map_smul _ hm.aemeasurable,Measure.map_smul _ hm.aemeasurable,hsum,
    prodLaw_map_scaleMap hfm k ha ha] at hh
  simp_rw [sampleLabels_scaleMap] 
  exact hh

theorem scaled_lastCoord (a : ℝ) (x : Pos d) : lastCoord (a • x) = a * lastCoord x := by
  by_cases h : 0 < d
  · rw [lastCoord_eq_fin h,lastCoord_eq_fin h]
    rfl
  · have he : d = 0 := by omega
    subst d
    simp [lastCoord]

theorem filled_pair_split {s a r : ℝ} (hd : 2 ≤ d) (hs : 0 < s) (ha : 0 < a) (hr : 0 < r)
    {f : Phase d → ℝ} (hfc : IsCcProbDensity f)
    (Q : Measure (Config d (2*n))) [IsProbabilityMeasure Q] (hQ : Q ≪ prodLaw f (2*n))
    (hn : 0 < n) (I : Finset (Fin d)) (u : ℝ) {C : ℝ≥0∞}
    (hPartner : ∀ᵐ Z ∂Q, ∀ i : Fin n,
      r ≤ |lastCoord (Z (finProdFinEquiv (0,i))).1 - lastCoord (Z (finProdFinEquiv (1,i))).1|)
    (hGood :
      let k : 2 ≤ 2*n := by omega
      let S := (allPerms (2*n)).filter (fun σ => grpIdx (m := 2) (σ (Fin.castLE k 0)) ≠
        grpIdx (m := 2) (σ (Fin.castLE k 1)))
      (↑S.card : ℝ≥0∞)⁻¹ • ∑ σ ∈ S, Q.map (fun Z i => Z (σ (Fin.castLE k i))) ≤
        C • prodLaw f 2) :
    let f' := pushDens (phaseScale d ha.ne' ha.ne') f
    let P := Q.map (scaleMap a a)
    let H := fillLaw (prodLaw f' (2*n)) (fun Z i => roundX I u (Z i)) (symmLaw P)
    ∃ G J : Measure (Config d 2),
      margLE 2 (by omega : 2 ≤ 2*n) H = G+J ∧ G ≤ C • prodLaw f' 2 ∧
      (∫⁻ Z, ENNReal.ofReal (rieszPotential s ((Z 0).1-(Z 1).1)) ∂J) ≤
        (↑(2*n-1 : ℕ) : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((a*r)^(-s)/s) := by
  classical
  intro f' P H
  let hk : 2 ≤ 2*n := by omega
  let T : Phase d → Phase d := roundX I u
  let p := fun σ : Equiv.Perm (Fin (2*n)) => grpIdx (m := 2) (σ (Fin.castLE hk 0)) ≠
    grpIdx (m := 2) (σ (Fin.castLE hk 1))
  let S := (allPerms (2*n)).filter p
  let B := (allPerms (2*n)).filter fun σ => ¬ p σ
  have hfm := hfc.1.continuous.measurable
  have hfp : IsProbDensity f' := isProbDensity_of_isCcProbDensity (isCcProbDensity_f₀ ha hfc)
  have hT : Measurable T := measurable_roundX I u
  have hm : Measurable (scaleMap (d := d) (N := 2*n) a a) := measurable_scaleMap a a
  have hP : P ≪ prodLaw f' (2*n) := by
    have hh := hQ.map hm
    rw [prodLaw_map_scaleMap hfm _ ha.ne' ha.ne'] at hh
    exact hh
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 ‹_›
  let F := fillLaw (prodLaw f' (2*n)) (fun Z i => T (Z i)) P
  refine ⟨labelPart hk F S,labelPart hk F B,filled_symm_marg_split hk hT hfp P hP p,?_,?_⟩
  · exact good_part_filled_le hk hT hfp P hP S (normalizedLabelPart_scale_le ha.ne' hfm hk Q S hGood)
  · have hr' : 0 < a*r := mul_pos ha hr
    have hPair (σ : Equiv.Perm (Fin (2*n))) (hσ : σ ∈ B) :
       grpIdx (m := 2) (σ (Fin.castLE hk 0)) = grpIdx (m := 2) (σ (Fin.castLE hk 1)) := by
      exact not_ne_iff.mp (Finset.mem_filter.1 hσ).2
    have hSep : ∀ᵐ Z ∂P, ∀ σ ∈ B,
        a*r ≤ |lastCoord (Z (σ (Fin.castLE hk 0))).1 - lastCoord (Z (σ (Fin.castLE hk 1))).1| := by
      let D : Set (Config d (2*n)) := {Z | ∀ σ ∈ B,
        a*r ≤ |lastCoord (Z (σ (Fin.castLE hk 0))).1 - lastCoord (Z (σ (Fin.castLE hk 1))).1|}
      have hD : MeasurableSet D := by
        simp only [D,ofPred_forall]
        refine MeasurableSet.iInter fun σ => MeasurableSet.iInter fun _ : σ ∈ B => measurableSet_le measurable_const ?_
        exact continuous_abs.measurable.comp
          ((measurable_lastCoord.comp (measurable_pi_apply _).fst).sub
           (measurable_lastCoord.comp (measurable_pi_apply _).fst))
      apply (ae_map_iff hm.aemeasurable hD).2
      filter_upwards [hPartner] with Z hZ
      intro σ hσ
      have hdif : σ (Fin.castLE hk (0 : Fin 2)) ≠ σ (Fin.castLE hk (1 : Fin 2)) :=
        fun h => (by decide : (0 : Fin 2) ≠ 1) ((Fin.castLE_injective hk) (σ.injective h))
      have hh := pair_separation_any_group hZ hdif (hPair σ hσ)
      simp only [scaleMap,scaled_lastCoord,← mul_sub,abs_mul,abs_of_pos ha]
      exact mul_le_mul_of_nonneg_left hh ha.le
    have hPart := bad_part_filled_lintegral hfp (by omega : 0 < d) P hP I u hs hr' hk B hSep
    refine hPart.trans ?_
    apply mul_le_mul_of_nonneg_right
    swap
    · exact bot_le
    have hCount := card_samegrp_mul_le (grpIdx (m := 2) (n := n)) 2
      (fun x => (card_fiber_finProdFinEquiv 2 n x).le)
      (Fin.castLE hk (0 : Fin 2)) (Fin.castLE hk (1 : Fin 2))
      (fun h => (by decide : (0 : Fin 2) ≠ 1) (Fin.castLE_injective hk h))
    have hNat : B.card*(2*n-1) ≤ (2*n).factorial := by
      simpa only [B,p,not_ne_iff,Nat.reduceSubDiff,one_mul] using hCount
    have hne : (↑(2*n-1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show 2*n-1 ≠ 0 by omega)
    have hfne : (↑((2*n).factorial) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (2*n)).ne'
    rw [permWeight,Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
    let X : ℝ≥0∞ := ((2*n).factorial : ℕ)
    let Y : ℝ≥0∞ := (2*n-1 : ℕ)
    change X⁻¹ * ↑B.card ≤ Y⁻¹
    have hh : (↑B.card : ℝ≥0∞) * Y ≤ X := by
      dsimp only [X,Y]
      exact_mod_cast hNat
    calc
      _ = X⁻¹ * (↑B.card * Y) * Y⁻¹ := by
        simp only [mul_assoc,ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top _),mul_one,Y]
      _ ≤ X⁻¹ * X * Y⁻¹ := by gcongr
      _ = _ := by rw [ENNReal.inv_mul_cancel hfne (ENNReal.natCast_ne_top _),one_mul]

end KineticRiesz.Impl.LaneH.GibbsUltra
