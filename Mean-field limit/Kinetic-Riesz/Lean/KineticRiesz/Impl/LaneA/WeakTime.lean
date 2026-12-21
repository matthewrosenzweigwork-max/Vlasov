module
public import KineticRiesz.Impl.LaneA.WeakTestApprox
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Tactic.Linarith
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Interval ContDiff
namespace KineticRiesz.Impl.LaneA.WeakEnvelope

variable {T : ℝ}

theorem compact_primitive (hT : 0 < T) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioo 0 T) (hz : (∫ t, f t) = 0) :
    ∃ ζ : ℝ → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ Ioo 0 T ∧
      deriv ζ = f := by
  let J := insert (T/2) (tsupport f)
  have hJ : J ⊆ Ioo 0 T := insert_subset (show T/2 ∈ Ioo 0 T from ⟨by linarith,by linarith⟩) hs
  have hcJ : IsCompact J := hc.isCompact.insert _
  have hnJ : J.Nonempty := ⟨T/2,mem_insert _ _⟩
  obtain ⟨x,hx⟩ := hcJ.exists_isLeast hnJ
  obtain ⟨y,hy⟩ := hcJ.exists_isGreatest hnJ
  have hx0 := (hJ hx.1).1
  have hyT := (hJ hy.1).2
  have hfJ (t : ℝ) (ht : f t ≠ 0) : t ∈ J := mem_insert_of_mem _ (subset_tsupport f ht)
  let ζ (t : ℝ) := ∫ r in (0 : ℝ)..t, f r
  have hζ (t : ℝ) : HasDerivAt ζ (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable 0 t)
      (hf.continuous.stronglyMeasurableAtFilter _ _) hf.continuous.continuousAt
  have hd : deriv ζ = f := funext fun t => (hζ t).deriv
  have hsζ : tsupport ζ ⊆ Icc x y := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    change ζ t ≠ 0 at ht
    constructor
    · by_contra! h
      apply ht
      unfold ζ
      apply Eq.trans (b := ∫ _ in (0 : ℝ)..t, (0 : ℝ)) _ (by simp)
      apply intervalIntegral.integral_congr
      intro u hu
      by_contra hu'
      have hu₁ := hx.2 (hfJ u hu')
      have hu₂ : u ≤ max (0 : ℝ) t := hu.2
      exact (not_le.mpr (max_lt hx0 h)) (hu₁.trans hu₂)
    · by_contra! h
      apply ht
      have htx : x ≤ y := hx.2 hy.1
      unfold ζ
      rw [intervalIntegral.integral_of_le (show 0 ≤ t by linarith)]
      apply Eq.trans _ hz
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro u hu
      by_contra hu'
      exact hu ⟨hx0.trans_le (hx.2 (hfJ u hu')), (hy.2 (hfJ u hu')).trans h.le⟩
  refine ⟨ζ,contDiff_infty_iff_deriv.mpr ⟨fun t => (hζ t).differentiableAt,hd.symm ▸ hf⟩,
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsζ,?_,hd⟩
  intro t ht
  exact ⟨hx0.trans_le (hsζ ht).1,(hsζ ht).2.trans_lt hyT⟩

theorem constant_of_weak {F : ℝ → ℝ} (hT : 0 < T)
    (hc : ContinuousOn F (Icc 0 T))
    (hw : ∀ ζ : ℝ → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → tsupport ζ ⊆ Ioo 0 T →
      (∫ t in (0 : ℝ)..T, deriv ζ t * F t) = 0) :
    ∀ t ∈ Icc (0 : ℝ) T, F t = F 0 := by
  obtain ⟨k,hks,hkc,hk,hkr,hk1⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (isOpen_Ioo.mem_nhds (show T/2 ∈ Ioo 0 T from ⟨by linarith,by linarith⟩))
  have hkp : 0 < ∫ t, k t :=
    hk.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hkc
      (fun x => (hkr (mem_range_self x)).1) (by rw [hk1]; norm_num)
  let c := (∫ t in (0 : ℝ)..T, k t * F t) / (∫ t, k t)
  have hu : ContinuousOn (fun t => F t - c) (Icc 0 T) := hc.sub continuousOn_const
  have hcc (φ : ℝ → ℝ) (hφ : Continuous φ) :
      IntervalIntegrable (fun t => φ t * F t) volume 0 T :=
    (hφ.continuousOn.mul (show ContinuousOn F [[0,T]] by rw [uIcc_of_le hT.le];exact hc)).intervalIntegrable
  have hzero : ∀ᵐ t, t ∈ Ioo (0 : ℝ) T → F t - c = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hu.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
    intro φ hφ hcφ hsφ
    let a := (∫ t, φ t) / (∫ t, k t)
    let f := fun t => φ t - a * k t
    have hf : ContDiff ℝ ∞ f := hφ.sub (contDiff_const.mul hk)
    have hcF : HasCompactSupport f := hcφ.sub (hkc.mul_left (f := fun _ => a))
    have hsF : tsupport f ⊆ Ioo 0 T := by
      suffices tsupport f ⊆ tsupport φ ∪ tsupport k from this.trans (union_subset hsφ hks)
      apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
      intro t ht
      by_cases h : φ t = 0
      · right
        apply subset_tsupport
        intro hk0
        change f t ≠ 0 at ht
        exact ht (by simp [f,h,hk0])
      · exact Or.inl (subset_tsupport φ h)
    have hz : (∫ t, f t) = 0 := by
      unfold f
      rw [integral_sub (hφ.continuous.integrable_of_hasCompactSupport hcφ)
        ((hk.continuous.integrable_of_hasCompactSupport hkc).const_mul _),integral_const_mul]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hkp.ne').symm
    obtain ⟨ζ,hζ,hζc,hζs,hζd⟩ := compact_primitive hT hf hcF hsF hz
    have hi := hw ζ hζ hζc hζs
    rw [hζd] at hi
    simp only [f,sub_mul,mul_assoc] at hi
    rw [intervalIntegral.integral_sub (hcc _ hφ.continuous) ((hcc _ hk.continuous).const_mul _),
      intervalIntegral.integral_const_mul] at hi
    have htot : (∫ t in (0 : ℝ)..T, φ t) = ∫ t, φ t := by
      rw [intervalIntegral.integral_of_le hT.le]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      exact fun t ht => Classical.byContradiction fun hh => ht (Ioo_subset_Ioc_self (hsφ (subset_tsupport φ hh)))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 T)
      (fun t ht => by rw [show φ t = 0 from Classical.byContradiction fun hh => ht (hsφ (subset_tsupport φ hh)),zero_smul]),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]
    simp only [smul_eq_mul,mul_sub]
    rw [intervalIntegral.integral_sub (hcc _ hφ.continuous) ((hφ.continuous.intervalIntegrable _ _).mul_const _),
      intervalIntegral.integral_mul_const,htot]
    rw [sub_eq_zero.mp hi]
    unfold a c
    ring
  have heq : (fun t => F t - c) =ᵐ[volume.restrict (Icc 0 T)] (fun _ => 0) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact (ae_restrict_iff' measurableSet_Ioo).mpr hzero
  have hfin := Measure.eqOn_Icc_of_ae_eq volume hT.ne heq hu continuousOn_const
  intro t ht
  exact (sub_eq_zero.mp (hfin ht)).trans (sub_eq_zero.mp (hfin (left_mem_Icc.mpr hT.le))).symm

theorem weak_integral {H F : ℝ → ℝ} (hT : 0 ≤ T) (hH : ContinuousOn H (Icc 0 T))
    (hF : IntegrableOn F (Ioo 0 T))
    (hw : ∀ ζ : ℝ → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → tsupport ζ ⊆ Ioo 0 T →
      (∫ t in Ioo (0 : ℝ) T, deriv ζ t * H t + ζ t * F t) = 0) :
    ∀ t ∈ Icc (0 : ℝ) T, H t = H 0 + ∫ u in (0 : ℝ)..t, F u := by
  rcases hT.eq_or_lt with rfl|hT
  · simp
  have hi : IntervalIntegrable F volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
      ((integrableOn_Ioc_iff_integrableOn_Ioo (f := F) (b := T) (by finiteness)).mpr hF)
  let I (t : ℝ) := ∫ u in (0 : ℝ)..t, F u
  have ha : AbsolutelyContinuousOnInterval I 0 T :=
    hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hI : ContinuousOn I (Icc 0 T) := by simpa [uIcc_of_le hT.le] using ha.continuousOn
  suffices ∀ t ∈ Icc (0 : ℝ) T, H t - I t = H 0 - I 0 by
    intro t ht
    simpa [I] using (sub_eq_iff_eq_add.mp (this t ht))
  apply constant_of_weak hT (hH.sub hI)
  intro ζ hζ hζc hζs
  have h0 : ζ 0 = 0 := Classical.byContradiction fun h => (hζs (subset_tsupport ζ h)).1.false
  have h1 : ζ T = 0 := Classical.byContradiction fun h => (hζs (subset_tsupport ζ h)).2.false
  have hz := (hζ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).contDiffOn.absolutelyContinuousOnInterval
    (a := 0) (b := T)
  have hip := hz.integral_deriv_mul_eq_sub ha
  rw [h0,h1,zero_mul,zero_mul,sub_zero] at hip
  have hi2 : (∫ t in (0 : ℝ)..T, deriv ζ t * I t + ζ t * F t) = 0 := by
    refine Eq.trans (intervalIntegral.integral_congr_ae ?_) hip
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hi] with t ht hu
    have hd : deriv I t = F t := (ht (uIoc_subset_uIcc hu) _ left_mem_uIcc).deriv
    rw [hd]
  have hi1 := hw ζ hζ hζc hζs
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hT.le] at hi1
  have hFζ : IntervalIntegrable (fun t => ζ t * F t) volume 0 T :=
    hi.continuousOn_mul hζ.continuous.continuousOn
  have hdζ : Continuous (deriv ζ) := hζ.continuous_deriv (by simp)
  have hζI : IntervalIntegrable (fun t => deriv ζ t * I t) volume 0 T :=
    (hdζ.continuousOn.mul (by rw [uIcc_of_le hT.le]; exact hI)).intervalIntegrable
  have hζH : IntervalIntegrable (fun t => deriv ζ t * H t) volume 0 T :=
    (hdζ.continuousOn.mul (by rw [uIcc_of_le hT.le]; exact hH)).intervalIntegrable
  rw [intervalIntegral.integral_add hζH hFζ] at hi1
  rw [intervalIntegral.integral_add hζI hFζ] at hi2
  change (∫ t in (0 : ℝ)..T, deriv ζ t * (H t - I t)) = 0
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub hζH hζI]
  linarith

end KineticRiesz.Impl.LaneA.WeakEnvelope
