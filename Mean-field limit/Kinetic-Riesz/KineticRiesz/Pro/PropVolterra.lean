module

public import KineticRiesz.Pro.PropSeries
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Uniqueness and variation of constants for the causal kernel
All interchanges are performed on a compact square with continuous integrands. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.Propagator
open MeasureTheory Set Filter KineticRiesz.Impl.LaneN.Packet KineticRiesz.Impl.LaneZ.Packet

variable {P V A : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  {T : ℝ} {K : Kernel P V} {b : ℝ → ℝ}

theorem homogeneous {a : ℝ} (ha : a ∈ Icc (0 : ℝ) T)
    (hb : ∀ v ∈ Icc (0 : ℝ) T, 0 ≤ b v) (hi : IntervalIntegrable b volume 0 T)
    (hs : (∫ v in (0 : ℝ)..T, b v) ≤ 1/8)
    {X : ℝ → A} (hc : ContinuousOn X (Icc a T))
    (F : ℝ → ℝ → A) (hF : ∀ t ∈ Icc a T, X t = ∫ v in a..t, F t v)
    (hbd : ∀ t ∈ Icc a T, ∀ v ∈ Icc a t, ‖F t v‖ ≤ b v * ‖X v‖) :
    ∀ t ∈ Icc a T, X t = 0 := by
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 ha.2) hc.norm
  have hsub : Icc a r ⊆ Icc (0 : ℝ) T := Icc_subset_Icc ha.1 hr.2
  have hb' : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) T)] b := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun v hv => ?_
    exact hb v ⟨hv.1.le, hv.2⟩
  have hri := hi.mono_set (by
    rw [uIcc_of_le hr.1, uIcc_of_le (ha.1.trans ha.2)]
    exact hsub : uIcc a r ⊆ uIcc (0 : ℝ) T)
  have hr0 : ‖X r‖ ≤ 1 / 8 * ‖X r‖ := by
    calc
      ‖X r‖ = ‖∫ v in a..r, F r v‖ := by rw [hF r hr]
      _ ≤ ∫ v in a..r, b v * ‖X r‖ := by
        apply intervalIntegral.norm_integral_le_of_norm_le hr.1 _ (hri.mul_const _)
        refine Eventually.of_forall fun v hv => ?_
        have hv' : v ∈ Icc a r := ⟨hv.1.le,hv.2⟩
        exact (hbd r hr v hv').trans (mul_le_mul_of_nonneg_left
          (hmax (show v ∈ Icc a T from ⟨hv'.1,hv'.2.trans hr.2⟩)) (hb v (hsub hv')))
      _ ≤ 1 / 8 * ‖X r‖ := by
        rw [intervalIntegral.integral_mul_const]
        exact mul_le_mul_of_nonneg_right
          ((intervalIntegral.integral_mono_interval ha.1 hr.1 hr.2 hb' hi).trans hs) (norm_nonneg _)
  intro t ht
  have hm : ‖X t‖ ≤ ‖X r‖ := hmax ht
  exact norm_le_zero_iff.mp (by linarith)

theorem crop {f : ℝ → A} (hf : Continuous f) {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ T)
    (hl : ∀ v ∈ Icc (0 : ℝ) u, f v = 0) (hr : ∀ v ∈ Icc t T, f v = 0) :
    ∫ v in (0 : ℝ)..T, f v = ∫ v in u..t, f v := by
  have hz {a b : ℝ} (hab : a ≤ b) (h : ∀ v ∈ Icc a b, f v = 0) :
      ∫ v in a..b, f v = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) (by rwa [uIcc_of_le hab])]
    simp
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 u) (hf.intervalIntegrable u T),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable u t) (hf.intervalIntegrable t T), hz hu hl, hz ht hr, zero_add, add_zero]

theorem square_swap [CompleteSpace A] (hT : 0 ≤ T) {F : ℝ → ℝ → A}
    (hf : Continuous (Function.uncurry F)) :
    ∫ u in (0 : ℝ)..T, ∫ v in (0 : ℝ)..T, F u v =
      ∫ v in (0 : ℝ)..T, ∫ u in (0 : ℝ)..T, F u v := by
  simp only [intervalIntegral.integral_of_le hT]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

variable [ProperSpace P]

def response (T : ℝ) (K : Kernel P V) (p : P) (F : ℝ → V) (t : ℝ) : V :=
  ∫ u in (0 : ℝ)..T, resolvent T K (t,u) p (F u)

theorem resp_cont (h : Control T K b) (p : P) {F : ℝ → V} (hf : Continuous F) :
    Continuous (response T K p F) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (t u : ℝ) => resolvent T K (t,u) p (F u))
  exact ((resolvent_jc h).continuous.comp (continuous_id.prodMk continuous_const)).clm_apply
    (hf.comp continuous_snd)

theorem resp_eq (h : Control T K b) (p : P) {F : ℝ → V} (hf : Continuous F) (t : ℝ) :
    response T K p F t = (∫ u in (0 : ℝ)..T, delay T t u • F u) +
      ∫ v in (0 : ℝ)..T, K (t,v) p (response T K p F v) := by
  let G : ℝ → ℝ → V := fun u v => K (t,v) p (resolvent T K (v,u) p (F u))
  have hg : Continuous (Function.uncurry G) :=
    (h.reg.continuous.comp ((continuous_const.prodMk continuous_snd).prodMk continuous_const)).clm_apply
      (((resolvent_jc h).continuous.comp (continuous_swap.prodMk continuous_const)).clm_apply
        (hf.comp continuous_fst))
  have hi : Continuous (fun u => ∫ v in (0 : ℝ)..T, G u v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 T
  have hd : Continuous (fun u => delay T t u • F u) :=
    ((delay_cont T).comp (continuous_const.prodMk continuous_id)).smul hf
  have hrep (u : ℝ) :
      resolvent T K (t,u) p (F u) = delay T t u • F u + ∫ v in (0 : ℝ)..T, G u v := by
    rw [resolvent_eq h, add_apply]
    have hc : Continuous (fun v => K (t,v) p * resolvent T K (v,u) p) :=
      (h.reg.continuous.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)).mul
        ((resolvent_jc h).continuous.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const))
    exact congrArg (fun y => delay T t u • F u + y)
      (((ContinuousLinearMap.apply ℝ V (F u)).intervalIntegral_comp_comm
        (hc.intervalIntegrable 0 T)).symm)
  unfold response
  simp only [hrep]
  rw [intervalIntegral.integral_add (hd.intervalIntegrable _ _) (hi.intervalIntegrable _ _),
    square_swap h.lo hg]
  exact congrArg (fun y => (∫ u in (0 : ℝ)..T, delay T t u • F u) + y)
    (intervalIntegral.integral_congr fun v _ =>
      (K (t,v) p).intervalIntegral_comp_comm
        ((((resolvent_jc h).continuous.comp ((continuous_const.prodMk continuous_id).prodMk
          continuous_const)).clm_apply hf).intervalIntegrable _ _))

omit [ProperSpace P] in
theorem delay_val {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hu : u ∈ Icc (0 : ℝ) T) (hut : u ≤ t) :
    delay T t u = t-u := by
  rw [delay, clampI_of_mem ht, clampI_of_mem hu, max_eq_left (sub_nonneg.mpr hut)]

omit [ProperSpace P] in
theorem delay_vanish {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hu : u ∈ Icc (0 : ℝ) T) (htu : t ≤ u) :
    delay T t u = 0 := by
  rw [delay, clampI_of_mem ht, clampI_of_mem hu, max_eq_right (sub_nonpos.mpr htu)]

theorem resolvent_vanish (h : Control T K b) (p : P) {t u : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) (hu : u ∈ Icc (0 : ℝ) T) (htu : t ≤ u) :
    resolvent T K (t,u) p = 0 := by
  have hb := norm_inst (sum_d h t u).1 p
  rw [delay_vanish ht hu htu, mul_zero] at hb
  exact norm_le_zero_iff.mp hb

omit [ProperSpace P] [CompleteSpace V] in
theorem kernel_vanish (h : Control T K b) (p : P) {t u : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) (hu : u ∈ Icc (0 : ℝ) T) (htu : t ≤ u) :
    K (t,u) p = 0 :=
  h.causal t u (by rwa [clampI_of_mem ht, clampI_of_mem hu]) p

theorem resolvent_crop (h : Control T K b) (p : P) {t u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc u T) :
    resolvent T K (t,u) p = (t-u) • (1 : V →L[ℝ] V) +
      ∫ v in u..t, K (t,v) p * resolvent T K (v,u) p := by
  have ht' : t ∈ Icc (0 : ℝ) T := ⟨hu.1.trans ht.1, ht.2⟩
  rw [resolvent_eq h, delay_val ht' hu ht.1]
  congr 1
  apply crop _ hu.1 ht.2
  · intro v hv
    rw [resolvent_vanish h p ⟨hv.1,hv.2.trans hu.2⟩ hu hv.2, mul_zero]
  · intro v hv
    rw [kernel_vanish h p ht' ⟨ht'.1.trans hv.1,hv.2⟩ hv.1, zero_mul]
  · exact (h.reg.continuous.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)).mul
      ((resolvent_jc h).continuous.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const))

theorem resolvent_unique (h : Control T K b) (p : P) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) T)
    (R : ℝ → (V →L[ℝ] V)) (hr : ContinuousOn R (Icc u T))
    (he : ∀ t ∈ Icc u T, R t = (t-u) • (1 : V →L[ℝ] V) +
      ∫ v in u..t, K (t,v) p * R v) :
    ∀ t ∈ Icc u T, R t = resolvent T K (t,u) p := by
  let G := fun t => resolvent T K (t,u) p
  have hg : Continuous G :=
    (resolvent_jc h).continuous.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)
  have hk (t : ℝ) : Continuous (fun v => K (t,v) p) :=
    h.reg.continuous.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  have hn (v : ℝ) (hv : v ∈ Icc (0 : ℝ) T) := (norm_nonneg _).trans (norm_inst (h.maj u v hv) p)
  have hz : ∀ t ∈ Icc u T, R t - G t = 0 := by
    refine homogeneous hu hn h.int h.small (hr.sub hg.continuousOn)
      (fun t v => K (t,v) p * R v - K (t,v) p * G v) ?_ ?_
    · intro t ht
      have hc : ContinuousOn (fun v => K (t,v) p * R v) (Icc u t) :=
        (hk t).continuousOn.mul (hr.mono (Icc_subset_Icc le_rfl ht.2))
      rw [intervalIntegral.integral_sub (g := fun v => K (t,v) p * G v) (hc.intervalIntegrable_of_Icc ht.1)
        (((hk t).mul hg).intervalIntegrable _ _)]
      change R t - resolvent T K (t,u) p = _
      rw [he t ht, resolvent_crop h p hu ht, add_sub_add_left_eq_sub]
    · intro t ht v hv
      rw [← mul_sub]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (norm_inst (h.maj t v ⟨hu.1.trans hv.1, hv.2.trans ht.2⟩) p) (norm_nonneg _))
  exact fun t ht => sub_eq_zero.mp (hz t ht)

omit [ProperSpace P] in
theorem crop_right {f : ℝ → A} (hf : Continuous f) {t : ℝ} (ht : t ≤ T)
    (hr : ∀ v ∈ Icc t T, f v = 0) :
    ∫ v in (0 : ℝ)..T, f v = ∫ v in (0 : ℝ)..t, f v := by
  have hz : ∫ v in t..T, f v = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) (by rwa [uIcc_of_le ht])]
    simp
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 t) (hf.intervalIntegrable t T), hz, add_zero]

theorem variation (h : Control T K b) (p : P) {F X : ℝ → V} (hf : Continuous F)
    (hx : ContinuousOn X (Icc 0 T))
    (he : ∀ t ∈ Icc (0 : ℝ) T, X t =
      ∫ v in (0 : ℝ)..t, K (t,v) p (X v) + (t-v) • F v) :
    ∀ t ∈ Icc (0 : ℝ) T, X t = ∫ v in (0 : ℝ)..t, resolvent T K (t,v) p (F v) := by
  let Y := response T K p F
  have hy : Continuous Y := resp_cont h p hf
  have hk (t : ℝ) : Continuous (fun v => K (t,v) p) :=
    h.reg.continuous.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  have he' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : Y t =
      (∫ u in (0 : ℝ)..t, (t-u) • F u) + ∫ v in (0 : ℝ)..t, K (t,v) p (Y v) := by
    have hd : Continuous (fun u => delay T t u • F u) :=
      ((delay_cont T).comp (continuous_const.prodMk continuous_id)).smul hf
    have h1 := crop_right hd ht.2 (by
      intro u hu
      rw [delay_vanish ht ⟨ht.1.trans hu.1,hu.2⟩ hu.1, zero_smul])
    have h2 := crop_right ((hk t).clm_apply hy) ht.2 (by
      intro u hu
      rw [kernel_vanish h p ht ⟨ht.1.trans hu.1,hu.2⟩ hu.1, zero_apply])
    refine (resp_eq h p hf t).trans (congrArg₂ (· + ·) (h1.trans ?_) h2)
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro u hu
    simp only [delay_val ht ⟨hu.1,hu.2.trans ht.2⟩ hu.2]
  have hn (v : ℝ) (hv : v ∈ Icc (0 : ℝ) T) := (norm_nonneg _).trans (norm_inst (h.maj 0 v hv) p)
  have hz : ∀ t ∈ Icc (0 : ℝ) T, X t - Y t = 0 := by
    refine homogeneous ⟨le_rfl, h.lo⟩ hn h.int h.small (hx.sub hy.continuousOn)
      (fun t v => K (t,v) p (X v) - K (t,v) p (Y v)) ?_ ?_
    · intro t ht
      have hc : ContinuousOn (fun v => K (t,v) p (X v)) (Icc 0 t) :=
        (hk t).continuousOn.clm_apply (hx.mono (Icc_subset_Icc le_rfl ht.2))
      have hd : Continuous (fun u => (t-u) • F u) := (continuous_const.sub continuous_id).smul hf
      change X t - Y t = _
      rw [he t ht, he' t ht, intervalIntegral.integral_add (hc.intervalIntegrable_of_Icc ht.1)
          (hd.intervalIntegrable _ _), intervalIntegral.integral_sub (hc.intervalIntegrable_of_Icc ht.1)
          (((hk t).clm_apply hy).intervalIntegrable _ _)]
      abel
    · intro t ht v hv
      rw [← map_sub]
      exact ((K (t,v) p).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (norm_inst (h.maj t v ⟨hv.1,hv.2.trans ht.2⟩) p) (norm_nonneg _))
  intro t ht
  refine (sub_eq_zero.mp (hz t ht)).trans (crop_right ?_ ht.2 ?_)
  · exact ((resolvent_jc h).continuous.comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)).clm_apply hf
  · intro v hv
    rw [resolvent_vanish h p ht ⟨ht.1.trans hv.1,hv.2⟩ hv.1, zero_apply]

#print axioms resp_eq
#print axioms homogeneous
#print axioms variation
#print axioms resolvent_unique
end KineticRiesz.Pro.Propagator
end
