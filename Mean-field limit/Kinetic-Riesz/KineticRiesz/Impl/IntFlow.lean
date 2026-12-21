module

public import KineticRiesz.Impl.LaneA.CharFlow
public import KineticRiesz.Frozen.Shared.IsRieszCharSol
import all KineticRiesz.Impl.LaneA.CharFlow

/-!
# Integral-form characteristic flows (item 2b, B1) — LANE B

Integral-form analogues of A's `charFlow_*` primitives (staging/KineticRiesz/Impl/LaneA/CharFlow.lean
d3a0643d…): the flow is given only by `Φ t z = z + ∫₀ᵗ ((Φ u z).2, F u (Φ u z).1)` (the shape of
`IsRieszCharSol.flow_eq`), with no pointwise time derivative.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

public section

namespace KineticRiesz.Impl.IntFlow

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {d : ℕ} {T : ℝ} {F : ℝ → Pos d → Pos d} {Φ : ℝ → Phase d → Phase d}

/-- Integral Gronwall: for continuous `φ` with `φ u ≤ δ + K ∫₀ᵘ φ` on `[0,t]` (`K ≥ 0`),
`φ u ≤ δ e^{K u}`. -/
theorem integral_gronwall {φ : ℝ → ℝ} {δ K t : ℝ} (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hφ : ContinuousOn φ (Icc 0 t)) (hle : ∀ u ∈ Icc 0 t, φ u ≤ δ + K * ∫ r in (0 : ℝ)..u, φ r) :
    ∀ u ∈ Icc 0 t, φ u ≤ δ * Real.exp (K * u) := by
  set φ' : ℝ → ℝ := fun u => φ (projIcc 0 t ht u) with hφ'
  have hc : Continuous φ' := hφ.comp_continuous (continuous_subtype_val.comp continuous_projIcc) (fun u => (projIcc 0 t ht u).2)
  have heq : ∀ u ∈ Icc 0 t, ∫ r in (0 : ℝ)..u, φ r = ∫ r in (0 : ℝ)..u, φ' r := by
    intro u hu
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hu.1] at hr
    simp only [hφ', projIcc_of_mem ht ⟨hr.1, hr.2.trans hu.2⟩]
  set ψ : ℝ → ℝ := fun u => δ + K * ∫ r in (0 : ℝ)..u, φ' r with hψ
  have hψd : ∀ u, HasDerivAt ψ (K * φ' u) u := fun u =>
    ((hc.integral_hasStrictDerivAt 0 u).hasDerivAt.const_mul K).const_add δ
  have hle' : ∀ u ∈ Icc 0 t, φ u ≤ ψ u := fun u hu => by
    show φ u ≤ δ + K * ∫ r in (0 : ℝ)..u, φ' r
    rw [← heq u hu]; exact hle u hu
  have hg := le_gronwallBound_of_liminf_deriv_right_le (f := ψ) (f' := fun u => K * φ' u)
    (δ := δ) (K := K) (ε := 0) (a := 0) (b := t)
    (fun u _ => (hψd u).continuousAt.continuousWithinAt)
    (fun u _ r hr => (hψd u).hasDerivWithinAt.liminf_right_slope_le hr)
    (by simp [hψ])
    (fun u hu => by
      have h1 : φ' u = φ u := by simp only [hφ', projIcc_of_mem ht (Ico_subset_Icc_self hu)]
      rw [h1, add_zero]
      exact mul_le_mul_of_nonneg_left (hle' u (Ico_subset_Icc_self hu)) hK)
  intro u hu
  have := hg u hu
  rw [gronwallBound_ε0, sub_zero] at this
  exact (hle' u hu).trans (by rw [mul_comm K u] at this ⊢; linarith)

/-! ### Components and increments -/

section Prim

variable (hint : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
    IntervalIntegrable (fun u => ((Φ u z).2, F u (Φ u z).1)) volume 0 t)
  (heq : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, Φ t z = z + ∫ u in (0 : ℝ)..t, ((Φ u z).2, F u (Φ u z).1))
include hint heq

theorem flow_zero (z : Phase d) (hT : 0 ≤ T) : Φ 0 z = z := by
  rw [heq z 0 ⟨le_rfl, hT⟩]; simp

theorem int_fst (z : Phase d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    IntervalIntegrable (fun u => (Φ u z).2) volume 0 t :=
  ⟨(ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).integrable_comp (hint z t ht).1,
    (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).integrable_comp (hint z t ht).2⟩

theorem int_snd (z : Phase d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    IntervalIntegrable (fun u => F u (Φ u z).1) volume 0 t :=
  ⟨(ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).integrable_comp (hint z t ht).1,
    (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).integrable_comp (hint z t ht).2⟩

theorem eq_fst (z : Phase d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (Φ t z).1 = z.1 + ∫ u in (0 : ℝ)..t, (Φ u z).2 := by
  have h := congrArg Prod.fst (heq z t ht)
  rw [h, Prod.fst_add]
  congr 1
  exact ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).intervalIntegral_comp_comm (hint z t ht)).symm

theorem eq_snd (z : Phase d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (Φ t z).2 = z.2 + ∫ u in (0 : ℝ)..t, F u (Φ u z).1 := by
  have h := congrArg Prod.snd (heq z t ht)
  rw [h, Prod.snd_add]
  congr 1
  exact ((ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).intervalIntegral_comp_comm (hint z t ht)).symm

/-- Velocity increment as an integral. -/
theorem snd_sub (z : Phase d) {a s : ℝ} (ha : 0 ≤ a) (has : a ≤ s) (hs : s ≤ T) :
    (Φ s z).2 - (Φ a z).2 = ∫ u in a..s, F u (Φ u z).1 := by
  rw [eq_snd hint heq z ⟨ha.trans has, hs⟩, eq_snd hint heq z ⟨ha, has.trans hs⟩, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (int_snd hint heq z ⟨ha.trans has, hs⟩)
      (int_snd hint heq z ⟨ha, has.trans hs⟩)]

/-- Position increment as an integral. -/
theorem fst_sub (z : Phase d) {a s : ℝ} (ha : 0 ≤ a) (has : a ≤ s) (hs : s ≤ T) :
    (Φ s z).1 - (Φ a z).1 = ∫ u in a..s, (Φ u z).2 := by
  rw [eq_fst hint heq z ⟨ha.trans has, hs⟩, eq_fst hint heq z ⟨ha, has.trans hs⟩, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (int_fst hint heq z ⟨ha.trans has, hs⟩)
      (int_fst hint heq z ⟨ha, has.trans hs⟩)]

theorem int_fst_of (z : Phase d) {a s : ℝ} (ha : 0 ≤ a) (has : a ≤ s) (hs : s ≤ T) :
    IntervalIntegrable (fun u => (Φ u z).2) volume a s :=
  (int_fst hint heq z ⟨ha, has.trans hs⟩).symm.trans (int_fst hint heq z ⟨ha.trans has, hs⟩)

theorem int_snd_of (z : Phase d) {a s : ℝ} (ha : 0 ≤ a) (has : a ≤ s) (hs : s ≤ T) :
    IntervalIntegrable (fun u => F u (Φ u z).1) volume a s :=
  (int_snd hint heq z ⟨ha, has.trans hs⟩).symm.trans (int_snd hint heq z ⟨ha.trans has, hs⟩)

/-- Integral form of `LaneA.charFlow_vel_sub`. -/
theorem vel_sub {B : ℝ≥0} (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (z : Phase d) {a s : ℝ} (ha : 0 ≤ a) (has : a ≤ s) (hs : s ≤ T) :
    ‖(Φ s z).2 - (Φ a z).2‖ ≤ B * (s - a) := by
  rw [snd_sub hint heq z ha has hs]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := s) (C := (B : ℝ))
    (f := fun u => F u (Φ u z).1) (fun u hu => by
      rw [uIoc_of_le has] at hu
      exact hB u ⟨ha.trans hu.1.le, hu.2.trans hs⟩ _)
  rwa [abs_of_nonneg (sub_nonneg.mpr has)] at this

/-- Integral form of `LaneA.charFlow_vel_norm`. -/
theorem vel_norm {B : ℝ≥0} (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (z : Phase d) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    ‖(Φ s z).2‖ ≤ ‖z.2‖ + B * T := by
  have h := vel_sub hint heq hB z le_rfl hs.1 hs.2
  rw [flow_zero hint heq z (hs.1.trans hs.2), sub_zero] at h
  have : ‖(Φ s z).2‖ ≤ ‖z.2‖ + ‖(Φ s z).2 - z.2‖ := by
    have := norm_add_le z.2 ((Φ s z).2 - z.2); simpa using this
  have : (B : ℝ) * s ≤ B * T := mul_le_mul_of_nonneg_left hs.2 B.2
  linarith

/-- Integral form of `LaneA.charFlow_pos_taylor`. -/
theorem pos_taylor {B : ℝ≥0} (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (z : Phase d) {a s : ℝ} (ha : 0 ≤ a) (has : a ≤ s) (hs : s ≤ T) :
    ‖(Φ s z).1 - (Φ a z).1 - (s - a) • (Φ a z).2‖ ≤ B * (s - a) * (s - a) := by
  rw [fst_sub hint heq z ha has hs, ← intervalIntegral.integral_const,
    ← intervalIntegral.integral_sub (int_fst_of hint heq z ha has hs) intervalIntegrable_const]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := s)
    (C := (B : ℝ) * (s - a))
    (f := fun u => (Φ u z).2 - (Φ a z).2) (fun u hu => by
      rw [uIoc_of_le has] at hu
      exact (vel_sub hint heq hB z ha hu.1.le (hu.2.trans hs)).trans
        (mul_le_mul_of_nonneg_left (by linarith [hu.2]) B.2))
  rwa [abs_of_nonneg (sub_nonneg.mpr has)] at this

/-- Integral form of `LaneA.charFlow_pos_sub`. -/
theorem pos_sub {B : ℝ≥0} (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (z : Phase d) {a s : ℝ} (ha : 0 ≤ a) (has : a ≤ s) (hs : s ≤ T) :
    ‖(Φ s z).1 - (Φ a z).1‖ ≤ (‖z.2‖ + B * T) * (s - a) := by
  rw [fst_sub hint heq z ha has hs]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := s)
    (C := ‖z.2‖ + B * T)
    (f := fun u => (Φ u z).2) (fun u hu => by
      rw [uIoc_of_le has] at hu
      exact vel_norm hint heq hB z ⟨ha.trans hu.1.le, hu.2.trans hs⟩)
  rw [abs_of_nonneg (sub_nonneg.mpr has)] at this
  convert this using 1

/-- Integral form of `LaneA.charFlow_vel_kick`. -/
theorem vel_kick {L B : ℝ≥0}
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (hmeas : ∀ x, AEStronglyMeasurable (fun t => F t x) (volume.restrict (Icc (0 : ℝ) T)))
    (z : Phase d) {a s : ℝ} (ha : 0 ≤ a) (has : a ≤ s) (hs : s ≤ T) (y : Pos d) {M : ℝ}
    (hM : ∀ r ∈ Icc a s, ‖(Φ r z).1 - y‖ ≤ M) :
    ‖(Φ s z).2 - (Φ a z).2 - ∫ r in a..s, F r y‖ ≤ L * M * (s - a) := by
  have hsub : Icc a s ⊆ Icc 0 T := Icc_subset_Icc ha hs
  rw [snd_sub hint heq z ha has hs, ← intervalIntegral.integral_sub (int_snd_of hint heq z ha has hs)
    (KineticRiesz.LaneA.force_intervalIntegrable hB hmeas y ha has hs)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := s) (C := L * M)
    (f := fun r => F r (Φ r z).1 - F r y) (fun r hr => by
      rw [uIoc_of_le has] at hr
      have hr' : r ∈ Icc a s := Ioc_subset_Icc_self hr
      calc ‖F r (Φ r z).1 - F r y‖ ≤ L * ‖(Φ r z).1 - y‖ := by
            rw [← dist_eq_norm, ← dist_eq_norm]; exact (hLip r (hsub hr')).dist_le_mul _ _
        _ ≤ L * M := mul_le_mul_of_nonneg_left (hM r hr') L.2)
  rwa [abs_of_nonneg (sub_nonneg.mpr has)] at this

/-- Phase increment as an integral. -/
theorem flow_sub (z : Phase d) {a s : ℝ} (ha : 0 ≤ a) (has : a ≤ s) (hs : s ≤ T) :
    Φ s z - Φ a z = ∫ u in a..s, ((Φ u z).2, F u (Φ u z).1) := by
  rw [heq z s ⟨ha.trans has, hs⟩, heq z a ⟨ha, has.trans hs⟩, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (hint z s ⟨ha.trans has, hs⟩)
      (hint z a ⟨ha, has.trans hs⟩)]

theorem int_of (z : Phase d) {a s : ℝ} (ha : 0 ≤ a) (has : a ≤ s) (hs : s ≤ T) :
    IntervalIntegrable (fun u => ((Φ u z).2, F u (Φ u z).1)) volume a s :=
  (hint z a ⟨ha, has.trans hs⟩).symm.trans (hint z s ⟨ha.trans has, hs⟩)

/-- Time-Lipschitz bound, hence continuity of `u ↦ Φ u z` on `[0,T]`. -/
theorem flow_time_lip {B : ℝ≥0} (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (z : Phase d) {a s : ℝ} (ha : 0 ≤ a) (has : a ≤ s) (hs : s ≤ T) :
    ‖Φ s z - Φ a z‖ ≤ (‖z.2‖ + B * T + B) * (s - a) := by
  have h1 := pos_sub hint heq hB z ha has hs
  have h2 := vel_sub hint heq hB z ha has hs
  have hsa : 0 ≤ s - a := sub_nonneg.2 has
  have hT : 0 ≤ T := ha.trans (has.trans hs)
  have hBT : (0 : ℝ) ≤ B * T := mul_nonneg B.2 hT
  have hz := norm_nonneg z.2
  have hB0 : (0 : ℝ) ≤ B := B.2
  have e1 : (‖z.2‖ + B * T) * (s - a) ≤ (‖z.2‖ + B * T + B) * (s - a) :=
    mul_le_mul_of_nonneg_right (by linarith) hsa
  have e2 : (B : ℝ) * (s - a) ≤ (‖z.2‖ + B * T + B) * (s - a) :=
    mul_le_mul_of_nonneg_right (by linarith) hsa
  rw [Prod.norm_def]
  exact max_le (by simpa using h1.trans e1) (by simpa using h2.trans e2)

theorem continuousOn_flow {B : ℝ≥0} (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (z : Phase d) : ContinuousOn (fun u => Φ u z) (Icc 0 T) := by
  rcases lt_or_ge T 0 with hT | hT
  · rw [Icc_eq_empty (by linarith)]; exact continuousOn_empty _
  set C : ℝ≥0 := ⟨‖z.2‖ + B * T + B, by have := norm_nonneg z.2; have := B.2; positivity⟩ with hC
  refine (LipschitzOnWith.of_dist_le_mul (K := C) fun a ha s hs => ?_).continuousOn
  rcases le_total a s with has | hsa
  · rw [dist_comm, dist_eq_norm, Real.dist_eq, abs_of_nonpos (by linarith), neg_sub]
    exact flow_time_lip hint heq hB z ha.1 has hs.2
  · rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (by linarith)]
    exact flow_time_lip hint heq hB z hs.1 hsa ha.2

omit hint heq in
/-- Pointwise Lipschitz bound for the phase field along two characteristics. -/
theorem field_diff_le {L : ℝ≥0} (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    (z z' : Phase d) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) :
    ‖((Φ r z).2, F r (Φ r z).1) - ((Φ r z').2, F r (Φ r z').1)‖ ≤
      (max 1 L : ℝ≥0) * ‖Φ r z - Φ r z'‖ := by
  have := (KineticRiesz.LaneA.phaseField_lipschitz (hLip r hr)).dist_le_mul (Φ r z) (Φ r z')
  rwa [dist_eq_norm, dist_eq_norm] at this

/-- Forward Gronwall (integral form of `LaneA.charFlow_dist_le`). -/
theorem dist_le {L B : ℝ≥0} (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (z z' : Phase d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    dist (Φ t z) (Φ t z') ≤ dist z z' * Real.exp ((max 1 L : ℝ≥0) * t) := by
  set K : ℝ := ((max 1 L : ℝ≥0) : ℝ)
  have hK : 0 ≤ K := NNReal.coe_nonneg _
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hφ : ContinuousOn (fun u => ‖Φ u z - Φ u z'‖) (Icc 0 t) :=
    (((continuousOn_flow hint heq hB z).sub (continuousOn_flow hint heq hB z')).norm).mono hsub
  have key := integral_gronwall (φ := fun u => ‖Φ u z - Φ u z'‖) (δ := ‖z - z'‖) hK ht.1 hφ
    (fun u hu => by
      have hu' := hsub hu
      have hrep : Φ u z - Φ u z' = (z - z') + ∫ r in (0 : ℝ)..u,
          (((Φ r z).2, F r (Φ r z).1) - ((Φ r z').2, F r (Φ r z').1)) := by
        rw [intervalIntegral.integral_sub (hint z u hu') (hint z' u hu'), heq z u hu', heq z' u hu']
        abel
      rw [hrep]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      refine (intervalIntegral.norm_integral_le_integral_norm hu.1).trans ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hu.1 ((hint z u hu').sub (hint z' u hu')).norm
        ((hφ.mono (Icc_subset_Icc le_rfl hu.2)).const_smul K |>.intervalIntegrable_of_Icc hu.1)
        fun r hr => field_diff_le hLip z z' (hsub ⟨hr.1, hr.2.trans hu.2⟩))
  have := key t ⟨ht.1, le_rfl⟩
  rwa [dist_eq_norm, dist_eq_norm]

/-- Backward Gronwall: `dist z z' ≤ dist (Φ t z) (Φ t z') e^{max 1 L · t}`. -/
theorem dist_le_rev {L B : ℝ≥0} (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (z z' : Phase d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    dist z z' ≤ dist (Φ t z) (Φ t z') * Real.exp ((max 1 L : ℝ≥0) * t) := by
  set K : ℝ := ((max 1 L : ℝ≥0) : ℝ)
  have hK : 0 ≤ K := NNReal.coe_nonneg _
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hφ : ContinuousOn (fun u => ‖Φ u z - Φ u z'‖) (Icc 0 t) :=
    (((continuousOn_flow hint heq hB z).sub (continuousOn_flow hint heq hB z')).norm).mono hsub
  have hmaps : MapsTo (fun u => t - u) (Icc 0 t) (Icc 0 t) := fun u hu => ⟨by linarith [hu.2],
    by linarith [hu.1]⟩
  have hψ : ContinuousOn (fun u => ‖Φ (t - u) z - Φ (t - u) z'‖) (Icc 0 t) :=
    hφ.comp (continuousOn_const.sub continuousOn_id) hmaps
  have key := integral_gronwall (φ := fun u => ‖Φ (t - u) z - Φ (t - u) z'‖)
    (δ := ‖Φ t z - Φ t z'‖) hK ht.1 hψ (fun u hu => by
      have ha : 0 ≤ t - u := by linarith [hu.2]
      have has : t - u ≤ t := by linarith [hu.1]
      have hrep : Φ (t - u) z - Φ (t - u) z' = (Φ t z - Φ t z') - ∫ r in (t - u)..t,
          (((Φ r z).2, F r (Φ r z).1) - ((Φ r z').2, F r (Φ r z').1)) := by
        rw [intervalIntegral.integral_sub (int_of hint heq z ha has ht.2)
          (int_of hint heq z' ha has ht.2), ← flow_sub hint heq z ha has ht.2,
          ← flow_sub hint heq z' ha has ht.2]
        abel
      rw [hrep]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      refine (intervalIntegral.norm_integral_le_integral_norm has).trans ?_
      have hcv : ∫ r in (0 : ℝ)..u, ‖Φ (t - r) z - Φ (t - r) z'‖ =
          ∫ r in (t - u)..t, ‖Φ r z - Φ r z'‖ := by
        rw [intervalIntegral.integral_comp_sub_left (fun r => ‖Φ r z - Φ r z'‖) t, sub_zero]
      rw [hcv, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on has
        ((int_of hint heq z ha has ht.2).sub (int_of hint heq z' ha has ht.2)).norm
        ((hφ.mono (Icc_subset_Icc ha le_rfl)).const_smul K |>.intervalIntegrable_of_Icc has)
        fun r hr => field_diff_le hLip z z' (hsub ⟨ha.trans hr.1, hr.2⟩))
  have := key t ⟨ht.1, le_rfl⟩
  simp only [sub_self, flow_zero hint heq z hT, flow_zero hint heq z' hT] at this
  rwa [dist_eq_norm, dist_eq_norm]

/-- Integral form of `LaneA.charFlow_continuous`. -/
theorem flow_continuous {L B : ℝ≥0} (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Continuous (Φ t) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨Real.exp ((max 1 L : ℝ≥0) * t), (Real.exp_pos _).le⟩)
    fun z z' => ?_).continuous
  rw [mul_comm]; exact dist_le hint heq hLip hB z z' ht

/-- Integral form of `LaneA.charFlow_injective`. -/
theorem flow_injective {L B : ℝ≥0} (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Function.Injective (Φ t) := by
  intro z z' h
  have := dist_le_rev hint heq hLip hB z z' ht
  rw [h, dist_self, zero_mul] at this
  exact dist_le_zero.1 this

end Prim

/-! ### Lie–Trotter convergence and measure preservation (copied from A)

PROVENANCE: the four declarations below are copied from A's
staging/KineticRiesz/Impl/LaneA/CharFlow.lean (sha256 d3a0643d2e922f65a63b49a80b051b2c5b11cdbb792f74f50520c77cd6a2026b),
`scheme_err_step`, `scheme_err`, `scheme_tendsto`, `charFlow_measurePreserving`, with the single
change that the derivative hypothesis `hΦ` is replaced by the integral-form hypotheses `hI, hE`
and the calls to A's derivative-form primitives by the integral-form primitives of this file
(`pos_taylor`, `vel_kick`, `pos_sub`, `vel_sub`, `flow_continuous`, `flow_injective`).
-/

section Copied
open KineticRiesz.LaneA
/-- One Lie–Trotter step: local error recursion. -/
theorem ischeme_err_step {L B : ℝ≥0}
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (hmeas : ∀ x, AEStronglyMeasurable (fun t => F t x) (volume.restrict (Icc (0 : ℝ) T)))
    (hΦ0 : ∀ z, Φ 0 z = z)
    (hI : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun u => ((Φ u z).2, F u (Φ u z).1)) volume 0 t)
    (hE : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, Φ t z = z + ∫ u in (0 : ℝ)..t, ((Φ u z).2, F u (Φ u z).1))
    (z : Phase d) {h : ℝ} {k : ℕ} (h0 : 0 ≤ (k : ℝ) * h) (h1 : (k : ℝ) * h ≤ ((k : ℝ) + 1) * h)
    (h2 : ((k : ℝ) + 1) * h ≤ T) :
    ‖(scheme F h (k + 1) z).1 - (Φ (((k : ℝ) + 1) * h) z).1‖ ≤
        ‖(scheme F h k z).1 - (Φ ((k : ℝ) * h) z).1‖
          + h * ‖(scheme F h k z).2 - (Φ ((k : ℝ) * h) z).2‖ + B * h * h ∧
      ‖(scheme F h (k + 1) z).2 - (Φ (((k : ℝ) + 1) * h) z).2‖ ≤
        ‖(scheme F h k z).2 - (Φ ((k : ℝ) * h) z).2‖
          + L * ‖(scheme F h (k + 1) z).1 - (Φ (((k : ℝ) + 1) * h) z).1‖ * h
          + L * ((‖z.2‖ + B * T) * h) * h := by
  have hs : ((k : ℝ) + 1) * h - k * h = h := by ring
  have hh : 0 ≤ h := by linarith
  have hT : 0 ≤ T := h0.trans (h1.trans h2)
  have hV : 0 ≤ ‖z.2‖ + B * T := add_nonneg (norm_nonneg _) (mul_nonneg (NNReal.coe_nonneg B) hT)
  set P := scheme F h k z with hP
  set Q := Φ ((k : ℝ) * h) z with hQ
  set Q' := Φ (((k : ℝ) + 1) * h) z with hQ'
  have e1 : (scheme F h (k + 1) z).1 = P.1 + h • P.2 := by
    rw [scheme_succ]; rfl
  have e2 : (scheme F h (k + 1) z).2 = P.2 + kickG F h k (scheme F h (k + 1) z).1 := by
    rw [e1, scheme_succ]; rfl
  have tay := pos_taylor hI hE hB z h0 h1 h2
  rw [hs] at tay
  have hx : ‖(scheme F h (k + 1) z).1 - Q'.1‖ ≤ ‖P.1 - Q.1‖ + h * ‖P.2 - Q.2‖ + B * h * h := by
    rw [e1]
    have : P.1 + h • P.2 - Q'.1 = (P.1 - Q.1) + h • (P.2 - Q.2) - (Q'.1 - Q.1 - h • Q.2) := by
      rw [smul_sub]; abel
    rw [this]
    have n1 := norm_sub_le ((P.1 - Q.1) + h • (P.2 - Q.2)) (Q'.1 - Q.1 - h • Q.2)
    have n2 := norm_add_le (P.1 - Q.1) (h • (P.2 - Q.2))
    rw [norm_smul, Real.norm_of_nonneg hh] at n2
    linarith
  refine ⟨hx, ?_⟩
  have kick := vel_kick hI hE hLip hB hmeas z h0 h1 h2 Q'.1
    (M := (‖z.2‖ + B * T) * h) (fun r hr => by
      have := pos_sub hI hE hB z (h0.trans hr.1) hr.2 h2
      rw [norm_sub_rev]
      calc ‖Q'.1 - (Φ r z).1‖ ≤ (‖z.2‖ + B * T) * (((k : ℝ) + 1) * h - r) := this
        _ ≤ (‖z.2‖ + B * T) * h := mul_le_mul_of_nonneg_left (by linarith [hr.1]) hV)
  rw [hs] at kick
  have kick' : ‖Q'.2 - Q.2 - kickG F h k Q'.1‖ ≤ L * ((‖z.2‖ + B * T) * h) * h := kick
  have lip := kickG_lipschitz hLip hB hmeas h0 h1 h2 (scheme F h (k + 1) z).1 Q'.1
  rw [hs] at lip
  rw [e2]
  set X := (scheme F h (k + 1) z).1
  have : P.2 + kickG F h k X - Q'.2 =
      (P.2 - Q.2) + (kickG F h k X - kickG F h k Q'.1) - (Q'.2 - Q.2 - kickG F h k Q'.1) := by
    abel
  rw [this]
  have n1 := norm_sub_le ((P.2 - Q.2) + (kickG F h k X - kickG F h k Q'.1))
    (Q'.2 - Q.2 - kickG F h k Q'.1)
  have n2 := norm_add_le (P.2 - Q.2) (kickG F h k X - kickG F h k Q'.1)
  linarith

/-- Discrete Gronwall for the Lie–Trotter scheme. -/
theorem ischeme_err {L B : ℝ≥0}
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (hmeas : ∀ x, AEStronglyMeasurable (fun t => F t x) (volume.restrict (Icc (0 : ℝ) T)))
    (hΦ0 : ∀ z, Φ 0 z = z)
    (hI : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun u => ((Φ u z).2, F u (Φ u z).1)) volume 0 t)
    (hE : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, Φ t z = z + ∫ u in (0 : ℝ)..t, ((Φ u z).2, F u (Φ u z).1))
    (z : Phase d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {n : ℕ} (hn : 0 < n) :
    ∀ k ≤ n, ‖(scheme F (t / n) k z).1 - (Φ ((k : ℝ) * (t / n)) z).1‖
        + ‖(scheme F (t / n) k z).2 - (Φ ((k : ℝ) * (t / n)) z).2‖ ≤
      (B + L * B * T + L * (‖z.2‖ + B * T)) * (t / n) * (t / n) * k *
        (1 + (1 + L + L * T) * (t / n)) ^ k := by
  set h := t / n with hhdef
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : 0 ≤ h := div_nonneg ht.1 hn'.le
  have hhT : h ≤ T := by
    calc h ≤ t := div_le_self ht.1 (by exact_mod_cast hn)
      _ ≤ T := ht.2
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hL := NNReal.coe_nonneg L
  have hBn := NNReal.coe_nonneg B
  have hV : 0 ≤ ‖z.2‖ + B * T := add_nonneg (norm_nonneg _) (mul_nonneg hBn hT)
  set A : ℝ := 1 + L + L * T with hA
  set D : ℝ := B + L * B * T + L * (‖z.2‖ + B * T) with hD
  have hA0 : 0 ≤ A := by positivity
  have hD0 : 0 ≤ D := by positivity
  intro k
  induction k with
  | zero =>
    intro _
    simp [scheme, hΦ0]
  | succ k ih =>
    intro hk
    obtain ⟨h0, h1, h2⟩ := step_mem ht hn (Nat.lt_of_succ_le hk)
    have ih := ih (Nat.le_of_succ_le hk)
    obtain ⟨hx, hv⟩ := ischeme_err_step hLip hB hmeas hΦ0 hI hE z h0 h1 h2
    push_cast
    set ex := ‖(scheme F h k z).1 - (Φ ((k : ℝ) * h) z).1‖
    set ev := ‖(scheme F h k z).2 - (Φ ((k : ℝ) * h) z).2‖
    set ex' := ‖(scheme F h (k + 1) z).1 - (Φ (((k : ℝ) + 1) * h) z).1‖
    set ev' := ‖(scheme F h (k + 1) z).2 - (Φ (((k : ℝ) + 1) * h) z).2‖
    have hex : 0 ≤ ex := norm_nonneg _
    have hev : 0 ≤ ev := norm_nonneg _
    have i1 : ex' * (L * h) ≤ (ex + h * ev + B * h * h) * (L * h) :=
      mul_le_mul_of_nonneg_right hx (by positivity)
    have i2 : L * h * ev * h ≤ L * h * ev * T := mul_le_mul_of_nonneg_left hhT (by positivity)
    have i3 : L * B * h * h * h ≤ L * B * h * h * T :=
      mul_le_mul_of_nonneg_left hhT (by positivity)
    have i4 : 0 ≤ h * ex * (1 + L * T) := by positivity
    have i5 : 0 ≤ L * h * ev := by positivity
    have hrec : ex' + ev' ≤ (1 + A * h) * (ex + ev) + D * h * h := by
      rw [hA, hD]; linarith
    have hq : 1 ≤ 1 + A * h := by nlinarith
    have hpow : 1 ≤ (1 + A * h) ^ (k + 1) := one_le_pow₀ hq
    have hDh : 0 ≤ D * h * h := by positivity
    calc ex' + ev' ≤ (1 + A * h) * (ex + ev) + D * h * h := hrec
      _ ≤ (1 + A * h) * (D * h * h * k * (1 + A * h) ^ k) + D * h * h * (1 + A * h) ^ (k + 1) := by
          exact add_le_add (mul_le_mul_of_nonneg_left ih (by positivity))
            (le_mul_of_one_le_right hDh hpow)
      _ = D * h * h * ((k : ℝ) + 1) * (1 + A * h) ^ (k + 1) := by ring


/-- Pointwise convergence of the Lie–Trotter scheme to the flow. -/
theorem ischeme_tendsto {L B : ℝ≥0}
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (hmeas : ∀ x, AEStronglyMeasurable (fun t => F t x) (volume.restrict (Icc (0 : ℝ) T)))
    (hΦ0 : ∀ z, Φ 0 z = z)
    (hI : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun u => ((Φ u z).2, F u (Φ u z).1)) volume 0 t)
    (hE : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, Φ t z = z + ∫ u in (0 : ℝ)..t, ((Φ u z).2, F u (Φ u z).1))
    (z : Phase d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Tendsto (fun n : ℕ => scheme F (t / ((n : ℝ) + 1)) (n + 1) z) atTop (𝓝 (Φ t z)) := by
  set A : ℝ := 1 + L + L * T with hA
  set D : ℝ := B + L * B * T + L * (‖z.2‖ + B * T) with hD
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hA0 : 0 ≤ A := by positivity
  have hD0 : 0 ≤ D := by
    have : 0 ≤ ‖z.2‖ + B * T := by positivity
    positivity
  have key : ∀ n : ℕ, ‖scheme F (t / ((n : ℝ) + 1)) (n + 1) z - Φ t z‖ ≤
      (D * t * t * Real.exp (A * t)) * (1 / ((n : ℝ) + 1)) := by
    intro n
    have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have e := ischeme_err hLip hB hmeas hΦ0 hI hE z ht (n := n + 1) (Nat.succ_pos n) (n + 1) le_rfl
    push_cast at e
    have ec : ((n : ℝ) + 1) * (t / ((n : ℝ) + 1)) = t := by field_simp
    rw [ec] at e
    set h := t / ((n : ℝ) + 1) with hh
    have hh0 : 0 ≤ h := div_nonneg ht.1 hN.le
    have hq : (1 + A * h) ^ (n + 1) ≤ Real.exp (A * t) := by
      calc (1 + A * h) ^ (n + 1) ≤ (Real.exp (A * h)) ^ (n + 1) := by
            gcongr
            linarith [Real.add_one_le_exp (A * h)]
        _ = Real.exp (((n + 1 : ℕ) : ℝ) * (A * h)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (A * t) := by
            congr 1; push_cast; rw [hh]; field_simp
    have hnorm : ‖scheme F h (n + 1) z - Φ t z‖ ≤
        ‖(scheme F h (n + 1) z).1 - (Φ t z).1‖ + ‖(scheme F h (n + 1) z).2 - (Φ t z).2‖ :=
      norm_prod_le_iff.2 ⟨le_add_of_nonneg_right (norm_nonneg _),
        le_add_of_nonneg_left (norm_nonneg _)⟩
    calc ‖scheme F h (n + 1) z - Φ t z‖ ≤ _ := hnorm
      _ ≤ D * h * h * ((n : ℝ) + 1) * (1 + A * h) ^ (n + 1) := e
      _ ≤ D * h * h * ((n : ℝ) + 1) * Real.exp (A * t) := by gcongr
      _ = (D * t * t * Real.exp (A * t)) * (1 / ((n : ℝ) + 1)) := by
          rw [hh]; field_simp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) key ?_
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
    (D * t * t * Real.exp (A * t))

/-- A:charFlow (shared transport node, part 1). The characteristic flow from time zero of the
field `(x, v) ↦ (v, F t x)` on `[0,T]`, with `F t` uniformly Lipschitz and bounded and
`t ↦ F t x` measurable on `[0,T]`, is continuous, injective and Lebesgue-measure-preserving at
every `t ∈ [0,T]` (the field is divergence free: `∇_x · v + ∇_v · F t x = 0`; l.8649-8650
"invertible and preserve volume by zero divergence"). -/
theorem measurePreserving_core {d : ℕ} {T : ℝ} {F : ℝ → Pos d → Pos d} {L B : ℝ≥0}
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (hmeas : ∀ x, AEStronglyMeasurable (fun t => F t x) (volume.restrict (Icc (0 : ℝ) T)))
    {Φ : ℝ → Phase d → Phase d} (hΦ0 : ∀ z, Φ 0 z = z)
    (hI : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun u => ((Φ u z).2, F u (Φ u z).1)) volume 0 t)
    (hE : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, Φ t z = z + ∫ u in (0 : ℝ)..t, ((Φ u z).2, F u (Φ u z).1)) :
    ∀ t ∈ Icc (0 : ℝ) T, Continuous (Φ t) ∧ Function.Injective (Φ t) ∧
      MeasurePreserving (Φ t) volume volume := by
  intro t ht
  have hc := flow_continuous hI hE hLip hB ht
  refine ⟨hc, flow_injective hI hE hLip hB ht, hc.measurable, ?_⟩
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hBn := NNReal.coe_nonneg B
  have hBtt : (B : ℝ) * t * t ≤ B * T * T :=
    mul_le_mul (mul_le_mul_of_nonneg_left ht.2 hBn) ht.2 ht.1 (by positivity)
  have dispΦ : ∀ z, ‖(Φ t z).2 - z.2‖ ≤ B * T ∧ ‖(Φ t z).1 - z.1 - t • z.2‖ ≤ B * T * T := by
    intro z
    have v := vel_sub hI hE hB z le_rfl ht.1 ht.2
    have x := pos_taylor hI hE hB z le_rfl ht.1 ht.2
    rw [hΦ0, sub_zero] at v x
    exact ⟨v.trans (mul_le_mul_of_nonneg_left ht.2 hBn), x.trans hBtt⟩
  have hmp : ∀ n : ℕ, MeasurePreserving (scheme F (t / ((n : ℝ) + 1)) (n + 1))
      (volume : Measure (Phase d)) volume := by
    intro n
    have := scheme_measurePreserving hLip hB hmeas ht (n := n + 1) (Nat.succ_pos n) (n + 1) le_rfl
    push_cast at this
    exact this
  have dispS : ∀ n : ℕ, ∀ z, ‖(scheme F (t / ((n : ℝ) + 1)) (n + 1) z).2 - z.2‖ ≤ B * T ∧
      ‖(scheme F (t / ((n : ℝ) + 1)) (n + 1) z).1 - z.1 - t • z.2‖ ≤ B * T * T := by
    intro n z
    have e := scheme_disp hB z ht (n := n + 1) (Nat.succ_pos n) (n + 1) le_rfl
    push_cast at e
    have ec : ((n : ℝ) + 1) * (t / ((n : ℝ) + 1)) = t := by field_simp
    rw [ec] at e
    exact ⟨e.1.trans (mul_le_mul_of_nonneg_left ht.2 hBn), e.2.trans hBtt⟩
  have ball_pre : ∀ M : Phase d → Phase d,
      (∀ z, ‖(M z).2 - z.2‖ ≤ B * T ∧ ‖(M z).1 - z.1 - t • z.2‖ ≤ B * T * T) →
      ∀ R : ℝ, M ⁻¹' Metric.closedBall 0 R ⊆
        Metric.closedBall 0 (R + B * T + T * (R + B * T) + B * T * T) := by
    intro M hM R z hz
    simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right] at hz ⊢
    exact norm_le_of_near_shear ht.1 ht.2 hBn (hM z).1 (hM z).2 hz
  have : IsFiniteMeasureOnCompacts (Measure.map (Φ t) (volume : Measure (Phase d))) :=
    ⟨fun K hK => by
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
      rw [Measure.map_apply hc.measurable hK.measurableSet]
      exact (measure_mono ((preimage_mono hR).trans (ball_pre _ dispΦ R))).trans_lt
        measure_closedBall_lt_top⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro φ
  rw [integral_map hc.measurable.aemeasurable (map_continuous φ).aestronglyMeasurable]
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous (map_continuous φ)
  set R' := R + B * T + T * (R + B * T) + B * T * T with hR'
  have hdom : ∀ M : Phase d → Phase d,
      (∀ z, ‖(M z).2 - z.2‖ ≤ B * T ∧ ‖(M z).1 - z.1 - t • z.2‖ ≤ B * T * T) →
      ∀ z, ‖φ (M z)‖ ≤ (Metric.closedBall (0 : Phase d) R').indicator (fun _ => C) z := by
    intro M hM z
    by_cases hz : z ∈ Metric.closedBall (0 : Phase d) R'
    · rw [indicator_of_mem hz]; exact hC _
    · rw [indicator_of_notMem hz]
      have : M z ∉ tsupport φ := fun hm => hz (ball_pre M hM R (hR hm))
      rw [image_eq_zero_of_notMem_tsupport this, norm_zero]
  have hint : Integrable ((Metric.closedBall (0 : Phase d) R').indicator (fun _ => C)) volume :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  have lim := tendsto_integral_of_dominated_convergence _
    (F := fun (n : ℕ) z => φ (scheme F (t / ((n : ℝ) + 1)) (n + 1) z))
    (f := fun z => φ (Φ t z))
    (fun n => ((map_continuous φ).measurable.comp (hmp n).measurable).aestronglyMeasurable) hint
    (fun n => Eventually.of_forall (hdom _ (dispS n)))
    (Eventually.of_forall fun z =>
      ((map_continuous φ).tendsto _).comp (ischeme_tendsto hLip hB hmeas hΦ0 hI hE z ht))
  have heq : ∀ n : ℕ, ∫ z, φ (scheme F (t / ((n : ℝ) + 1)) (n + 1) z) = ∫ z, φ z := fun n => by
    rw [← integral_map (hmp n).measurable.aemeasurable (map_continuous φ).aestronglyMeasurable,
      (hmp n).map_eq]
  have lim2 : Tendsto (fun _ : ℕ => ∫ z, φ z) atTop (𝓝 (∫ z, φ (Φ t z))) := lim.congr heq
  exact tendsto_nhds_unique lim2 tendsto_const_nhds


end Copied

/-! ### (B1) and the discharge of `hmeas` for the class -/

/-- (B1) Integral-form measure preservation (analogue of `LaneA.charFlow_measurePreserving`, with
the integral-form flow hypotheses of `IsRieszCharSol`; no continuity hypothesis is needed). -/
theorem intFlow_measurePreserving {L B : ℝ≥0}
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
    (hmeas : ∀ x, AEStronglyMeasurable (fun t => F t x) (volume.restrict (Icc (0 : ℝ) T)))
    (hint : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun u => ((Φ u z).2, F u (Φ u z).1)) volume 0 t)
    (heq : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, Φ t z = z + ∫ u in (0 : ℝ)..t, ((Φ u z).2, F u (Φ u z).1)) :
    ∀ t ∈ Icc (0 : ℝ) T, Continuous (Φ t) ∧ Function.Injective (Φ t) ∧
      MeasurePreserving (Φ t) volume volume := fun t ht =>
  measurePreserving_core hLip hB hmeas (fun z => flow_zero hint heq z (ht.1.trans ht.2)) hint heq t ht

theorem measurable_rieszForce (s : ℝ) : Measurable (rieszForce (d := d) s) := by
  unfold rieszForce
  exact (measurable_norm.pow_const _).inv.smul measurable_id

/-- Discharge of `hmeas` for the `IsRieszCharSol` class: `t ↦ rieszField s ρ_t x` is
a.e.-strongly measurable on `[0,T]`. -/
theorem rieszCharSol_force_meas {s : ℝ} {f₀ : Phase d → ℝ} (hsol : IsRieszCharSol s f₀ T Φ)
    (x : Pos d) :
    AEStronglyMeasurable (fun t => rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x)
      (volume.restrict (Icc (0 : ℝ) T)) := by
  rcases lt_or_ge T 0 with hT | hT
  · rw [Icc_eq_empty (by linarith), Measure.restrict_empty]; exact aestronglyMeasurable_zero_measure _
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀ : Measure (Phase d),
      μ₀ = volume.withDensity (fun z => ENNReal.ofReal (f₀ z)) := ⟨_, rfl⟩
  have : SFinite μ₀ := by rw [hμ₀]; infer_instance
  have hc : Continuous fun p : ℝ × Phase d => Φ (projIcc 0 T hT p.1) p.2 :=
    hsol.flow_continuous.comp_continuous
      ((continuous_subtype_val.comp ((continuous_projIcc (h := hT)).comp continuous_fst)).prodMk
        continuous_snd)
      (fun p => ⟨(projIcc 0 T hT p.1).2, mem_univ _⟩)
  have hg : StronglyMeasurable
      (fun p : ℝ × Phase d => rieszForce s (x - (Φ (projIcc 0 T hT p.1) p.2).1)) :=
    ((measurable_rieszForce s).comp
      (measurable_const.sub (measurable_fst.comp hc.measurable))).stronglyMeasurable
  have hG := hg.integral_prod_right' (ν := μ₀)
  refine hG.aestronglyMeasurable.congr ?_
  refine (ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_
  have hΦc : Continuous (Φ t) :=
    hsol.flow_continuous.comp_continuous (continuous_const.prodMk continuous_id)
      (fun z => (⟨ht, mem_univ z⟩ : (t, z) ∈ Icc 0 T ×ˢ univ))
  have hm1 : AEStronglyMeasurable (fun y : Pos d => rieszForce s (x - y))
      ((μ₀.map (Φ t)).map Prod.fst) :=
    ((measurable_rieszForce s).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun p : Phase d => rieszForce s (x - p.1)) (μ₀.map (Φ t)) :=
    ((measurable_rieszForce s).comp (measurable_const.sub measurable_fst)).aestronglyMeasurable
  have e1 := integral_map (μ := μ₀.map (Φ t)) measurable_fst.aemeasurable hm1
  have e2 := integral_map (μ := μ₀) hΦc.aemeasurable hm2
  have e0 : (fun z => rieszForce s (x - (Φ (projIcc 0 T hT t) z).1)) =
      fun z => rieszForce s (x - (Φ t z).1) := by
    rw [projIcc_of_mem hT ht]
  calc (∫ z, rieszForce s (x - (Φ (projIcc 0 T hT (t, z).1) (t, z).2).1) ∂μ₀)
      = ∫ z, rieszForce s (x - (Φ t z).1) ∂μ₀ := congrArg (fun f => ∫ z, f z ∂μ₀) e0
    _ = ∫ y, rieszForce s (x - y) ∂((μ₀.map (Φ t)).map Prod.fst) := by rw [e1, e2]
    _ = _ := by rw [hμ₀]; rfl

end KineticRiesz.Impl.IntFlow
