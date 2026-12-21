module

public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Impl.LaneN.Packet.Section0
public import KineticRiesz.Impl.LaneN.Packet.Section0b
public import KineticRiesz.Impl.LaneP.IbpCompS0
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # lem:packet S-B5 helper layer (lane P): derivatives of a convolution with a smooth kernel
For `b` continuous with compact support and `F` smooth (all orders, no bound on `F` or on its derivatives beyond smoothness),
`G x = ∫ t, b t * F (x - t)` is smooth and `∂_{i_1}⋯∂_{i_k} G x = ∫ t, b t * (∂_{i_1}⋯∂_{i_k} F)(x - t)`
(`pdList_conv_smooth`).  Also `pdList (List.ofFn i) f x = iteratedFDeriv ℝ k f x (fun j => e_{i_j})` and additivity of `pdList`.
Localisation: `F` is replaced by `χ F` for a bump `χ = 1` on the relevant ball, so that Mathlib's compactly-supported convolution
calculus applies.  No hypothesis beyond the stated ones. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneP.ConvDeriv

open MeasureTheory Metric Set Filter Topology KineticRiesz.Impl.LaneN.Packet
open scoped Convolution

variable {d : ℕ}

/-- A compactly supported function vanishes outside a closed ball of radius `Rb ≥ 0`. -/
theorem exists_radius {b : Pos d → ℝ} (hbc : HasCompactSupport b) :
    ∃ Rb : ℝ, 0 ≤ Rb ∧ ∀ t : Pos d, Rb < ‖t‖ → b t = 0 := by
  obtain ⟨R, hR⟩ := hbc.isCompact.isBounded.subset_closedBall (0 : Pos d)
  refine ⟨max R 0, le_max_right _ _, fun t ht => ?_⟩
  by_contra hne
  have h1 : t ∈ tsupport b := subset_tsupport _ hne
  have h2 := hR h1
  rw [mem_closedBall_zero_iff] at h2
  exact absurd (lt_of_le_of_lt h2 (lt_of_le_of_lt (le_max_left R 0) ht)) (lt_irrefl _)

/-- The bump used for localisation. -/
noncomputable def locBump (ρ : ℝ) (hρ : 0 < ρ) : ContDiffBump (0 : Pos d) :=
  ⟨ρ, ρ + 1, hρ, by linarith⟩

theorem locBump_one {ρ : ℝ} (hρ : 0 < ρ) {z : Pos d} (hz : ‖z‖ < ρ) : (locBump ρ hρ : Pos d → ℝ) z = 1 := by
  refine (locBump ρ hρ).one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff]
  exact hz.le

theorem locBump_eventually_one {ρ : ℝ} (hρ : 0 < ρ) {z : Pos d} (hz : ‖z‖ < ρ) :
    (locBump ρ hρ : Pos d → ℝ) =ᶠ[𝓝 z] fun _ => 1 := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
  exact locBump_one hρ hw

/-- Common setup: radius `ρ` such that `b t ≠ 0` and `x ∈ ball x₀ 1` give `‖x - t‖ < ρ - 1`... we use `‖x - t‖ < ρ`. -/
theorem norm_sub_lt {x₀ x t : Pos d} {Rb : ℝ} (hx : x ∈ ball x₀ 1) (ht : ‖t‖ ≤ Rb) :
    ‖x - t‖ < ‖x₀‖ + Rb + 1 := by
  rw [mem_ball_iff_norm] at hx
  have h1 := norm_sub_norm_le x x₀
  have h2 := norm_sub_le x t
  linarith

theorem contDiff_conv_smooth {b F : Pos d → ℝ} (hbc : HasCompactSupport b) (hb : Continuous b) {n : ℕ}
    (hF : ContDiff ℝ n F) :
    ContDiff ℝ n (fun x : Pos d => ∫ t, b t * F (x - t)) := by
  obtain ⟨Rb, hRb0, hRb⟩ := exists_radius hbc
  rw [contDiff_iff_contDiffAt]
  intro x₀
  have hρ : 0 < ‖x₀‖ + Rb + 1 := by positivity
  set χ := locBump (‖x₀‖ + Rb + 1) hρ with hχ
  have hloc : LocallyIntegrable b volume := hb.locallyIntegrable
  have hF' : ContDiff ℝ (n : ℕ∞) (fun t => χ t * F t) := χ.contDiff.mul (by exact_mod_cast hF)
  have hc' : HasCompactSupport (fun t => χ t * F t) := χ.hasCompactSupport.mul_right
  have hconv := hc'.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hloc hF'
  have hconv' : ContDiffAt ℝ n (b ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      (fun t => χ t * F t)) x₀ := by
    exact_mod_cast hconv.contDiffAt
  refine hconv'.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
  rw [convolution_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [ContinuousLinearMap.mul_apply']
  by_cases ht : ‖t‖ ≤ Rb
  · rw [locBump_one hρ (norm_sub_lt hx ht), one_mul]
  · rw [hRb t (not_le.1 ht)]; simp

theorem hasFDerivAt_conv_smooth {b F : Pos d → ℝ} (hbc : HasCompactSupport b) (hb : Continuous b)
    (hF : ContDiff ℝ 1 F) (x₀ : Pos d) :
    HasFDerivAt (fun x : Pos d => ∫ t, b t * F (x - t)) (∫ t, b t • fderiv ℝ F (x₀ - t)) x₀ := by
  obtain ⟨Rb, hRb0, hRb⟩ := exists_radius hbc
  have hρ : 0 < ‖x₀‖ + Rb + 1 := by positivity
  set χ := locBump (‖x₀‖ + Rb + 1) hρ with hχ
  have hloc : LocallyIntegrable b volume := hb.locallyIntegrable
  have hF' : ContDiff ℝ 1 (fun t => χ t * F t) := χ.contDiff.mul hF
  have hc' : HasCompactSupport (fun t => χ t * F t) := χ.hasCompactSupport.mul_right
  have hconv := hc'.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hloc hF' x₀
  refine HasFDerivAt.congr_of_eventuallyEq ?_ (f := b ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      (fun t => χ t * F t)) ?_
  · convert hconv using 1
    rw [convolution_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [ContinuousLinearMap.precompR_apply]
    by_cases ht : ‖t‖ ≤ Rb
    · have hlt : ‖x₀ - t‖ < ‖x₀‖ + Rb + 1 := by
        have := norm_sub_le x₀ t
        linarith
      have hev : (fun w => χ w * F w) =ᶠ[𝓝 (x₀ - t)] F := by
        filter_upwards [locBump_eventually_one hρ hlt] with w hw
        rw [hw, one_mul]
      rw [hev.fderiv_eq]
      ext v
      simp
    · rw [hRb t (not_le.1 ht)]; simp
  · filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
    rw [convolution_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [ContinuousLinearMap.mul_apply']
    by_cases ht : ‖t‖ ≤ Rb
    · rw [locBump_one hρ (norm_sub_lt hx ht), one_mul]
    · rw [hRb t (not_le.1 ht)]; simp


theorem pd_conv_smooth {b F : Pos d → ℝ} (hbc : HasCompactSupport b) (hb : Continuous b)
    (hF : ContDiff ℝ 1 F) (l : Fin d) (x : Pos d) :
    pd l (fun x : Pos d => ∫ t, b t * F (x - t)) x = ∫ t, b t * pd l F (x - t) := by
  unfold pd
  rw [(hasFDerivAt_conv_smooth hbc hb hF x).fderiv]
  have hc : Continuous (fun t => b t • fderiv ℝ F (x - t)) :=
    hb.smul ((hF.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id))
  have hcs : HasCompactSupport (fun t => b t • fderiv ℝ F (x - t)) :=
    HasCompactSupport.intro hbc.isCompact (fun t ht => by
      simp [image_eq_zero_of_notMem_tsupport ht])
  have hint : Integrable (fun t => b t • fderiv ℝ F (x - t)) := hc.integrable_of_hasCompactSupport hcs
  rw [ContinuousLinearMap.integral_apply hint]
  simp

theorem pdList_conv_smooth {b F : Pos d → ℝ} (hbc : HasCompactSupport b) (hb : Continuous b)
    (hF : ∀ n : ℕ, ContDiff ℝ n F) :
    ∀ (l : List (Fin d)) (x : Pos d),
      pdList l (fun x : Pos d => ∫ t, b t * F (x - t)) x = ∫ t, b t * pdList l F (x - t)
  | [], _ => rfl
  | i :: l, x => by
      have ih : pdList l (fun x : Pos d => ∫ t, b t * F (x - t)) =
          fun x => ∫ t, b t * pdList l F (x - t) := funext (pdList_conv_smooth hbc hb hF l)
      have hFl : ContDiff ℝ 1 (pdList l F) := by
        have := KineticRiesz.Impl.LaneP.IbpCompS0.contDiff_pdList l F 1 (hF _)
        simpa using this
      show pd i (pdList l (fun x : Pos d => ∫ t, b t * F (x - t))) x = _
      rw [ih]
      exact pd_conv_smooth hbc hb hFl i x

theorem pdList_ofFn_eq : ∀ (n : ℕ) (i : Fin n → Fin d) (f : Pos d → ℝ), ContDiff ℝ n f →
    ∀ x : Pos d, pdList (List.ofFn i) f x = iteratedFDeriv ℝ n f x (fun j => eV (i j))
  | 0, i, f, _, x => by simp [pdList]
  | n + 1, i, f, hf, x => by
      rw [List.ofFn_succ]
      have ih : pdList (List.ofFn fun j : Fin n => i j.succ) f =
          fun y => iteratedFDeriv ℝ n f y (fun j => eV (i j.succ)) :=
        funext (pdList_ofFn_eq n (fun j => i j.succ) f
          (hf.of_le (by exact_mod_cast Nat.le_succ n)))
      show pd (i 0) (pdList (List.ofFn fun j : Fin n => i j.succ) f) x = _
      rw [ih]
      have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
        (hf.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)) x
      unfold pd
      rw [fderiv_continuousMultilinear_apply_const_apply hd, iteratedFDeriv_succ_apply_left]
      rfl

theorem pdList_add : ∀ (l : List (Fin d)) (f g : Pos d → ℝ), ContDiff ℝ (l.length : ℕ) f →
    ContDiff ℝ (l.length : ℕ) g →
    pdList l (fun x => f x + g x) = fun x => pdList l f x + pdList l g x
  | [], _, _, _, _ => rfl
  | i :: l, f, g, hf, hg => by
      have hf' : ContDiff ℝ (l.length : ℕ) f := hf.of_le (by exact_mod_cast Nat.le_succ _)
      have hg' : ContDiff ℝ (l.length : ℕ) g := hg.of_le (by exact_mod_cast Nat.le_succ _)
      have ih := pdList_add l f g hf' hg'
      have hpf : ContDiff ℝ 1 (pdList l f) := by
        have := KineticRiesz.Impl.LaneP.IbpCompS0.contDiff_pdList l f 1 (by simpa using hf)
        simpa using this
      have hpg : ContDiff ℝ 1 (pdList l g) := by
        have := KineticRiesz.Impl.LaneP.IbpCompS0.contDiff_pdList l g 1 (by simpa using hg)
        simpa using this
      funext x
      show pd i (pdList l (fun x => f x + g x)) x = pd i (pdList l f) x + pd i (pdList l g) x
      rw [ih]
      unfold pd
      have e : fderiv ℝ (fun y => pdList l f y + pdList l g y) x =
          fderiv ℝ (pdList l f) x + fderiv ℝ (pdList l g) x :=
        ((hpf.differentiable one_ne_zero x).hasFDerivAt.add
          (hpg.differentiable one_ne_zero x).hasFDerivAt).fderiv
      rw [e]
      rfl

end KineticRiesz.Impl.LaneP.ConvDeriv

end
