module

public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Impl.LaneH.Packet.Scalar
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Lane N checked helper: lem:packet S-C1 (Dirichlet Green representation, source l.7391-7396)
Author: worker-N (Haiku 5.5, xhigh), 2026-12-15. Reviewer: J. Integration owner: H.
Statement (exact, from Workers/H/notes/P12_P16_SPLIT.txt, item S-C1):
  `g` continuous on `[0,τ]`, `Z` of class C^2 on `[0,τ]` with `Z'' = g` there, `Z 0 = x0`, `Z τ = x1`
  then `Z u = (1 - u/τ) x0 + (u/τ) x1 - ∫_0^τ G_τ(u,v) g(v) dv` for `u ∈ [0,τ]`,
  with `G_τ(u,v) = min u v * (τ - max u v) / τ`, `0 ≤ G_τ` and `G_τ ≤ τ - u`.
Proof: split the kernel at `v = u`, where it equals `(1-u/τ) v` on `[0,u]` and `(u/τ)(τ-v)` on `[u,τ]`;
integrate by parts twice on each piece (Z' is the antiderivative of g), then use FTC for Z.
Checked on its own bytes; the transitive dependency audit is in a separate probe. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneN.Packet

open Set MeasureTheory intervalIntegral Filter Topology

/-- Dirichlet Green kernel on `[0, τ]` (source l.7391-7396): `G_τ(u,v) = min u v * (τ - max u v) / τ`. -/
@[expose] noncomputable def greenKernel (τ u v : ℝ) : ℝ := min u v * (τ - max u v) / τ

/-- `G_τ ≥ 0` on `[0,τ]²`. -/
theorem greenKernel_nonneg {τ u v : ℝ} (hτ : 0 < τ) (hu : u ∈ Icc 0 τ) (hv : v ∈ Icc 0 τ) :
    0 ≤ greenKernel τ u v := by
  unfold greenKernel
  have h1 : 0 ≤ min u v := le_min hu.1 hv.1
  have h2 : 0 ≤ τ - max u v := by linarith [max_le hu.2 hv.2]
  exact div_nonneg (mul_nonneg h1 h2) hτ.le

/-- `G_τ ≤ τ - u` on `[0,τ]²`: this is the staged H node P4 (`green_le`), reused unchanged. -/
theorem greenKernel_le {τ u v : ℝ} (hτ : 0 < τ) (hu : u ∈ Icc 0 τ) (hv : v ∈ Icc 0 τ) :
    greenKernel τ u v ≤ τ - u :=
  KineticRiesz.Impl.LaneH.Packet.green_le hτ hu.1 hu.2 hv.1 hv.2

/-- S-C1 (`dirichlet_green`): the Dirichlet representation of a C^2 solution of `Z'' = g` on `[0,τ]`. -/
theorem dirichlet_green {d : ℕ} {τ : ℝ} (hτ : 0 < τ) {Z g : ℝ → Pos d} {x0 x1 : Pos d}
    (hZ : ContDiffOn ℝ 2 Z (Icc 0 τ)) (hg : ContinuousOn g (Icc 0 τ))
    (hZ'' : ∀ u ∈ Icc 0 τ, derivWithin (derivWithin Z (Icc 0 τ)) (Icc 0 τ) u = g u)
    (h0 : Z 0 = x0) (h1 : Z τ = x1) :
    ∀ u ∈ Icc 0 τ, Z u = (1 - u / τ) • x0 + (u / τ) • x1
      - ∫ v in (0 : ℝ)..τ, greenKernel τ u v • g v := by
  intro u hu
  have hIu : UniqueDiffOn ℝ (Icc (0 : ℝ) τ) := uniqueDiffOn_Icc hτ
  have hZ1c : ContDiffOn ℝ 1 (derivWithin Z (Icc 0 τ)) (Icc 0 τ) :=
    hZ.derivWithin hIu (by norm_num)
  set Z1 := derivWithin Z (Icc 0 τ) with hZ1def
  have hZ1cont : ContinuousOn Z1 (Icc 0 τ) := hZ1c.continuousOn
  have hZcont : ContinuousOn Z (Icc 0 τ) := hZ.continuousOn
  have hZd : ∀ x ∈ Ioo (0 : ℝ) τ, HasDerivAt Z (Z1 x) x := by
    intro x hx
    have hnhds : Icc (0 : ℝ) τ ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hdiff : DifferentiableAt ℝ Z x :=
      (hZ.differentiableOn (by norm_num)).differentiableAt hnhds
    rw [hZ1def, derivWithin_of_mem_nhds hnhds]
    exact hdiff.hasDerivAt
  have hZ1d : ∀ x ∈ Ioo (0 : ℝ) τ, HasDerivAt Z1 (g x) x := by
    intro x hx
    have hnhds : Icc (0 : ℝ) τ ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hdiff : DifferentiableAt ℝ Z1 x :=
      (hZ1c.differentiableOn (by norm_num)).differentiableAt hnhds
    have hd : deriv Z1 x = g x := by
      rw [← derivWithin_of_mem_nhds hnhds]
      exact hZ'' x (Ioo_subset_Icc_self hx)
    rw [← hd]
    exact hdiff.hasDerivAt
  have hsub : ∀ a b : ℝ, a ∈ Icc 0 τ → b ∈ Icc 0 τ → Ioo (min a b) (max a b) ⊆ Ioo 0 τ := by
    intro a b ha hb x hx
    exact ⟨lt_of_le_of_lt (le_min ha.1 hb.1) hx.1, lt_of_lt_of_le hx.2 (max_le ha.2 hb.2)⟩
  have hsubI : ∀ a b : ℝ, a ∈ Icc 0 τ → b ∈ Icc 0 τ → uIcc a b ⊆ Icc 0 τ :=
    fun a b ha hb => uIcc_subset_Icc ha hb
  have hu0 : 0 ≤ u := hu.1
  have huτ : u ≤ τ := hu.2
  have hU0 : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, hτ.le⟩
  have hUτ : τ ∈ Icc 0 τ := ⟨hτ.le, le_rfl⟩
  -- scalar bookkeeping: a = u/τ, so that (τ-u)/τ = 1 - a and a τ = u
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = u / τ := ⟨_, rfl⟩
  rw [← ha]
  have hat : a * τ = u := by rw [ha, div_mul_cancel₀ u hτ.ne']
  have hA : (τ - u) / τ = 1 - a := by rw [ha, sub_div, div_self hτ.ne']
  -- the kernel on the two pieces
  have hEq1 : EqOn (fun v => greenKernel τ u v • g v) (fun v => (1 - a) • (v • g v)) (uIcc 0 u) := by
    intro v hv
    rw [uIcc_of_le hu0] at hv
    show greenKernel τ u v • g v = (1 - a) • (v • g v)
    unfold greenKernel
    rw [min_eq_right hv.2, max_eq_left hv.2, smul_smul, ← hA]
    congr 1
    ring
  have hEq2 : EqOn (fun v => greenKernel τ u v • g v) (fun v => a • ((τ - v) • g v)) (uIcc u τ) := by
    intro v hv
    rw [uIcc_of_le huτ] at hv
    show greenKernel τ u v • g v = a • ((τ - v) • g v)
    unfold greenKernel
    rw [min_eq_left hv.1, max_eq_right hv.1, smul_smul, ha]
    congr 1
    ring
  -- splitting the integral at v = u
  have hGc : Continuous fun v : ℝ => greenKernel τ u v :=
    ((((continuous_const : Continuous fun _ : ℝ => u).min continuous_id).mul
      ((continuous_const : Continuous fun _ : ℝ => τ).sub
        (((continuous_const : Continuous fun _ : ℝ => u).max continuous_id)))).div_const τ)
  have hfc : ContinuousOn (fun v : ℝ => greenKernel τ u v • g v) (Icc 0 τ) :=
    hGc.continuousOn.smul hg
  have hI1 : IntervalIntegrable (fun v : ℝ => greenKernel τ u v • g v) volume 0 u :=
    (hfc.mono (hsubI 0 u hU0 hu)).intervalIntegrable
  have hI2 : IntervalIntegrable (fun v : ℝ => greenKernel τ u v • g v) volume u τ :=
    (hfc.mono (hsubI u τ hu hUτ)).intervalIntegrable
  have hsplit : ∫ v in (0 : ℝ)..τ, greenKernel τ u v • g v
      = (∫ v in (0 : ℝ)..u, greenKernel τ u v • g v) + ∫ v in u..τ, greenKernel τ u v • g v :=
    (intervalIntegral.integral_add_adjacent_intervals hI1 hI2).symm
  rw [hsplit, intervalIntegral.integral_congr hEq1, intervalIntegral.integral_congr hEq2,
    intervalIntegral.integral_smul, intervalIntegral.integral_smul]
  -- integration by parts on [0,u] (antiderivative of g is Z1)
  have hgi : ∀ a' b' : ℝ, a' ∈ Icc 0 τ → b' ∈ Icc 0 τ → IntervalIntegrable g volume a' b' :=
    fun a' b' ha' hb' => (hg.mono (hsubI a' b' ha' hb')).intervalIntegrable
  have hZ1i : ∀ a' b' : ℝ, a' ∈ Icc 0 τ → b' ∈ Icc 0 τ → IntervalIntegrable Z1 volume a' b' :=
    fun a' b' ha' hb' => (hZ1cont.mono (hsubI a' b' ha' hb')).intervalIntegrable
  have IBP1 : ∫ v in (0 : ℝ)..u, v • g v = u • Z1 u - ∫ v in (0 : ℝ)..u, Z1 v := by
    have h := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
      (continuous_id.continuousOn : ContinuousOn (fun v : ℝ => v) (uIcc 0 u))
      (hZ1cont.mono (hsubI 0 u hU0 hu))
      (fun x _ => hasDerivAt_id' x : ∀ x ∈ Ioo (min 0 u) (max 0 u), HasDerivAt (fun v : ℝ => v) (1 : ℝ) x)
      (fun x hx => hZ1d x (hsub 0 u hU0 hu hx))
      (intervalIntegrable_const)
      (hgi 0 u hU0 hu)
    simpa using h
  -- integration by parts on [u,τ] with the antiderivative τ - v
  have IBP2 : ∫ v in u..τ, (τ - v) • g v = -((τ - u) • Z1 u) + ∫ v in u..τ, Z1 v := by
    have h := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
      (Continuous.continuousOn (by fun_prop : Continuous fun v : ℝ => τ - v) :
        ContinuousOn (fun v : ℝ => τ - v) (uIcc u τ))
      (hZ1cont.mono (hsubI u τ hu hUτ))
      (fun x _ => (hasDerivAt_id' x).const_sub τ : ∀ x ∈ Ioo (min u τ) (max u τ), HasDerivAt (fun v : ℝ => τ - v) (-1 : ℝ) x)
      (fun x hx => hZ1d x (hsub u τ hu hUτ hx))
      (intervalIntegrable_const)
      (hgi u τ hu hUτ)
    simp only [sub_self, zero_smul, zero_sub, neg_one_smul, intervalIntegral.integral_neg] at h
    rw [h, sub_neg_eq_add]
  -- fundamental theorem of calculus for Z on [0,u] and [u,τ]
  have FTC1 : ∫ v in (0 : ℝ)..u, Z1 v = Z u - Z 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu0 (hZcont.mono (Icc_subset_Icc le_rfl huτ))
      (fun x hx => hZd x ⟨hx.1, lt_of_lt_of_le hx.2 huτ⟩) (hZ1i 0 u hU0 hu)
  have FTC2 : ∫ v in u..τ, Z1 v = Z τ - Z u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huτ (hZcont.mono (Icc_subset_Icc hu0 le_rfl))
      (fun x hx => hZd x ⟨lt_of_le_of_lt hu0 hx.1, hx.2⟩) (hZ1i u τ hu hUτ)
  -- assemble: the Z1 u terms cancel because a τ = u
  have hz : (a * τ - u) • Z1 u = 0 := by
    rw [sub_eq_zero.mpr hat, zero_smul]
  rw [IBP1, IBP2, FTC1, FTC2, h0, h1]
  have key : (1 - a) • x0 + a • x1 - ((1 - a) • (u • Z1 u - (Z u - x0))
      + a • (-((τ - u) • Z1 u) + (x1 - Z u))) = Z u + (a * τ - u) • Z1 u := by
    module
  rw [key, hz, add_zero]
