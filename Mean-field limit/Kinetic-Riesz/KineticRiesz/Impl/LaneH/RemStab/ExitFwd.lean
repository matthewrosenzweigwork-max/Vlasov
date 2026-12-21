module

public import KineticRiesz.Impl.LaneH.RemStab.WinConv
public import KineticRiesz.Impl.LaneH.RemStab.ExitHelp
public import KineticRiesz.Impl.LaneH.RemStab.MemberSupp
public import KineticRiesz.Impl.LaneH.RemStab.WqCont

/-! # Lane H checked helper: rem:stability node RS5, fork step F6e (the exit argument, forward half)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (rem:stability; PRD-H-R14a/R14b, conditions R14a-1, R14b-3, R14b-4).
Source: rem:stability l.9858-9882 ("choose a sequence ... up to first exit"; "This excludes exit by either the norms or the
support"); design Workers/H/notes/RS5_F6_plan.txt.
* `exit_fwd`: members `F j` on `[0, bj j]` (only `IsPerturbedRieszSol`, external fields with bounds `CXf` uniform in `j` and
  `‖X j‖ → 0`) eventually satisfy the low bounds `wq (d+2) m ρ(F j t) ≤ M` (`m = 1, 2, 3`) on all of `[0, bj j]`, for any `M` at
  least `1` above the reference values. This discharges the low-bound premises of RS4 (R14a-1) inside RS5.
Route. Good set `S j` = times up to which the low bounds hold. On `S j`: weighted bounds `A` (RS4 `stab_bounds`), phase convergence
(F5d `conv_window`, uniform over the good windows), density convergence (`density_close`) and of every derivative (`Interp`,
`interp_eventually` on `S j`), common support ball (F6b `flow_support`, lane A's `lemLocal_support`), hence
`wq ρ(F j t) ≤ wq ρ(f t) + 1/2 ≤ M - 1/2` uniformly on `S j` (R14b-4). Per `j`, the continuity exit (F6a `exit_cont`, with the
continuity of F6d `wq_cont_fwd`, R14b-3) gives the low bounds on all of `[0, bj j]`.
The premise `0 ≤ M` is internal (the caller's `M` is `1 +` a nonnegative bound). No frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.RemStab

open Set MeasureTheory Filter Topology
open KineticRiesz KineticRiesz.LaneA.LocalUniq KineticRiesz.Impl.LaneD.L4Mol KineticRiesz.Impl.LaneD.SpatialDecay

variable {d : ℕ}

/-- F6e. The exit argument, forward half. -/
theorem exit_fwd {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {κ a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s κ f₀ a b f) (hcpt : HasCompactSupport f₀)
    {CXf : ℕ → ℝ} (hCXf : ∀ j, 0 ≤ CXf j) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t ∈ Icc a b, ∀ m, 1 ≤ m → m ≤ 3 → wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (f t)) + 1 ≤ M)
    (bj : ℕ → ℝ) (hbj : ∀ j, 0 ≤ bj j ∧ bj j ≤ b) (X : ℕ → ℝ → Pos d → Pos d) (F : ℕ → ℝ → Phase d → ℝ)
    (hF : ∀ᶠ j in atTop, IsPerturbedRieszSol s κ (X j) f₀ 0 (bj j) (F j))
    (hXs : ∀ j, ∀ t ∈ Icc 0 (bj j), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (X j t))
    (hXc : ∀ j, ∀ k : ℕ,
      ContinuousOn (fun p : ℝ × Pos d => iteratedFDeriv ℝ k (X j p.1) p.2) (Icc 0 (bj j) ×ˢ univ))
    (hXb : ∀ j, ∀ k : ℕ, ∀ t ∈ Icc 0 (bj j), ∀ x, ‖iteratedFDeriv ℝ k (X j t) x‖ ≤ CXf k)
    (hX0 : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc 0 (bj j), ∀ x, ‖X j t x‖ ≤ ε) :
    ∀ᶠ j in atTop, ∀ t ∈ Icc 0 (bj j), ∀ m, 1 ≤ m → m ≤ 3 →
      wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (F j t)) ≤ M := by
  have hf1 : IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ a b f := hf
  have h0ab : (0 : ℝ) ∈ Icc a b := ⟨ha, hb⟩
  have hgd : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f₀ z‖ ≤ C := fun k L => by
    obtain ⟨C', hC'⟩ := hf1.decay k L
    exact ⟨C', fun z => by have := hC' 0 h0ab z k le_rfl; rwa [hf1.initial] at this⟩
  have hbT : b ≤ |a| + |b| := by linarith [le_abs_self b, abs_nonneg a]
  have hT0 : 0 ≤ |a| + |b| := by positivity
  -- RS4: uniform weighted bounds under the low bounds
  have hsb := fun i : ℕ => stab_bounds (d := d) (B := |a| + |b|) hs (abs_nonneg κ) hM0 hCXf hgd i
  choose A _ hA using hsb
  obtain ⟨Af, hAf⟩ := weight_all (d := d) hf1.decay
  have hfs : ∀ t ∈ Icc a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f t) := fun t ht => contDiff_slice ht hf1.smooth
  have hfdec : ∀ t ∈ Icc a b, ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f t) z‖ ≤ C :=
    fun t ht k L => by obtain ⟨C', hC'⟩ := hf1.decay k L; exact ⟨C', fun z => hC' t ht z k le_rfl⟩
  -- support radii
  obtain ⟨BF, C, -, -, hpkg⟩ := member_pkg (d := d) hs κ (|a| + |b|) A CXf
  obtain ⟨R0, hR0⟩ := hcpt.isCompact.isBounded.subset_closedBall (0 : Phase d)
  have hR0' : ∀ z, f₀ z ≠ 0 → ‖z‖ ≤ R0 := fun z hz => by
    have := hR0 (subset_tsupport _ hz)
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  obtain ⟨Rf, hRf⟩ := lemLocal_support s hs f₀ hcpt κ a b ha hb f hf
  set R := max (max (R0 + (R0 + BF * (|a| + |b|) + BF) * (|a| + |b|)) Rf) 0 with hRdef
  have hR0le : 0 ≤ R := le_max_right _ _
  have hfR : ∀ t ∈ Icc a b, ∀ z, f t z ≠ 0 → ‖z‖ ≤ R := fun t ht z hz => by
    have := hRf t ht (subset_tsupport _ hz)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
  -- the good set
  set S : ℕ → Set ℝ := fun j => {t | IsPerturbedRieszSol s κ (X j) f₀ 0 (bj j) (F j) ∧ t ∈ Icc 0 (bj j) ∧
    ∃ τ ∈ Icc t (bj j), ∀ u ∈ Icc 0 τ, ∀ m, 1 ≤ m → m ≤ 3 →
      wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (F j u)) ≤ M} with hSdef
  have htab : ∀ j, ∀ t ∈ S j, t ∈ Icc a b := fun j t htS =>
    ⟨ha.trans htS.2.1.1, htS.2.1.2.trans (hbj j).2⟩
  have hwin : ∀ j, ∀ t ∈ S j, ∃ τ, t ∈ Icc 0 τ ∧ 0 ≤ τ ∧ τ ≤ bj j ∧
      IsPerturbedRieszSol s κ (X j) f₀ 0 τ (F j) ∧
      (∀ u ∈ Icc 0 τ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (X j u)) ∧
      (∀ k : ℕ, ContinuousOn (fun p : ℝ × Pos d => iteratedFDeriv ℝ k (X j p.1) p.2) (Icc 0 τ ×ˢ univ)) ∧
      (∀ k : ℕ, ∀ u ∈ Icc 0 τ, ∀ x, ‖iteratedFDeriv ℝ k (X j u) x‖ ≤ CXf k) ∧
      (∀ u ∈ Icc 0 τ, ∀ i : ℕ, ∀ y, ‖iteratedFDeriv ℝ i (F j u) y‖ ≤
        A i * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)))) := by
    rintro j t ⟨hFj, ht, τ, hτ, hlow⟩
    have hsub : Icc 0 τ ⊆ Icc 0 (bj j) := Icc_subset_Icc le_rfl hτ.2
    have hτ0 : 0 ≤ τ := ht.1.trans hτ.1
    have hFτ := perturbed_restrict hFj le_rfl hτ.2
    have hXs' : ∀ u ∈ Icc 0 τ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (X j u) := fun u hu => hXs j u (hsub hu)
    have hXc' : ∀ k : ℕ, ContinuousOn (fun p : ℝ × Pos d => iteratedFDeriv ℝ k (X j p.1) p.2)
        (Icc 0 τ ×ˢ univ) := fun k => (hXc j k).mono (prod_mono hsub subset_rfl)
    have hXb' : ∀ k : ℕ, ∀ u ∈ Icc 0 τ, ∀ x, ‖iteratedFDeriv ℝ k (X j u) x‖ ≤ CXf k :=
      fun k u hu x => hXb j k u (hsub hu) x
    refine ⟨τ, ⟨ht.1, hτ.1⟩, hτ0, hτ.2, hFτ, hXs', hXc', hXb', fun u hu i y => ?_⟩
    exact hA i 0 τ (by linarith) le_rfl hτ0 (hτ.2.trans ((hbj j).2.trans hbT)) hFτ hXs' hXc' hXb' le_rfl hlow
      u hu i le_rfl y
  have hSA : ∀ j, ∀ t ∈ S j, ∀ i : ℕ, ∀ y, ‖iteratedFDeriv ℝ i (F j t) y‖ ≤
      A i * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))) := fun j t htS => by
    obtain ⟨τ, htτ, -, -, -, -, -, -, hAτ⟩ := hwin j t htS
    exact hAτ t htτ
  have hSR : ∀ j, ∀ t ∈ S j, ∀ z, F j t z ≠ 0 → ‖z‖ ≤ R := fun j t htS z hz => by
    obtain ⟨τ, htτ, hτ0, hτb, hFτ, hXs', hXc', hXb', hAτ⟩ := hwin j t htS
    obtain ⟨Y, Yi, hFlJ, hFlb, -, hYJ, -, hYeq, hinv, -, -, hgY⟩ :=
      hpkg hτ0 (by linarith) (hτb.trans ((hbj j).2.trans hbT)) hFτ hXs' hXc' hXb' hAτ
    have hB0 : ∀ σ x, ‖κ • rieszFieldSmooth s (F j (tclamp 0 τ σ)) x + X j (tclamp 0 τ σ) x‖ ≤ BF := fun σ x => by
      have := hFlb σ x 0 (by norm_num)
      rwa [norm_iteratedFDeriv_zero] at this
    have h := flow_support (T := |a| + |b|) (R0 := R0) hFlJ.continuous hYJ.continuous hYeq hinv hB0 hgY
      ⟨le_rfl, hτ0⟩ hFτ.initial hR0'
      (fun u hu => abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2, (hbj j).2]⟩) t htτ z hz
    exact h.trans ((le_max_left _ _).trans (le_max_left _ _))
  -- phase convergence on the good set (F5d), uniform over the good windows
  have hSph : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ t ∈ S j, ∀ z,
      |F j t z - f t z| ≤ δ * ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹ := fun δ hδ => by
    obtain ⟨δ0, hδ0, hconv⟩ := conv_window hs hf A CXf δ hδ
    filter_upwards [hX0 δ0 hδ0] with j hj t htS z
    obtain ⟨τ, htτ, hτ0, hτb, hFτ, hXs', hXc', hXb', hAτ⟩ := hwin j t htS
    exact hconv (a' := 0) (b' := τ) ha le_rfl hτ0 (hτb.trans (hbj j).2) hFτ hXs' hXc' (fun k => hXb' k) hAτ
      (fun u hu x => hj u ⟨hu.1, hu.2.trans hτb⟩ x) t htτ z
  -- density convergence of every order on the good set (Interp)
  have hFsm : ∀ j, ∀ t ∈ S j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (spatialDensity (F j t)) := fun j t htS =>
    differentiable_density (htS.1.smooth_space t htS.2.1) (fun k L => by
      obtain ⟨C', hC'⟩ := htS.1.decay k L
      exact ⟨C', fun z => hC' t htS.2.1 z k le_rfl⟩)
  have hfsm : ∀ t ∈ Icc a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (spatialDensity (f t)) := fun t ht =>
    differentiable_density (hfs t ht) (hfdec t ht)
  have hKω0 : 0 ≤ ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := integral_nonneg fun v => by positivity
  have hint := interp_eventually (g := fun j t x => spatialDensity (F j t) x - spatialDensity (f t) x) (S := S)
    (fun j t htS => (hFsm j t htS).sub (hfsm t (htab j t htS)))
    (fun i => by
      obtain ⟨Cg, hCg⟩ := density_deriv_unif (d := d) A i
      obtain ⟨Cf, hCf⟩ := density_deriv_unif (d := d) Af i
      refine ⟨|Cg| + |Cf|, Eventually.of_forall fun j t htS z => ?_⟩
      exact (density_sub_deriv_le (hFsm j t htS) (hfsm t (htab j t htS))
        (hCg _ (htS.1.smooth_space t htS.2.1) (hSA j t htS))
        (hCf _ (hfs t (htab j t htS)) (hAf t (htab j t htS))) z).trans
        (mul_le_of_le_one_right (by positivity) (dweight_le_one z)))
    (fun ε hε => by
      filter_upwards [hSph (ε / (2 * ((∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) + 1))) (by positivity)]
        with j hj t htS z
      have h := density_close (htS.1.density_integrable t htS.2.1)
        (hf1.density_integrable t (htab j t htS)) (hj t htS) z
      rw [Real.norm_eq_abs]
      refine h.trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith)
  -- the low norms stay `1/2` above the reference values on the good set (R14b-4)
  have hwqS : ∀ m, 1 ≤ m → m ≤ 3 → ∀ᶠ j in atTop, ∀ t ∈ S j,
      wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (F j t)) ≤ M - 1 / 2 := fun m hm1 hm3 => by
    obtain ⟨Cf, hCf⟩ := density_deriv_unif (d := d) Af m
    have hc0 : 0 ≤ (d : ℝ) ^ m * (1 + R) ^ (((d + 2 : ℕ) : ℝ)) := by positivity
    filter_upwards [hint m (1 / (2 * ((d : ℝ) ^ m * (1 + R) ^ (((d + 2 : ℕ) : ℝ)) + 1))) (by positivity)]
      with j hj t htS
    have h := wq_close_time (m := m) hR0le (hFsm j t htS) (hfsm t (htab j t htS)) (hSR j t htS)
      (hfR t (htab j t htS)) (hCf _ (hfs t (htab j t htS)) (hAf t (htab j t htS))) (fun x => (hj t htS x).le)
    have hsmall : (d : ℝ) ^ m * ((1 + R) ^ (((d + 2 : ℕ) : ℝ)) *
        (1 / (2 * ((d : ℝ) ^ m * (1 + R) ^ (((d + 2 : ℕ) : ℝ)) + 1)))) ≤ 1 / 2 := by
      rw [← mul_assoc, mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    linarith [hM t (htab j t htS) m hm1 hm3]
  have hall : ∀ᶠ j in atTop, ∀ m, 1 ≤ m → m ≤ 3 → ∀ t ∈ S j,
      wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (F j t)) ≤ M - 1 / 2 := by
    filter_upwards [hwqS 1 le_rfl (by norm_num), hwqS 2 (by norm_num) (by norm_num), hwqS 3 (by norm_num) le_rfl]
      with j h1 h2 h3 m hm1 hm3
    interval_cases m
    · exact h1
    · exact h2
    · exact h3
  -- the continuity exit, per member
  filter_upwards [hF, hall] with j hFj hj
  have hXbj : ∀ k : ℕ, ∃ C' : ℝ, ∀ t ∈ Icc 0 (bj j), ∀ x, ‖iteratedFDeriv ℝ k (X j t) x‖ ≤ C' :=
    fun k => ⟨CXf k, hXb j k⟩
  refine exit_cont (φ := fun m u => wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (F j u))) (M' := M - 1 / 2)
    (by linarith) (fun m _ _ => wq_cont_fwd hs (hbj j).1 hFj (hXs j) (hXc j) hXbj m) (fun m hm1 hm3 => ?_)
    (fun τ hτ hlow u hu m hm1 hm3 =>
      hj m hm1 hm3 u ⟨hFj, ⟨hu.1, hu.2.trans hτ.2⟩, τ, ⟨hu.2, hτ.2⟩, hlow⟩)
  show wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (F j 0)) < M
  rw [hFj.initial, ← hf1.initial]
  linarith [hM 0 h0ab m hm1 hm3]

end KineticRiesz.Impl.LaneH.RemStab
