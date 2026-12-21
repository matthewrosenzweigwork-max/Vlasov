module

public import KineticRiesz.Impl.LaneH.RemStab.ExitTwo
public import KineticRiesz.Impl.LaneH.RemStab.ConvData
public import KineticRiesz.Impl.LaneH.RemStab.DataBounds

/-! # Lane H checked helper: rem:stability contdep node D3 (the exit argument for varying data)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (rem:stability).
Source: rem:stability l.9886-9888 ("The same continuation argument gives continuous dependence for smooth data varying in a
common compact set with convergence of all derivatives"), with the exit argument of l.9858-9882; design
Workers/H/notes/RS_contdep_plan.txt.
* `wq_close_family`: the middle of F6e `exit_fwd` as a lemma: a family `F j t` (`t ∈ S j`) with weighted bounds `A`, a common
  support ball and weighted phase convergence to `f t` has low norms `≤ wq ρ(f t) + 1/2` eventually, uniformly on `S j`.
* `init_close`: data with a common support ball converging uniformly have weighted differences `≤ δ ⟨z⟩^{-2(d+1)}` eventually.
* `exit_data_fwd`, `exit_data_two`: F6e/F6f for members `F j` with data `g₀ j` (weighted bounds `A0` uniform in `j`, common
  support ball, `g₀ j → f₀` uniformly): eventually the low bounds `≤ M` hold on the whole windows. The low norms at `t = 0` come
  from `wq_close_family` on `S j = {0}`.
No frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.RemStab

open Set MeasureTheory Filter Topology
open KineticRiesz KineticRiesz.LaneA.LocalUniq KineticRiesz.Impl.LaneD.L4Mol KineticRiesz.Impl.LaneD.SpatialDecay

variable {d : ℕ}

/-- D3a. Low norms of a converging family with uniform bounds and a common support ball. -/
theorem wq_close_family {s κ a b : ℝ} {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s κ f₀ a b f) (A : ℕ → ℝ) {R : ℝ} (hR0 : 0 ≤ R)
    (hfR : ∀ t ∈ Icc a b, ∀ z, f t z ≠ 0 → ‖z‖ ≤ R)
    (S : ℕ → Set ℝ) (F : ℕ → ℝ → Phase d → ℝ) (hSab : ∀ j, ∀ t ∈ S j, t ∈ Icc a b)
    (hSsol : ∀ j, ∀ t ∈ S j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F j t) ∧
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (F j t) z‖ ≤ C) ∧
      ∀ x, Integrable (fun v => F j t (x, v)))
    (hSA : ∀ j, ∀ t ∈ S j, ∀ i : ℕ, ∀ y, ‖iteratedFDeriv ℝ i (F j t) y‖ ≤
      A i * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))))
    (hSR : ∀ j, ∀ t ∈ S j, ∀ z, F j t z ≠ 0 → ‖z‖ ≤ R)
    (hSph : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ t ∈ S j, ∀ z,
      |F j t z - f t z| ≤ δ * ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹) :
    ∀ m : ℕ, ∀ᶠ j in atTop, ∀ t ∈ S j, wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (F j t)) ≤
      wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (f t)) + 1 / 2 := by
  have hf1 : IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ a b f := hf
  obtain ⟨Af, hAf⟩ := weight_all (d := d) hf1.decay
  have hfs : ∀ t ∈ Icc a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f t) := fun t ht => contDiff_slice ht hf1.smooth
  have hfdec : ∀ t ∈ Icc a b, ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f t) z‖ ≤ C :=
    fun t ht k L => by obtain ⟨C', hC'⟩ := hf1.decay k L; exact ⟨C', fun z => hC' t ht z k le_rfl⟩
  have hFsm : ∀ j, ∀ t ∈ S j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (spatialDensity (F j t)) := fun j t htS =>
    differentiable_density (hSsol j t htS).1 (hSsol j t htS).2.1
  have hfsm : ∀ t ∈ Icc a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (spatialDensity (f t)) := fun t ht =>
    differentiable_density (hfs t ht) (hfdec t ht)
  have hKω0 : 0 ≤ ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := integral_nonneg fun v => by positivity
  have hint := interp_eventually (g := fun j t x => spatialDensity (F j t) x - spatialDensity (f t) x) (S := S)
    (fun j t htS => (hFsm j t htS).sub (hfsm t (hSab j t htS)))
    (fun i => by
      obtain ⟨Cg, hCg⟩ := density_deriv_unif (d := d) A i
      obtain ⟨Cf, hCf⟩ := density_deriv_unif (d := d) Af i
      refine ⟨|Cg| + |Cf|, Eventually.of_forall fun j t htS z => ?_⟩
      exact (density_sub_deriv_le (hFsm j t htS) (hfsm t (hSab j t htS))
        (hCg _ (hSsol j t htS).1 (hSA j t htS))
        (hCf _ (hfs t (hSab j t htS)) (hAf t (hSab j t htS))) z).trans
        (mul_le_of_le_one_right (by positivity) (dweight_le_one z)))
    (fun ε hε => by
      filter_upwards [hSph (ε / (2 * ((∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) + 1))) (by positivity)]
        with j hj t htS z
      have h := density_close (hSsol j t htS).2.2 (hf1.density_integrable t (hSab j t htS)) (hj t htS) z
      rw [Real.norm_eq_abs]
      refine h.trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith)
  intro m
  obtain ⟨Cf, hCf⟩ := density_deriv_unif (d := d) Af m
  have hc0 : 0 ≤ (d : ℝ) ^ m * (1 + R) ^ (((d + 2 : ℕ) : ℝ)) := by positivity
  filter_upwards [hint m (1 / (2 * ((d : ℝ) ^ m * (1 + R) ^ (((d + 2 : ℕ) : ℝ)) + 1))) (by positivity)]
    with j hj t htS
  have h := wq_close_time (m := m) hR0 (hFsm j t htS) (hfsm t (hSab j t htS)) (hSR j t htS)
    (hfR t (hSab j t htS)) (hCf _ (hfs t (hSab j t htS)) (hAf t (hSab j t htS))) (fun x => (hj t htS x).le)
  have hsmall : (d : ℝ) ^ m * ((1 + R) ^ (((d + 2 : ℕ) : ℝ)) *
      (1 / (2 * ((d : ℝ) ^ m * (1 + R) ^ (((d + 2 : ℕ) : ℝ)) + 1)))) ≤ 1 / 2 := by
    rw [← mul_assoc, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- D3b. Uniformly converging data with a common support ball are eventually close in the weighted norm. -/
theorem init_close {g₀ : ℕ → Phase d → ℝ} {f₀ : Phase d → ℝ} {R : ℝ}
    (hgR : ∀ j z, g₀ j z ≠ 0 → ‖z‖ ≤ R) (hfR : ∀ z, f₀ z ≠ 0 → ‖z‖ ≤ R)
    (h0lim : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ z, |g₀ j z - f₀ z| < ε) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ z, |g₀ j z - f₀ z| ≤ δ * ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹ := by
  intro δ hδ
  set R' := max R 0 with hR'
  have hp : 0 < (1 + R') ^ (2 * (d + 1)) := by positivity
  filter_upwards [h0lim (δ / (1 + R') ^ (2 * (d + 1))) (by positivity)] with j hj z
  by_cases hz : ‖z‖ ≤ R'
  · refine (hj z).le.trans ?_
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hδ.le
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)
  · rw [not_le] at hz
    have h1 : g₀ j z = 0 := by
      by_contra h; exact absurd ((hgR j z h).trans (le_max_left _ _)) (not_le.2 hz)
    have h2 : f₀ z = 0 := by
      by_contra h; exact absurd ((hfR z h).trans (le_max_left _ _)) (not_le.2 hz)
    rw [h1, h2, sub_zero, abs_zero]
    positivity

/-- D3c. The exit argument for varying data, forward half. -/
theorem exit_data_fwd {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {κ a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s κ f₀ a b f) (hcpt : HasCompactSupport f₀)
    {CXf : ℕ → ℝ} (hCXf : ∀ j, 0 ≤ CXf j) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t ∈ Icc a b, ∀ m, 1 ≤ m → m ≤ 3 → wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (f t)) + 1 ≤ M)
    (g₀ : ℕ → Phase d → ℝ) (A0 : ℕ → ℝ)
    (hA0 : ∀ j, ∀ i : ℕ, ∀ y, ‖iteratedFDeriv ℝ i (g₀ j) y‖ ≤
      A0 i * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))))
    {R0 : ℝ} (hR0 : ∀ j z, g₀ j z ≠ 0 → ‖z‖ ≤ R0)
    (h0lim : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ z, |g₀ j z - f₀ z| < ε)
    (bj : ℕ → ℝ) (hbj : ∀ j, 0 ≤ bj j ∧ bj j ≤ b) (X : ℕ → ℝ → Pos d → Pos d) (F : ℕ → ℝ → Phase d → ℝ)
    (hF : ∀ᶠ j in atTop, IsPerturbedRieszSol s κ (X j) (g₀ j) 0 (bj j) (F j))
    (hXs : ∀ j, ∀ t ∈ Icc 0 (bj j), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (X j t))
    (hXc : ∀ j, ∀ k : ℕ,
      ContinuousOn (fun p : ℝ × Pos d => iteratedFDeriv ℝ k (X j p.1) p.2) (Icc 0 (bj j) ×ˢ univ))
    (hXb : ∀ j, ∀ k : ℕ, ∀ t ∈ Icc 0 (bj j), ∀ x, ‖iteratedFDeriv ℝ k (X j t) x‖ ≤ CXf k)
    (hX0 : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc 0 (bj j), ∀ x, ‖X j t x‖ ≤ ε) :
    ∀ᶠ j in atTop, ∀ t ∈ Icc 0 (bj j), ∀ m, 1 ≤ m → m ≤ 3 →
      wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (F j t)) ≤ M := by
  have hf1 : IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ a b f := hf
  have h0ab : (0 : ℝ) ∈ Icc a b := ⟨ha, hb⟩
  have hbT : b ≤ |a| + |b| := by linarith [le_abs_self b, abs_nonneg a]
  -- RS4 (D1): uniform weighted bounds under the low bounds, uniform over the data
  have hsb := fun i : ℕ => stab_bounds_data (d := d) (B := |a| + |b|) hs (abs_nonneg κ) hM0 hCXf A0 i
  choose A _ hA using hsb
  -- support radii
  obtain ⟨BF, C, hBF0, -, hpkg⟩ := member_pkg (d := d) hs κ (|a| + |b|) A CXf
  set R0' := max R0 0 with hR0'def
  have hR0'0 : 0 ≤ R0' := le_max_right _ _
  have hR0' : ∀ j z, g₀ j z ≠ 0 → ‖z‖ ≤ R0' := fun j z hz => (hR0 j z hz).trans (le_max_left _ _)
  have hT0 : 0 ≤ |a| + |b| := by positivity
  obtain ⟨Rf, hRf⟩ := lemLocal_support s hs f₀ hcpt κ a b ha hb f hf
  set R := max (max (R0' + (R0' + BF * (|a| + |b|) + BF) * (|a| + |b|)) Rf) 0 with hRdef
  have hR0le : 0 ≤ R := le_max_right _ _
  have hR0R : R0' ≤ R := by
    have h1 : 0 ≤ (R0' + BF * (|a| + |b|) + BF) * (|a| + |b|) := by positivity
    exact (by linarith : R0' ≤ R0' + (R0' + BF * (|a| + |b|) + BF) * (|a| + |b|)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have hfR : ∀ t ∈ Icc a b, ∀ z, f t z ≠ 0 → ‖z‖ ≤ R := fun t ht z hz => by
    have := hRf t ht (subset_tsupport _ hz)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
  have hf₀R : ∀ z, f₀ z ≠ 0 → ‖z‖ ≤ R := fun z hz => by
    have h := hfR 0 h0ab z
    rw [hf1.initial] at h
    exact h hz
  have hinit := init_close (d := d) (fun j z hz => (hR0' j z hz).trans hR0R) hf₀R h0lim
  -- the good set
  set S : ℕ → Set ℝ := fun j => {t | IsPerturbedRieszSol s κ (X j) (g₀ j) 0 (bj j) (F j) ∧ t ∈ Icc 0 (bj j) ∧
    ∃ τ ∈ Icc t (bj j), ∀ u ∈ Icc 0 τ, ∀ m, 1 ≤ m → m ≤ 3 →
      wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (F j u)) ≤ M} with hSdef
  have htab : ∀ j, ∀ t ∈ S j, t ∈ Icc a b := fun j t htS =>
    ⟨ha.trans htS.2.1.1, htS.2.1.2.trans (hbj j).2⟩
  have hwin : ∀ j, ∀ t ∈ S j, ∃ τ, t ∈ Icc 0 τ ∧ 0 ≤ τ ∧ τ ≤ bj j ∧
      IsPerturbedRieszSol s κ (X j) (g₀ j) 0 τ (F j) ∧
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
    exact hA i 0 τ (by linarith) le_rfl hτ0 (hτ.2.trans ((hbj j).2.trans hbT)) hFτ (hA0 j) hXs' hXc' hXb' le_rfl
      hlow u hu i le_rfl y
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
    have h := flow_support (T := |a| + |b|) (R0 := R0') hFlJ.continuous hYJ.continuous hYeq hinv hB0 hgY
      ⟨le_rfl, hτ0⟩ hFτ.initial (hR0' j)
      (fun u hu => abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2, (hbj j).2]⟩) t htτ z hz
    exact h.trans ((le_max_left _ _).trans (le_max_left _ _))
  -- phase convergence on the good set (D2), uniform over the good windows
  have hSph : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ t ∈ S j, ∀ z,
      |F j t z - f t z| ≤ δ * ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹ := fun δ hδ => by
    obtain ⟨δ0, hδ0, hconv⟩ := conv_window_data hs hf A CXf δ hδ
    filter_upwards [hX0 δ0 hδ0, hinit δ0 hδ0] with j hj hj0 t htS z
    obtain ⟨τ, htτ, hτ0, hτb, hFτ, hXs', hXc', hXb', hAτ⟩ := hwin j t htS
    exact hconv (a' := 0) (b' := τ) ha le_rfl hτ0 (hτb.trans (hbj j).2) hFτ hXs' hXc' (fun k => hXb' k) hAτ
      (fun u hu x => hj u ⟨hu.1, hu.2.trans hτb⟩ x) hj0 t htτ z
  -- the low norms stay `1/2` above the reference values on the good set
  have hwqS := wq_close_family hf A hR0le hfR S F htab
    (fun j t htS => ⟨htS.1.smooth_space t htS.2.1, fun k L => by
      obtain ⟨C', hC'⟩ := htS.1.decay k L
      exact ⟨C', fun z => hC' t htS.2.1 z k le_rfl⟩, htS.1.density_integrable t htS.2.1⟩) hSA hSR hSph
  have hall : ∀ᶠ j in atTop, ∀ m, 1 ≤ m → m ≤ 3 → ∀ t ∈ S j,
      wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (F j t)) ≤ M - 1 / 2 := by
    filter_upwards [hwqS 1, hwqS 2, hwqS 3] with j h1 h2 h3 m hm1 hm3 t htS
    have hfM := hM t (htab j t htS) m hm1 hm3
    interval_cases m
    · linarith [h1 t htS]
    · linarith [h2 t htS]
    · linarith [h3 t htS]
  -- the low norms at `t = 0` (data close to `f₀`)
  set S0 : ℕ → Set ℝ := fun j => {t | IsPerturbedRieszSol s κ (X j) (g₀ j) 0 (bj j) (F j) ∧ t = 0} with hS0def
  have hS0 : ∀ j, ∀ t ∈ S0 j, t ∈ Icc 0 (bj j) := fun j t ht => by
    rw [ht.2]; exact ⟨le_rfl, (hbj j).1⟩
  have hwq0 := wq_close_family hf A0 hR0le hfR S0 F (fun j t ht => by rw [ht.2]; exact h0ab)
    (fun j t ht => ⟨ht.1.smooth_space t (hS0 j t ht), fun k L => by
      obtain ⟨C', hC'⟩ := ht.1.decay k L
      exact ⟨C', fun z => hC' t (hS0 j t ht) z k le_rfl⟩, ht.1.density_integrable t (hS0 j t ht)⟩)
    (fun j t ht i y => by rw [ht.2, ht.1.initial]; exact hA0 j i y)
    (fun j t ht z hz => by
      rw [ht.2, ht.1.initial] at hz
      exact (hR0' j z hz).trans hR0R)
    (fun δ hδ => (hinit δ hδ).mono fun j hj t ht z => by
      rw [ht.2, ht.1.initial, hf1.initial]; exact hj z)
  have hall0 : ∀ᶠ j in atTop, ∀ m, 1 ≤ m → m ≤ 3 → ∀ t ∈ S0 j,
      wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (F j t)) ≤ M - 1 / 2 := by
    filter_upwards [hwq0 1, hwq0 2, hwq0 3] with j h1 h2 h3 m hm1 hm3 t htS
    have hfM := hM t (by rw [htS.2]; exact h0ab) m hm1 hm3
    interval_cases m
    · linarith [h1 t htS]
    · linarith [h2 t htS]
    · linarith [h3 t htS]
  -- the continuity exit, per member
  filter_upwards [hF, hall, hall0] with j hFj hj hj0
  have hXbj : ∀ k : ℕ, ∃ C' : ℝ, ∀ t ∈ Icc 0 (bj j), ∀ x, ‖iteratedFDeriv ℝ k (X j t) x‖ ≤ C' :=
    fun k => ⟨CXf k, hXb j k⟩
  refine exit_cont (φ := fun m u => wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (F j u))) (M' := M - 1 / 2)
    (by linarith) (fun m _ _ => wq_cont_fwd hs (hbj j).1 hFj (hXs j) (hXc j) hXbj m) (fun m hm1 hm3 => ?_)
    (fun τ hτ hlow u hu m hm1 hm3 =>
      hj m hm1 hm3 u ⟨hFj, ⟨hu.1, hu.2.trans hτ.2⟩, τ, ⟨hu.2, hτ.2⟩, hlow⟩)
  have := hj0 m hm1 hm3 0 ⟨hFj, rfl⟩
  show wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (F j 0)) < M
  linarith

/-- D3d. The exit argument for varying data on the two-sided windows `[aj j, bj j]`. -/
theorem exit_data_two {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {κ a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s κ f₀ a b f) (hcpt : HasCompactSupport f₀)
    {CXf : ℕ → ℝ} (hCXf : ∀ j, 0 ≤ CXf j) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t ∈ Icc a b, ∀ m, 1 ≤ m → m ≤ 3 → wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (f t)) + 1 ≤ M)
    (g₀ : ℕ → Phase d → ℝ) (A0 : ℕ → ℝ)
    (hA0 : ∀ j, ∀ i : ℕ, ∀ y, ‖iteratedFDeriv ℝ i (g₀ j) y‖ ≤
      A0 i * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))))
    {R0 : ℝ} (hR0 : ∀ j z, g₀ j z ≠ 0 → ‖z‖ ≤ R0)
    (h0lim : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ z, |g₀ j z - f₀ z| < ε)
    (aj bj : ℕ → ℝ) (hab : ∀ j, a ≤ aj j ∧ aj j ≤ 0 ∧ 0 ≤ bj j ∧ bj j ≤ b)
    (X : ℕ → ℝ → Pos d → Pos d) (F : ℕ → ℝ → Phase d → ℝ)
    (hF : ∀ᶠ j in atTop, IsPerturbedRieszSol s κ (X j) (g₀ j) (aj j) (bj j) (F j))
    (hXs : ∀ j, ∀ t ∈ Icc (aj j) (bj j), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (X j t))
    (hXc : ∀ j, ∀ k : ℕ,
      ContinuousOn (fun p : ℝ × Pos d => iteratedFDeriv ℝ k (X j p.1) p.2) (Icc (aj j) (bj j) ×ˢ univ))
    (hXb : ∀ j, ∀ k : ℕ, ∀ t ∈ Icc (aj j) (bj j), ∀ x, ‖iteratedFDeriv ℝ k (X j t) x‖ ≤ CXf k)
    (hX0 : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc (aj j) (bj j), ∀ x, ‖X j t x‖ ≤ ε) :
    ∀ᶠ j in atTop, ∀ t ∈ Icc (aj j) (bj j), ∀ m, 1 ≤ m → m ≤ 3 →
      wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (F j t)) ≤ M := by
  have hsubF : ∀ j, Icc 0 (bj j) ⊆ Icc (aj j) (bj j) := fun j => Icc_subset_Icc (hab j).2.1 le_rfl
  have hfwd := exit_data_fwd hs ha hb hf hcpt hCXf hM0 hM g₀ A0 hA0 hR0 h0lim bj
    (fun j => ⟨(hab j).2.2.1, (hab j).2.2.2⟩) X F
    (hF.mono fun j hj => perturbed_restrict hj (hab j).2.1 le_rfl)
    (fun j t ht => hXs j t (hsubF j ht))
    (fun j k => (hXc j k).mono (prod_mono (hsubF j) subset_rfl))
    (fun j k t ht x => hXb j k t (hsubF j ht) x)
    (fun ε hε => (hX0 ε hε).mono fun j hj t ht x => hj t (hsubF j ht) x)
  have hm : ∀ j, ∀ u ∈ Icc 0 (-aj j), -u ∈ Icc (aj j) (bj j) := fun j u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1, (hab j).2.2.1]⟩
  have hc : Continuous (fun p : ℝ × Pos d => ((-p.1, p.2) : ℝ × Pos d)) :=
    continuous_fst.neg.prodMk continuous_snd
  have hcptR : HasCompactSupport (fun z => f₀ (vflip z)) :=
    hcpt.comp_homeomorph (vflip (d := d)).toHomeomorph
  have hMR : ∀ t ∈ Icc (-b) (-a), ∀ m, 1 ≤ m → m ≤ 3 →
      wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (fun z => f (-t) (vflip z))) + 1 ≤ M := fun t ht m hm1 hm3 => by
    rw [spatialDensity_vflip]
    exact hM (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ m hm1 hm3
  have hA0R : ∀ j, ∀ i : ℕ, ∀ y, ‖iteratedFDeriv ℝ i (g₀ j ∘ vflip) y‖ ≤
      A0 i * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))) := fun j i y => by
    rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
    have := hA0 j i (vflip y)
    rwa [LinearIsometryEquiv.norm_map] at this
  have hR0R : ∀ j z, (g₀ j ∘ vflip) z ≠ 0 → ‖z‖ ≤ R0 := fun j z hz => by
    have := hR0 j (vflip z) hz
    rwa [LinearIsometryEquiv.norm_map] at this
  have hbwd := exit_data_fwd (f₀ := fun z => f₀ (vflip z)) hs (by linarith) (by linarith) (isSmoothRieszSol_rev hf)
    hcptR hCXf hM0 hMR (fun j => g₀ j ∘ vflip) A0 hA0R hR0R
    (fun ε hε => (h0lim ε hε).mono fun j hj z => hj (vflip z))
    (fun j => -aj j) (fun j => ⟨by linarith [(hab j).2.1], by linarith [(hab j).1]⟩)
    (fun j t => X j (-t)) (fun j t => F j (-t) ∘ vflip)
    (hF.mono fun j hj => by
      have hR := perturbed_reverse (perturbed_restrict hj le_rfl (hab j).2.2.1)
      rw [neg_zero] at hR
      exact hR)
    (fun j u hu => hXs j _ (hm j u hu))
    (fun j k => (hXc j k).comp hc.continuousOn fun p hp => ⟨hm j p.1 hp.1, mem_univ _⟩)
    (fun j k u hu x => hXb j k _ (hm j u hu) x)
    (fun ε hε => (hX0 ε hε).mono fun j hj u hu x => hj _ (hm j u hu) x)
  filter_upwards [hfwd, hbwd] with j h1 h2 t ht m hm1 hm3
  rcases le_total 0 t with ht0 | ht0
  · exact h1 t ⟨ht0, ht.2⟩ m hm1 hm3
  · have h := h2 (-t) ⟨by linarith, by linarith [ht.1]⟩ m hm1 hm3
    rwa [neg_neg, spatialDensity_comp_vflip] at h

end KineticRiesz.Impl.LaneH.RemStab
