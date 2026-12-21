module

public import KineticRiesz.Impl.LaneH.RemStab.ContractPert
public import KineticRiesz.Impl.LaneH.RemStab.PhaseDiff
public import KineticRiesz.Impl.LaneH.RemStab.MemberPkg
public import KineticRiesz.Impl.LaneH.RemStab.WinField
public import KineticRiesz.Impl.LaneH.RemStab.SmallChain
public import KineticRiesz.Impl.LaneA.LocalUniq
public import KineticRiesz.Impl.LaneD.RegularAvg

/-! # Lane H checked helper: rem:stability node RS5, fork step F5d-2 (one window of the convergence induction)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (rem:stability; PRD-H-R14b).
Source: rem:stability l.9859-9868; route PRD-H-R14b (design: Workers/H/notes/RS5_F5d_plan.txt).
Provenance: the constant selection of lane A's `LocalUniq.forward_step` (field of the reference via `sol_field`, `decay_weight`,
`eq:regularavg` from lane D's staged `RegularAvg.lemLocal_L3`, the window length from A's `exists_small`), with the member-side data
from `member_pkg` (F5c), so that the window length `h` does not depend on the member.
* `window_step`: there is `h > 0` such that for every `δ > 0` there is `δ0 > 0` with: for every perturbed member `g` on a window
  `[a', b'] ⊆ [a, b]` with `a' < b'` (weighted bounds `A`, external field bounds `CXf`, `‖X‖ ≤ δ0`), and every
  `c ≤ t` in `[a', b']` with `t - c ≤ h`, a weighted phase bound `δ0` at time `c` gives the weighted phase bound `δ` at time `t`.
  The member's data `g₀` is arbitrary (only the phase bound at `c` is used); contdep (D2) uses members with data `g₀ n ≠ f₀`.
Chain: F3 (`contract_step_pert`, `halving_limit`) ⇒ density difference `≤ 2Q`; F5d-2a (`field_diff_of_density`) ⇒ field
difference; F4a (`phase_step_pert`) ⇒ phase difference; F5d-1 (`small_chain`) ⇒ `≤ δ`.
Degenerate windows (R14b-2): `a' < b'` is a premise of this internal lemma only; the induction (F5d-3) treats `b' = 0` separately.
If `[a, b]` has no such window (`¬ a < b`), the statement is vacuous in the members and `h = 1`, `δ0 = 1` are returned.
No frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.RemStab

open Set MeasureTheory
open scoped ContDiff
open KineticRiesz KineticRiesz.LaneA.LocalFlow KineticRiesz.LaneA.LocalUniq
open KineticRiesz.Impl.LaneD.SpatialDecay

variable {d : ℕ}

/-- The density weight `⟨y⟩^{-(d+2)}` is below `⟨y⟩^{-(d+1)}`. -/
theorem weight_d2_le_d1 (y : Pos d) :
    (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ))) ≤ (1 + ‖y‖) ^ (-((d : ℝ) + 1)) :=
  Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg y]) (by push_cast; linarith)

/-- F5d-2. One window of the RS5 convergence induction, with a window length uniform over the members. -/
theorem window_step {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {κ a b : ℝ} {f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s κ f₀ a b f) (A CXf : ℕ → ℝ) :
    ∃ h : ℝ, 0 < h ∧ ∀ δ : ℝ, 0 < δ → ∃ δ0 : ℝ, 0 < δ0 ∧
    ∀ {a' b' : ℝ}, a' < b' → a ≤ a' → b' ≤ b →
    ∀ {X : ℝ → Pos d → Pos d} {g₀ : Phase d → ℝ} {g : ℝ → Phase d → ℝ},
      IsPerturbedRieszSol s κ X g₀ a' b' g →
      (∀ t ∈ Icc a' b', ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (X t)) →
      (∀ j : ℕ, ContinuousOn (fun p : ℝ × Pos d => iteratedFDeriv ℝ j (X p.1) p.2) (Icc a' b' ×ˢ univ)) →
      (∀ j : ℕ, ∀ t ∈ Icc a' b', ∀ x, ‖iteratedFDeriv ℝ j (X t) x‖ ≤ CXf j) →
      (∀ t ∈ Icc a' b', ∀ i : ℕ, ∀ y, ‖iteratedFDeriv ℝ i (g t) y‖ ≤
        A i * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)))) →
      (∀ t ∈ Icc a' b', ∀ x, ‖X t x‖ ≤ δ0) →
      ∀ c t : ℝ, c ∈ Icc a' b' → t ∈ Icc a' b' → c ≤ t → t - c ≤ h →
      (∀ z, |g c z - f c z| ≤ δ0 * ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹) →
      ∀ z, |g t z - f t z| ≤ δ * ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹ := by
  have hf1 : IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ a b f := hf
  by_cases hab : a < b
  swap
  · exact ⟨1, one_pos, fun δ _ => ⟨1, one_pos, fun {a' b'} hab' ha' hb' =>
      (hab ((ha'.trans_lt hab').trans_le hb')).elim⟩⟩
  -- reference side
  obtain ⟨hF'J, hF'bd⟩ := sol_field hs hab hf1
  obtain ⟨B0', hB0'⟩ := hF'bd 0
  obtain ⟨Kdec, hK0, hKdec⟩ := decay_weight hf1.decay (2 * (d + 1))
  obtain ⟨Af, hAf⟩ := weight_all (d := d) hf1.decay
  -- member side (uniform constants)
  obtain ⟨BF, C, hBF, hC, hpkg⟩ := member_pkg (d := d) hs κ (|a| + |b|) A CXf
  -- `eq:regularavg` (lane D's staged L3, as in A's `forward_step`)
  obtain ⟨σ, hσ0, hσ1, hM⟩ := KineticRiesz.Impl.LaneD.RegularAvg.lemLocal_L3 (d := d) s hs
  obtain ⟨C3, hC30, hC3⟩ := hM (2 * (|(1 : ℝ)| * BF) * C ^ 4)
  obtain ⟨δs, hδs, hsmall⟩ := exists_small (σ := σ) (A := |κ| * C3 *
    ‖(ContinuousLinearMap.compL ℝ (Pos d) (Phase d) ℝ).flip
      (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖ * Kdec *
    (2 * (1 + |(1 : ℝ)| * BF)) ^ (2 * (d + 1)) * (1 + C * C) *
    (1 + ∫ y : Pos d, (1 + ‖y‖) ^ (-((d : ℝ) + 1)))) hσ1
  set K := BF * C ^ 3 with hKdef
  have hK : 0 ≤ K := by positivity
  set h := min (min 1 (1 / (2 * K + 1))) (δs / 2) with hhdef
  have hpos : 0 < h := lt_min (lt_min one_pos (by positivity)) (by linarith)
  have hh1 : h ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hhs : BF * C ^ 3 * h ≤ 1 / 2 := by
    have h2 : h ≤ 1 / (2 * K + 1) := (min_le_left _ _).trans (min_le_right _ _)
    calc K * h ≤ K * (1 / (2 * K + 1)) := mul_le_mul_of_nonneg_left h2 hK
      _ ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        linarith
  have hhA := hsmall h hpos.le (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  -- density and field constants
  obtain ⟨KF, M2, K1, hM2, hK1, hfd⟩ := field_diff_of_density (d := d) hs A Af
  obtain ⟨Cg0, hCg0⟩ := density_deriv_unif (d := d) A 0
  obtain ⟨Cf0, hCf0⟩ := density_deriv_unif (d := d) Af 0
  set W := (2 * (1 + |(1 : ℝ)| * BF)) ^ (2 * (d + 1)) with hWdef
  have hW : 0 ≤ W := by positivity
  set Kω := ∫ y : Pos d, (1 + ‖y‖) ^ (-((d : ℝ) + 1)) with hKωdef
  have hKω : 0 ≤ Kω := integral_nonneg fun y => by positivity
  refine ⟨h, hpos, fun δ hδ => ?_⟩
  obtain ⟨δ0, hδ0, η, hη, hchain⟩ := small_chain (W := W) (Kω := Kω) (Kdec := Kdec) (h := h) (M2 := M2)
    (KF := KF) (K1 := K1) (κa := |κ|) (θ := 1 / (2 * ((d : ℝ) + 2))) (by positivity) δ hδ
  refine ⟨δ0, hδ0, fun {a' b'} hab' ha' hb' {X g₀ g} hg hXs hXc hXb hA hXδ c t hc ht hct hth hW0 => ?_⟩
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha' hb'
  have hT1 : -(|a| + |b|) ≤ a' := by linarith [neg_abs_le a, abs_nonneg b]
  have hT2 : b' ≤ |a| + |b| := by linarith [le_abs_self b, abs_nonneg a]
  obtain ⟨Y, Yi, hFlJ, hFlb, hFgb, hYJ, hYi, hYeq, hinv, hYb, hYib, hgY⟩ :=
    hpkg hab'.le hT1 hT2 hg hXs hXc hXb hA
  -- slices, decay and densities on the window
  have hsl_g : ∀ i : Icc a' b', ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g i) := fun i => hg.smooth_space i i.2
  have hdec_g : ∀ k L : ℕ, ∃ C' : ℝ, ∀ (i : Icc a' b') z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (g i) z‖ ≤ C' :=
    fun k L => by obtain ⟨C', hC'⟩ := hg.decay k L; exact ⟨C', fun i z => hC' i i.2 z k le_rfl⟩
  have hsl_f : ∀ i : Icc a' b', ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f i) := fun i =>
    contDiff_slice (hsub i.2) hf1.smooth
  have hdec_f : ∀ k L : ℕ, ∃ C' : ℝ, ∀ (i : Icc a' b') z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f i) z‖ ≤ C' :=
    fun k L => by obtain ⟨C', hC'⟩ := hf1.decay k L; exact ⟨C', fun i z => hC' i (hsub i.2) z k le_rfl⟩
  have hρ := fun u (hu : u ∈ Icc a' b') =>
    rho_decay (fun N => decayAll_spatialDensity hsl_g hdec_g N) (fun N => decayAll_spatialDensity hsl_f hdec_f N)
      ⟨u, hu⟩
  have hd1 : ∀ u ∈ Icc a' b', Differentiable ℝ (spatialDensity (g u)) := fun u hu =>
    ((decayAll_spatialDensity hsl_g hdec_g 0).1 ⟨u, hu⟩).differentiable (by simp)
  have hd2 : ∀ u ∈ Icc a' b', Differentiable ℝ (spatialDensity (f u)) := fun u hu =>
    ((decayAll_spatialDensity hsl_f hdec_f 0).1 ⟨u, hu⟩).differentiable (by simp)
  have hDp : ∀ u ∈ Icc a' b', fderiv ℝ (f u) =
      (fun u z => fderiv ℝ (f (projIcc a b hab.le u)) z) u := fun u hu => by
    funext z
    simp only [projIcc_of_mem hab.le (hsub hu)]
  have heq' : ∀ t ∈ Icc a' b', ∀ z, HasDerivWithinAt (fun u => f u z)
      (-(fderiv ℝ (f t) z (z.2, κ • rieszFieldSmooth s (f (projIcc a b hab.le t)) z.1))) (Icc a' b') t :=
    fun t ht z => (sol_eq hab hf1 t (hsub ht) z).mono hsub
  have hsm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry f) (Icc a' b' ×ˢ univ) :=
    hf1.smooth.mono (prod_mono hsub subset_rfl)
  have hKdec' : ∀ u ∈ Icc a' b', ∀ z, ∀ j ≤ 2,
      ‖iteratedFDeriv ℝ j (f u) z‖ ≤ Kdec * ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹ := fun u hu => hKdec u (hsub hu)
  have hF'b : ∀ σ x, ‖rieszFieldSmooth s (f (projIcc a b hab.le σ)) x‖ ≤ BF + |B0'| := fun σ x => by
    have := hB0' σ x
    rw [norm_iteratedFDeriv_zero] at this
    linarith [le_abs_self B0']
  have hFgb' : ∀ σ x, ‖rieszFieldSmooth s (g (tclamp a' b' σ)) x‖ ≤ BF + |B0'| := fun σ x => by
    linarith [hFgb σ x, abs_nonneg B0']
  have hXb' : ∀ σ x, ‖X (tclamp a' b' σ) x‖ ≤ δ0 := fun σ x => hXδ _ (tclamp_mem hab'.le σ) x
  have hinv' : ∀ t z, Y t (Yi t z) = z := hinv
  -- F3: the density difference is at most `2 Q` on `[c, t]`
  set Q := W * Kω * (δ0 + Kdec * δ0 * h) with hQdef
  have hQ : 0 ≤ Q := by positivity
  have hdens : ∀ u ∈ Icc c t, ∀ y, |spatialDensity (g u) y - spatialDensity (f u) y| ≤
      2 * Q * (1 + ‖y‖) ^ (-((d : ℝ) + 1)) := by
    refine halving_limit (S := Icc c t) (B := fun u y => spatialDensity (g u) y - spatialDensity (f u) y)
      hQ (by positivity : (0 : ℝ) ≤ |Cg0| + |Cf0|) (fun u hu y => ?_) (fun P hP hS => ?_)
    · have hu' : u ∈ Icc a' b' := ⟨hc.1.trans hu.1, hu.2.trans ht.2⟩
      have e1 := hCg0 (g u) (hg.smooth_space u hu') (hA u hu') y
      have e2 := hCf0 (f u) (hsl_f ⟨u, hu'⟩) (hAf u (hsub hu')) y
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at e1 e2
      have hw := weight_d2_le_d1 (d := d) y
      have hw0 : 0 ≤ (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ))) := by positivity
      have f1 := e1.trans (mul_le_mul_of_nonneg_right (le_abs_self Cg0) hw0)
      have f2 := e2.trans (mul_le_mul_of_nonneg_right (le_abs_self Cf0) hw0)
      calc |spatialDensity (g u) y - spatialDensity (f u) y|
          ≤ |spatialDensity (g u) y| + |spatialDensity (f u) y| := abs_sub _ _
        _ ≤ (|Cg0| + |Cf0|) * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ))) := by linarith
        _ ≤ (|Cg0| + |Cf0|) * (1 + ‖y‖) ^ (-((d : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hw (by positivity)
    · exact contract_step_pert (κ := κ) (BF := BF) (BG := BF + |B0'|) (BX := δ0) (C := C) (Kdec := Kdec)
        (C3 := C3) (h := h) (W0 := δ0)
        (Fl := fun u y => κ • rieszFieldSmooth s (g (tclamp a' b' u)) y + X (tclamp a' b' u) y)
        (Fg := fun u => rieszFieldSmooth s (g (tclamp a' b' u)))
        (F' := fun u => rieszFieldSmooth s (f (projIcc a b hab.le u)))
        (X := fun u => X (tclamp a' b' u)) (Y := Y) (Yi := Yi)
        (Dp := fun u z => fderiv ℝ (f (projIcc a b hab.le u)) z)
        hab' hσ0 hσ1 hC30 hC3 hsm heq' hgY hFlJ (fun _ _ => rfl)
        (fun u => (KineticRiesz.Impl.LaneD.FieldPackage.contDiff_rieszFieldSmooth hs hsl_g hdec_g ⟨tclamp a' b' u, tclamp_mem hab'.le u⟩).continuous)
        (fun u => (hXs _ (tclamp_mem hab'.le u)).continuous) hF'J.continuous
        (fun u hu => by simp only [tclamp_of_mem hu])
        (fun u hu => by simp only [projIcc_of_mem hab.le (hsub hu)])
        hFlb hFgb' hF'b hXb' hYJ hYi hYeq hinv' hC hYb hYib (sol_dp hab hf1) hDp
        (fun u hu => hsl_f ⟨u, hu⟩) hKdec' hK0 hg.density_integrable
        (fun u hu => hf1.density_integrable u (hsub hu)) hd1 hd2 hg.force_integrable
        (fun u hu => hf1.force_integrable u (hsub hu)) (fun u hu => (hρ u hu).1) (fun u hu => (hρ u hu).2)
        hh1 hhs hhA hc ht hth hW0 hP hS
  -- F5d-2a: the field difference on `[c, t]`
  set D := |κ| * (KF * ((2 * (2 * Q) / η + M2 * η) ^ (1 / (2 * ((d : ℝ) + 2))) *
    K1 ^ (1 - 1 / (2 * ((d : ℝ) + 2))))) + δ0 with hDdef
  have hD : ∀ u ∈ Icc c t, ∀ y,
      ‖(κ • rieszFieldSmooth s (g (tclamp a' b' u)) y + X (tclamp a' b' u) y) -
        κ • rieszFieldSmooth s (f (projIcc a b hab.le u)) y‖ ≤ D := by
    intro u hu y
    have hu' : u ∈ Icc a' b' := ⟨hc.1.trans hu.1, hu.2.trans ht.2⟩
    have hgd : ∀ k L : ℕ, ∃ C' : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (g u) z‖ ≤ C' :=
      fun k L => by obtain ⟨C', hC'⟩ := hdec_g k L; exact ⟨C', hC' ⟨u, hu'⟩⟩
    have hfd' : ∀ k L : ℕ, ∃ C' : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f u) z‖ ≤ C' :=
      fun k L => by obtain ⟨C', hC'⟩ := hdec_f k L; exact ⟨C', hC' ⟨u, hu'⟩⟩
    have hΔ := hfd (hg.smooth_space u hu') (hsl_f ⟨u, hu'⟩) hgd hfd' (hg.density_integrable u hu')
      (hf1.density_integrable u (hsub hu')) (hg.force_integrable u hu') (hf1.force_integrable u (hsub hu'))
      (hA u hu') (hAf u (hsub hu')) (2 * Q) η hη
      (fun y => (hdens u hu y).trans (mul_le_of_le_one_right (by positivity) (vweight_le_one y))) y
    rw [tclamp_of_mem hu', projIcc_of_mem hab.le (hsub hu')]
    have e : κ • rieszFieldSmooth s (g u) y + X u y - κ • rieszFieldSmooth s (f u) y =
        κ • (rieszFieldSmooth s (g u) y - rieszFieldSmooth s (f u) y) + X u y := by
      rw [smul_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hXδ u hu' y))
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hΔ (abs_nonneg κ)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD c ⟨le_rfl, hct⟩ 0)
  -- F4a: the phase difference at `t`
  have hB0 : ∀ σ x, ‖κ • rieszFieldSmooth s (g (tclamp a' b' σ)) x + X (tclamp a' b' σ) x‖ ≤ BF :=
    fun σ x => by
      have := hFlb σ x 0 (by norm_num)
      rwa [norm_iteratedFDeriv_zero] at this
  have hph := phase_step_pert (κ := κ) (BF := BF) (Kdec := Kdec) (W0 := δ0) (D := D)
    (Fl := fun u y => κ • rieszFieldSmooth s (g (tclamp a' b' u)) y + X (tclamp a' b' u) y)
    (F' := fun u => rieszFieldSmooth s (f (projIcc a b hab.le u))) (Y := Y) (Yi := Yi)
    (Dp := fun u z => fderiv ℝ (f (projIcc a b hab.le u)) z)
    hab' hsm heq' hgY hFlJ.continuous hF'J.continuous hB0 hYJ.continuous hYeq hinv' (sol_dp hab hf1) hDp
    hKdec' hK0 hc ht hct (hth.trans hh1) hW0 hD
  -- F5d-1: the chain is small
  have hfin := hchain δ0 δ0 (abs_of_pos hδ0).le (abs_of_pos hδ0).le
  intro z
  refine (hph z).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  calc W * (δ0 + (t - c) * Kdec * D) ≤ W * (δ0 + h * Kdec * D) := by
        gcongr
    _ ≤ δ := hfin

end KineticRiesz.Impl.LaneH.RemStab
