module

public import KineticRiesz.Impl.LaneH.RemStab.FlowUnif
public import KineticRiesz.Impl.LaneH.RemStab.FamBounds
public import KineticRiesz.Impl.LaneH.RemStab.StepMember
public import KineticRiesz.Impl.LaneH.RemStab.TransportSol
public import KineticRiesz.Impl.LaneA.LocalUniqFlow

/-! # Lane H checked helper: rem:stability node RS5, fork step F5c (member data with uniform constants)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (rem:stability; PRD-H-R14b).
Source: rem:stability l.9859-9868; route PRD-H-R14b.
Provenance: the set-up of lane A's `LocalUniq.forward_step` (field, flow, inverse flow, flow bounds), done for a perturbed member
`g` (clamped in time with `tclamp`, as in `StepMember.perturbed_member`) and with constants that do NOT depend on the member.
* `member_pkg`: for fixed `(s, κ, T, A, CXf)` there are `BF ≥ 0`, `C ≥ 1` such that every perturbed solution `g` on
  `[a', b'] ⊆ [-T, T]` with weighted bounds `A` (the RS4 `stab_bounds` form) and external field bounds `CXf` has: the flow field
  `Fl u = κ F[g_u] + X_u` (clamped) jointly `C^∞` with derivatives of order `≤ 2` bounded by `BF`, `‖F[g_u]‖ ≤ BF`, a flow `Y` with
  inverse `Yi`, derivative bounds `C` of orders `1, 2` on `[a', b']`, and `g` constant along the curves of `Y` (RS3a
  `curve_perturbed_eq`). These are the member-side hypotheses of `contract_step_pert` and `phase_step_pert`.
No frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.RemStab

open Set MeasureTheory
open scoped ContDiff
open KineticRiesz KineticRiesz.LaneA.LocalFlow KineticRiesz.LaneA.LocalUniq KineticRiesz.Impl.LaneD.JointCont

variable {d : ℕ}

/-- F5c. The member-side data of the RS5 contraction, with constants uniform over the members. -/
theorem member_pkg {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (κ T : ℝ) (A CXf : ℕ → ℝ) :
    ∃ BF C : ℝ, 0 ≤ BF ∧ 1 ≤ C ∧ ∀ {a' b' : ℝ}, a' ≤ b' → -T ≤ a' → b' ≤ T →
    ∀ {X : ℝ → Pos d → Pos d} {f₀ : Phase d → ℝ} {g : ℝ → Phase d → ℝ},
      IsPerturbedRieszSol s κ X f₀ a' b' g →
      (∀ t ∈ Icc a' b', ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (X t)) →
      (∀ j : ℕ, ContinuousOn (fun p : ℝ × Pos d => iteratedFDeriv ℝ j (X p.1) p.2) (Icc a' b' ×ˢ univ)) →
      (∀ j : ℕ, ∀ t ∈ Icc a' b', ∀ x, ‖iteratedFDeriv ℝ j (X t) x‖ ≤ CXf j) →
      (∀ t ∈ Icc a' b', ∀ i : ℕ, ∀ y, ‖iteratedFDeriv ℝ i (g t) y‖ ≤
        A i * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)))) →
      ∃ Y Yi : ℝ → Phase d → Phase d,
        IsJC (fun u y => κ • rieszFieldSmooth s (g (tclamp a' b' u)) y + X (tclamp a' b' u) y) ∧
        (∀ σ x, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j
          (fun y => κ • rieszFieldSmooth s (g (tclamp a' b' σ)) y + X (tclamp a' b' σ) y) x‖ ≤ BF) ∧
        (∀ σ x, ‖rieszFieldSmooth s (g (tclamp a' b' σ)) x‖ ≤ BF) ∧
        IsJC Y ∧ (∀ t, ContDiff ℝ ∞ (Yi t)) ∧
        (∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, (((Y u z).2,
          κ • rieszFieldSmooth s (g (tclamp a' b' u)) (Y u z).1 + X (tclamp a' b' u) (Y u z).1) : Phase d)) ∧
        (∀ t z, Y t (Yi t z) = z) ∧
        (∀ σ ∈ Icc a' b', ∀ z, ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j (Y σ) z‖ ≤ C) ∧
        (∀ σ ∈ Icc a' b', ∀ z, ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j (Yi σ) z‖ ≤ C) ∧
        (∀ w, ∀ u ∈ Icc a' b', ∀ u' ∈ Icc a' b', g u (Y u w) = g u' (Y u' w)) := by
  choose CF hCF using fun k => field_deriv_unif (d := d) hs A k
  obtain ⟨Cf, hCf⟩ := flow_smooth_unif (B := Phase d) T (fun j => 1 + (|κ| * CF j + CXf j))
  set BF := (1 + |κ|) * (|CF 0| + |CF 1| + |CF 2|) + (|CXf 0| + |CXf 1| + |CXf 2|) with hBFdef
  refine ⟨BF, max 1 (max (Cf 1) (Cf 2)), by positivity, le_max_left _ _,
    fun {a' b'} hab ha'T hb'T {X f₀ g} hF hXs hXc hXb hA => ?_⟩
  -- the clamped member
  have hgs : ∀ u, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g (tclamp a' b' u)) := fun u =>
    hF.smooth_space _ (tclamp_mem hab u)
  have hgd : ∀ u, ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (g (tclamp a' b' u)) z‖ ≤ C :=
    fun u k L => by
      obtain ⟨C, hC⟩ := hF.decay k L
      exact ⟨C, fun z => hC _ (tclamp_mem hab u) z k le_rfl⟩
  have hFg : ∀ k u x, ‖iteratedFDeriv ℝ k (rieszFieldSmooth s (g (tclamp a' b' u))) x‖ ≤ CF k :=
    fun k u x => hCF k _ (hgs u) (hgd u) (hA _ (tclamp_mem hab u)) x
  have hFJ := jc_field_clamp hs hab hF
  have hXJ : JC (fun r => X (tclamp a' b' r)) := jc_clamp hab hXs hXc
  have hFlJ : IsJC (fun u y => κ • rieszFieldSmooth s (g (tclamp a' b' u)) y + X (tclamp a' b' u) y) :=
    isJC_add (isJC_smul_fun continuous_const ⟨hFJ.1, hFJ.2⟩) ⟨hXJ.1, hXJ.2⟩
  have hFlb : ∀ j : ℕ, ∀ u x, ‖iteratedFDeriv ℝ j
      (fun y => κ • rieszFieldSmooth s (g (tclamp a' b' u)) y + X (tclamp a' b' u) y) x‖ ≤
        |κ| * CF j + CXf j := fun j u x =>
    (norm_iteratedFDeriv_smul_add_le (hFJ.1 u) (hXJ.1 u) κ j x).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hFg j u x) (abs_nonneg κ)) (hXb j _ (tclamp_mem hab u) x))
  obtain ⟨hHJ, hHb⟩ := kin_hasDerivBounds hFlJ hFlb
  obtain ⟨Y, Yi, hYeq, hinv, hYs, hYc, -, hbd⟩ := hCf hHJ hHb
  have hYJ : IsJC Y := ⟨fun t => (hYs t).1, hYc⟩
  have hT : ∀ σ ∈ Icc a' b', σ ∈ Icc (-T) T := fun σ hσ => ⟨ha'T.trans hσ.1, hσ.2.trans hb'T⟩
  refine ⟨Y, Yi, hFlJ, fun σ x j hj => ?_, fun σ x => ?_, hYJ, fun t => (hYs t).2, hYeq,
    fun t z => (hinv t).2 z, fun σ hσ z j h1 h2 => ?_, fun σ hσ z j h1 h2 => ?_, fun w => ?_⟩
  · -- `BF` bounds the flow field up to order 2
    refine (hFlb j σ x).trans ?_
    have a0 := abs_nonneg (CF 0)
    have a1 := abs_nonneg (CF 1)
    have a2 := abs_nonneg (CF 2)
    have b0 := abs_nonneg (CXf 0)
    have b1 := abs_nonneg (CXf 1)
    have b2 := abs_nonneg (CXf 2)
    have hk := abs_nonneg κ
    have hS : |CF j| ≤ |CF 0| + |CF 1| + |CF 2| := by
      interval_cases j <;> linarith
    have hX : CXf j ≤ |CXf 0| + |CXf 1| + |CXf 2| := by
      interval_cases j <;> linarith [le_abs_self (CXf 0), le_abs_self (CXf 1), le_abs_self (CXf 2)]
    have h1 : |κ| * CF j ≤ (1 + |κ|) * (|CF 0| + |CF 1| + |CF 2|) :=
      calc |κ| * CF j ≤ |κ| * |CF j| := mul_le_mul_of_nonneg_left (le_abs_self _) hk
        _ ≤ (1 + |κ|) * (|CF 0| + |CF 1| + |CF 2|) :=
          mul_le_mul (by linarith) hS (abs_nonneg _) (by linarith)
    linarith
  · -- `BF` bounds the self-consistent field
    have h := hFg 0 σ x
    rw [norm_iteratedFDeriv_zero] at h
    have a0 := abs_nonneg (CF 0)
    have a1 := abs_nonneg (CF 1)
    have a2 := abs_nonneg (CF 2)
    have hk := abs_nonneg κ
    have hB : 0 ≤ |CXf 0| + |CXf 1| + |CXf 2| := by positivity
    have : |CF 0| ≤ (1 + |κ|) * (|CF 0| + |CF 1| + |CF 2|) := by nlinarith
    linarith [le_abs_self (CF 0)]
  · have hb := (hbd j h1 σ (hT σ hσ) z).1
    interval_cases j
    · exact hb.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact hb.trans ((le_max_right _ _).trans (le_max_right _ _))
  · have hb := (hbd j h1 σ (hT σ hσ) z).2
    interval_cases j
    · exact hb.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact hb.trans ((le_max_right _ _).trans (le_max_right _ _))
  · -- `g` is constant along the curves of `Y` (RS3a)
    have hcY : Continuous (fun u => Y u w) := hYJ.continuous.comp (continuous_id.prodMk continuous_const)
    have hFlc : Continuous (fun p : ℝ × Pos d =>
        κ • rieszFieldSmooth s (g (tclamp a' b' p.1)) p.2 + X (tclamp a' b' p.1) p.2) := hFlJ.continuous
    have hpc : Continuous (fun σ : ℝ => ((σ, (Y σ w).1) : ℝ × Pos d)) :=
      continuous_id.prodMk (continuous_fst.comp hcY)
    have hc2 : Continuous (fun σ : ℝ =>
        κ • rieszFieldSmooth s (g (tclamp a' b' σ)) (Y σ w).1 + X (tclamp a' b' σ) (Y σ w).1) :=
      hFlc.comp (f := fun σ : ℝ => ((σ, (Y σ w).1) : ℝ × Pos d)) hpc
    refine curve_perturbed_eq hF (γ := fun u => Y u w) fun t ht => ?_
    have hcont : Continuous (fun σ => (((Y σ w).2,
        κ • rieszFieldSmooth s (g (tclamp a' b' σ)) (Y σ w).1 + X (tclamp a' b' σ) (Y σ w).1) : Phase d)) :=
      (continuous_snd.comp hcY).prodMk hc2
    have h := (hcont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add w
    have e : (fun u => Y u w) = fun u => w + ∫ r in (0 : ℝ)..u, (((Y r w).2,
        κ • rieszFieldSmooth s (g (tclamp a' b' r)) (Y r w).1 + X (tclamp a' b' r) (Y r w).1) : Phase d) :=
      funext fun u => hYeq u w
    rw [e]
    have h2 := h.hasDerivWithinAt (s := Icc a' b')
    rw [tclamp_of_mem ht] at h2
    exact h2

end KineticRiesz.Impl.LaneH.RemStab
