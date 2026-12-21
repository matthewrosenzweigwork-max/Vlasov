module

public import KineticRiesz.Impl.LaneH.RemStab.StepExt
public import KineticRiesz.Impl.LaneH.RemStab.FieldTime
public import KineticRiesz.Impl.LaneH.RemStab.TransportSol

/-! # Lane H checked helper: rem:stability node RS4, part c2 (member set-up for a perturbed solution; obligation H-JC)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: D (fork of D's L4Setup/L4Member pattern), C (rem:stability).
Source: rem:stability l.9844-9858, with the set-up of the proof of lem:local l.9640-9660.
`perturbed_member` turns a perturbed solution `fe` on `[a,b] ∋ 0` (`IsPerturbedRieszSol s κ X f₀ a b fe`) with an external
field `X` that is smooth, has jointly continuous derivatives and uniformly bounded derivatives on `Icc a b` (RS4-c0 gives
these for `X = χ • G j`) into the hypotheses of RS4-c1 `l4_step_ext`, after clamping time to `[a,b]` with `tclamp`:
* `fe (tclamp r)` is smooth with decay uniform in `r` (from `hF.decay`);
* `JC (r ↦ rieszFieldSmooth s (fe (tclamp r)))`: this DISCHARGES obligation H-JC (coordinator Q2), from RS3b-i
  `perturbed_field_continuous` and lane D's `FieldPackage.contDiff_rieszFieldSmooth`;
* `JC (r ↦ X (tclamp r))` and global bounds;
* a flow `Φ` of the clamped field (A's `flow_smooth`) with inverses, and `fe r ∘ Φ r = f₀` on `[a,b]`
  (RS3a `curve_perturbed_eq`).
Hypotheses on arbitrary functions; no frozen statement. -/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz

namespace KineticRiesz.Impl.LaneH.RemStab

open KineticRiesz.Impl.LaneD.JointCont KineticRiesz.Impl.LaneD.FieldPackage KineticRiesz.LaneA.LocalFlow
  KineticRiesz.LaneA.LocalUniq

variable {d : ℕ}

/-- Clamp a time to `[a, b]`. -/
@[expose] noncomputable def tclamp (a b u : ℝ) : ℝ := max a (min u b)

theorem tclamp_mem {a b : ℝ} (hab : a ≤ b) (u : ℝ) : tclamp a b u ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

theorem tclamp_of_mem {a b u : ℝ} (hu : u ∈ Icc a b) : tclamp a b u = u := by
  simp only [tclamp, min_eq_left hu.2, max_eq_right hu.1]

theorem continuous_tclamp (a b : ℝ) : Continuous (tclamp a b) :=
  continuous_const.max (continuous_id.min continuous_const)

/-- A family that is smooth with jointly continuous derivatives on `Icc a b × univ` is `JC` once time is clamped. -/
theorem jc_clamp {a b : ℝ} (hab : a ≤ b) {g : ℝ → Pos d → Pos d}
    (hs : ∀ t ∈ Icc a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g t))
    (hc : ∀ j : ℕ, ContinuousOn (fun p : ℝ × Pos d => iteratedFDeriv ℝ j (g p.1) p.2) (Icc a b ×ˢ univ)) :
    JC (fun r => g (tclamp a b r)) :=
  ⟨fun r => hs _ (tclamp_mem hab r), fun j =>
    (hc j).comp_continuous (((continuous_tclamp a b).comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨tclamp_mem hab p.1, mem_univ _⟩)⟩

/-- H-JC: the clamped self-field of a perturbed solution is `JC`. -/
theorem jc_field_clamp {s κ : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {X : ℝ → Pos d → Pos d}
    {f₀ : Phase d → ℝ} {a b : ℝ} (hab : a ≤ b) {fe : ℝ → Phase d → ℝ}
    (hF : IsPerturbedRieszSol s κ X f₀ a b fe) :
    JC (fun r => rieszFieldSmooth s (fe (tclamp a b r))) := by
  refine ⟨fun r => ?_, fun j => ?_⟩
  · exact contDiff_rieszFieldSmooth hs (φ := fun i : Icc a b => fe i.1) (fun i => hF.smooth_space i.1 i.2)
      (perturbed_decay_subtype hF) ⟨tclamp a b r, tclamp_mem hab r⟩
  · have h := perturbed_field_continuous hs hF j
    have hc : Continuous (fun p : ℝ × Pos d =>
        (((⟨tclamp a b p.1, tclamp_mem hab p.1⟩ : Icc a b)), p.2)) :=
      (Continuous.subtype_mk ((continuous_tclamp a b).comp continuous_fst)
        fun p => tclamp_mem hab p.1).prodMk continuous_snd
    exact (h.comp hc).congr fun p => rfl

/-- **RS4-c2.** Member set-up for a perturbed solution: the hypotheses of `l4_step_ext` for the clamped data. -/
theorem perturbed_member {s κ : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {X : ℝ → Pos d → Pos d}
    {f₀ : Phase d → ℝ} {a b : ℝ} (hab : a ≤ b) (h0 : (0 : ℝ) ∈ Icc a b) {fe : ℝ → Phase d → ℝ}
    (hF : IsPerturbedRieszSol s κ X f₀ a b fe)
    (hXs : ∀ t ∈ Icc a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (X t))
    (hXc : ∀ j : ℕ, ContinuousOn (fun p : ℝ × Pos d => iteratedFDeriv ℝ j (X p.1) p.2) (Icc a b ×ˢ univ))
    (hXb : ∀ j : ℕ, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, ‖iteratedFDeriv ℝ j (X t) x‖ ≤ C) :
    (∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fe (tclamp a b r))) ∧
    (∀ k L : ℕ, ∃ C : ℝ, ∀ r z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fe (tclamp a b r)) z‖ ≤ C) ∧
    JC (fun r => rieszFieldSmooth s (fe (tclamp a b r))) ∧ JC (fun r => X (tclamp a b r)) ∧
    (∀ j : ℕ, ∃ C : ℝ, ∀ r x, ‖iteratedFDeriv ℝ j (X (tclamp a b r)) x‖ ≤ C) ∧
    ∃ Φ Yi : ℝ → Phase d → Phase d, Continuous (fun p : ℝ × Phase d => Φ p.1 p.2) ∧
      (∀ t z, Φ t z = z + ∫ u in (0 : ℝ)..t,
        ((Φ u z).2, κ • rieszFieldSmooth s (fe (tclamp a b u)) (Φ u z).1 + X (tclamp a b u) (Φ u z).1)) ∧
      (∀ t, LeftInverse (Yi t) (Φ t) ∧ RightInverse (Yi t) (Φ t)) ∧
      ∀ r ∈ Icc a b, ∀ z, fe (tclamp a b r) (Φ r z) = f₀ z := by
  have hfs : ∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fe (tclamp a b r)) := fun r =>
    hF.smooth_space _ (tclamp_mem hab r)
  have hfd : ∀ k L : ℕ, ∃ C : ℝ, ∀ r z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fe (tclamp a b r)) z‖ ≤ C :=
    fun k L => by
      obtain ⟨C, hC⟩ := hF.decay k L
      exact ⟨C, fun r z => hC _ (tclamp_mem hab r) z k le_rfl⟩
  have hFJ := jc_field_clamp hs hab hF
  have hXJ : JC (fun r => X (tclamp a b r)) := jc_clamp hab hXs hXc
  have hXb' : ∀ j : ℕ, ∃ C : ℝ, ∀ r x, ‖iteratedFDeriv ℝ j (X (tclamp a b r)) x‖ ≤ C := fun j =>
    (hXb j).imp fun C hC r x => hC _ (tclamp_mem hab r) x
  refine ⟨hfs, hfd, hFJ, hXJ, hXb', ?_⟩
  have hFb : ∀ j : ℕ, ∃ C : ℝ, ∀ r x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (fe (tclamp a b r))) x‖ ≤ C :=
    fun j => bdd_iteratedFDeriv_rieszFieldSmooth hs hfs hfd j
  have hGJ : IsJC (fun r y => κ • rieszFieldSmooth s (fe (tclamp a b r)) y + X (tclamp a b r) y) :=
    isJC_add (isJC_smul_fun continuous_const ⟨hFJ.1, hFJ.2⟩) ⟨hXJ.1, hXJ.2⟩
  have hGb : ∀ j : ℕ, ∃ C : ℝ, ∀ r x,
      ‖iteratedFDeriv ℝ j (fun y => κ • rieszFieldSmooth s (fe (tclamp a b r)) y + X (tclamp a b r) y) x‖ ≤ C :=
    fun j => by
      obtain ⟨CF, hCF⟩ := hFb j
      obtain ⟨CX, hCX⟩ := hXb' j
      exact ⟨|κ| * CF + CX, fun r x => (norm_iteratedFDeriv_smul_add_le (hFJ.1 r) (hXJ.1 r) κ j x).trans
        (add_le_add (mul_le_mul_of_nonneg_left (hCF r x) (abs_nonneg κ)) (hCX r x))⟩
  have hHB : IsSmoothBddField (fun r (p : Phase d) =>
      (p.2, κ • rieszFieldSmooth s (fe (tclamp a b r)) p.1 + X (tclamp a b r) p.1)) := by
    have h := kin_isSmoothBddField hGJ hGb 1
    simpa only [one_smul] using h
  obtain ⟨Y, Yi, hYeq, -, hinv, hsm, hYj, -, -, -, -⟩ := flow_smooth hHB
  have hJY : JC Y := ⟨fun r => (hsm r).1, hYj⟩
  have hYc : Continuous (fun p : ℝ × Phase d => Y p.1 p.2) := JC.continuous hJY
  have hHc : Continuous (fun p : ℝ × Phase d =>
      ((p.2.2, κ • rieszFieldSmooth s (fe (tclamp a b p.1)) p.2.1 + X (tclamp a b p.1) p.2.1) : Phase d)) :=
    JC.continuous (g := fun r (p : Phase d) =>
      ((p.2, κ • rieszFieldSmooth s (fe (tclamp a b r)) p.1 + X (tclamp a b r) p.1) : Phase d))
      ⟨hHB.1, hHB.2.1⟩
  refine ⟨Y, Yi, hYc, hYeq, hinv, fun r hr z => ?_⟩
  have hcurv : Continuous (fun u => (((Y u z).2,
      κ • rieszFieldSmooth s (fe (tclamp a b u)) (Y u z).1 + X (tclamp a b u) (Y u z).1) : Phase d)) :=
    hHc.comp (continuous_id.prodMk (hYc.comp (continuous_id.prodMk continuous_const)))
  have hder : ∀ u, HasDerivAt (fun u => Y u z) (((Y u z).2,
      κ • rieszFieldSmooth s (fe (tclamp a b u)) (Y u z).1 + X (tclamp a b u) (Y u z).1) : Phase d) u :=
    fun u => by
      have h := (hcurv.integral_hasStrictDerivAt 0 u).hasDerivAt.const_add z
      have e : (fun u => Y u z) = fun u => z + ∫ r in (0 : ℝ)..u, (((Y r z).2,
          κ • rieszFieldSmooth s (fe (tclamp a b r)) (Y r z).1 + X (tclamp a b r) (Y r z).1) : Phase d) :=
        funext fun u => hYeq u z
      rw [e]
      exact h
  have hγ : ∀ u ∈ Icc a b, HasDerivWithinAt (fun u => Y u z)
      ((Y u z).2, κ • rieszFieldSmooth s (fe u) (Y u z).1 + X u (Y u z).1) (Icc a b) u := fun u hu => by
    have h := (hder u).hasDerivWithinAt (s := Icc a b)
    rw [tclamp_of_mem hu] at h
    exact h
  have h1 := curve_perturbed_eq hF hγ r hr 0 h0
  have hY0 : Y 0 z = z := by rw [hYeq 0 z, intervalIntegral.integral_same, add_zero]
  rw [tclamp_of_mem hr, h1, hY0, hF.initial]

end KineticRiesz.Impl.LaneH.RemStab
