module

public import KineticRiesz.Impl.LaneH.G4b.Comp
public import KineticRiesz.Impl.LaneH.GavgEnergyThm
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Lane H checked helper: lem:gavg node G4c (IdealMajorant field 2; l.7765-7766)

Author: worker-H (Claude Opus 5.5), 2026-12-15. Consumer: `idealMajorant_of_local_stab` (G4b interface), field 2:
measurability of `(ϖ,t,z) ↦ sol ϖ t z`. Source: "measurable dependence on the centers by continuous dependence"
(l.7765-7766), i.e. `rem_stability_contdep` (RemStability v4, L9886-9888). Here it is the hypothesis `hcont`, byte-copied from
the G4b interface (CONDITIONAL: a distinct name, never a provider).

* `packetFun`, `gZero_eq_sum`: `gZero G₀ ℓ ϖ = (1/L) Σⱼ ψ(· - ϖⱼ)`, where `ψ = ℓ^{-d} G₀(ℓ⁻¹ x, v)`.
* `gZero_smooth`, `tsupport_gZero_subset`, `isProbDensity_gZero`: data facts.
* `gZero_tendsto`: `ϖₙ → ϖ` gives `C^k` convergence of the data for every `k` (uniform continuity of `D^i ψ`).
* `g4cSol`: the solution on `[-h,h]` chosen when one exists, else `0`.
* `isOpen_g4cGood`, `continuousOn_g4cSol`, `measurable_g4cSol` (G4c), all from `hcont` (clauses 1 and 2 at `k = 0`) and
  B1 `exists_smoothCharFlow`. No uniqueness is used.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.G4b

open Set MeasureTheory Filter Topology Metric KineticRiesz
open scoped NNReal ENNReal

variable {d : ℕ}

/-- the packet profile `ψ(x,v) = ℓ^{-d} G₀(ℓ⁻¹ x, v)` -/
@[expose] noncomputable def packetFun (G0 : Phase d → ℝ) (ℓ : ℝ) (z : Phase d) : ℝ :=
  ℓ ^ (-(d : ℝ)) * G0 (ℓ⁻¹ • z.1, z.2)

theorem gZero_eq_sum {L : ℕ} (G0 : Phase d → ℝ) (ℓ : ℝ) (ϖ : Fin L → Pos d × Pos d) :
    LaneH.gZero G0 ℓ ϖ = fun z => (1 / (L : ℝ)) * ∑ j, packetFun G0 ℓ (z - ϖ j) := by
  funext z
  simp only [LaneH.gZero, packetFun, Prod.fst_sub, Prod.snd_sub]

theorem contDiff_packetFun {G0 : Phase d → ℝ} (hG0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G0) (ℓ : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (packetFun G0 ℓ) :=
  contDiff_const.mul (hG0.comp ((contDiff_fst.const_smul ℓ⁻¹).prodMk contDiff_snd))

theorem hasCompactSupport_packetFun {G0 : Phase d → ℝ} (hG0 : HasCompactSupport G0) {ℓ : ℝ}
    (hℓ : 0 < ℓ) : HasCompactSupport (packetFun G0 ℓ) := by
  refine HasCompactSupport.intro (K := (fun w : Phase d => (ℓ • w.1, w.2)) '' tsupport G0)
    (hG0.isCompact.image (by fun_prop)) fun z hz => ?_
  by_contra hne
  apply hz
  refine ⟨(ℓ⁻¹ • z.1, z.2), subset_tsupport _ ?_, ?_⟩
  · intro h0
    apply hne
    simp only [packetFun, h0, mul_zero]
  · simp only [smul_inv_smul₀ hℓ.ne']

theorem iteratedFDeriv_avg {L : ℕ} {ψ : Phase d → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (w : Fin L → Phase d) (i : ℕ) (z : Phase d) :
    iteratedFDeriv ℝ i (fun z => (1 / (L : ℝ)) * ∑ j, ψ (z - w j)) z =
      (1 / (L : ℝ)) • ∑ j, iteratedFDeriv ℝ i ψ (z - w j) := by
  have hj : ∀ j, ContDiff ℝ i (fun z => ψ (z - w j)) := fun j =>
    (hψ.comp (contDiff_id.sub contDiff_const)).of_le (by exact_mod_cast le_top)
  have e : (fun z => (1 / (L : ℝ)) * ∑ j, ψ (z - w j)) =
      (1 / (L : ℝ)) • fun z => ∑ j, ψ (z - w j) := by
    funext z; rw [Pi.smul_apply, smul_eq_mul]
  have hsum : ContDiff ℝ i (fun z => ∑ j, ψ (z - w j)) := ContDiff.sum fun j _ => hj j
  rw [e, iteratedFDeriv_const_smul_apply hsum.contDiffAt,
    iteratedFDeriv_fun_sum_apply (fun j _ => (hj j).contDiffAt)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  exact iteratedFDeriv_comp_sub i (w j) z

/-- `C^k` convergence of averaged translates of a compactly supported smooth profile when the translations converge. -/
theorem avg_tendsto {L : ℕ} {ψ : Phase d → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) {w : Fin L → Phase d} {x : ℕ → Fin L → Phase d}
    (hx : Tendsto x atTop (𝓝 w)) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z, ∀ i ≤ k,
      ‖iteratedFDeriv ℝ i (fun z => (1 / (L : ℝ)) * ∑ j, ψ (z - x n j)) z -
        iteratedFDeriv ℝ i (fun z => (1 / (L : ℝ)) * ∑ j, ψ (z - w j)) z‖ < ε := by
  have hI : ∀ i ∈ Iic k, ∀ᶠ n in atTop, ∀ z,
      ‖iteratedFDeriv ℝ i (fun z => (1 / (L : ℝ)) * ∑ j, ψ (z - x n j)) z -
        iteratedFDeriv ℝ i (fun z => (1 / (L : ℝ)) * ∑ j, ψ (z - w j)) z‖ < ε := by
    intro i _
    have hU : UniformContinuous (iteratedFDeriv ℝ i ψ) :=
      (hψc.iteratedFDeriv i).uniformContinuous_of_continuous
        (hψ.continuous_iteratedFDeriv (by exact_mod_cast le_top))
    obtain ⟨δ, hδ, hδU⟩ := Metric.uniformContinuous_iff.1 hU (ε / 2) (half_pos hε)
    filter_upwards [Metric.tendsto_nhds.1 hx δ hδ] with n hn z
    rw [iteratedFDeriv_avg hψ, iteratedFDeriv_avg hψ, ← smul_sub, ← Finset.sum_sub_distrib,
      norm_smul]
    have hterm : ∀ j, ‖iteratedFDeriv ℝ i ψ (z - x n j) - iteratedFDeriv ℝ i ψ (z - w j)‖ ≤ ε / 2 :=
      fun j => by
        rw [← dist_eq_norm]
        refine (hδU ?_).le
        rw [dist_sub_left]
        exact (dist_le_pi_dist (x n) w j).trans_lt hn
    have hsum : ‖∑ j, (iteratedFDeriv ℝ i ψ (z - x n j) - iteratedFDeriv ℝ i ψ (z - w j))‖ ≤
        (L : ℝ) * (ε / 2) := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
      simp
    have hL : ‖(1 / (L : ℝ))‖ * ((L : ℝ) * (ε / 2)) ≤ ε / 2 := by
      rcases Nat.eq_zero_or_pos L with h0 | hpos
      · subst h0; simp; positivity
      · have : (0 : ℝ) < L := by exact_mod_cast hpos
        rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
        field_simp
        rfl
    calc ‖(1 / (L : ℝ))‖ * ‖∑ j, (iteratedFDeriv ℝ i ψ (z - x n j) - iteratedFDeriv ℝ i ψ (z - w j))‖
        ≤ ‖(1 / (L : ℝ))‖ * ((L : ℝ) * (ε / 2)) := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
      _ ≤ ε / 2 := hL
      _ < ε := half_lt_self hε
  have h := (Filter.eventually_all_finite (finite_Iic k)).2 hI
  filter_upwards [h] with n hn z i hi
  exact hn i (mem_Iic.2 hi) z

/-- the averaged translates live in a ball determined by the translation size and the profile support -/
theorem tsupport_avg_subset {L : ℕ} {ψ : Phase d → ℝ} {Rψ : ℝ}
    (hψR : tsupport ψ ⊆ closedBall 0 Rψ) {w : Fin L → Phase d} {R : ℝ} (hw : ∀ j, ‖w j‖ ≤ R) :
    tsupport (fun z => (1 / (L : ℝ)) * ∑ j, ψ (z - w j)) ⊆ closedBall 0 (R + Rψ) := by
  refine closure_minimal (fun z hz => ?_) isClosed_closedBall
  have hz' : ∑ j, ψ (z - w j) ≠ 0 := fun h0 => hz (by simp only [h0, mul_zero])
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz'
  have hmem : z - w j ∈ closedBall (0 : Phase d) Rψ := hψR (subset_tsupport _ hj)
  rw [mem_closedBall_zero_iff] at hmem ⊢
  calc ‖z‖ = ‖w j + (z - w j)‖ := by rw [add_sub_cancel]
    _ ≤ ‖w j‖ + ‖z - w j‖ := norm_add_le _ _
    _ ≤ R + Rψ := add_le_add (hw j) hmem

theorem isProbDensity_gZero {L : ℕ} (hL : 1 ≤ L) {G0 : Phase d → ℝ} (hG0 : IsProbDensity G0) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (ϖ : Fin L → Pos d × Pos d) : IsProbDensity (LaneH.gZero G0 ℓ ϖ) :=
  isProbDensity_avg hL (comp := fun j z => ℓ ^ (-(d : ℝ)) * G0 (ℓ⁻¹ • (z.1 - (ϖ j).1), z.2 - (ϖ j).2))
    (fun _ => rfl) (fun j => isProbDensity_packet hG0 hℓ (ϖ j))

/-- the solution on `[-h,h]` from `gZero G₀ ℓ ϖ`, chosen when one exists, else `0` -/
@[expose, irreducible] noncomputable def g4cSol {L : ℕ} (s ℓ h : ℝ) (G0 : Phase d → ℝ) (ϖ : Fin L → Pos d × Pos d) :
    ℝ → Phase d → ℝ :=
  open Classical in
  if hϖ : ∃ f, IsSmoothRieszSol s 1 (LaneH.gZero G0 ℓ ϖ) (-h) h f then Classical.choose hϖ else 0

/-- the set of centers for which a smooth solution exists on `[-h,h]` -/
@[expose] def g4cGood (L : ℕ) (s ℓ h : ℝ) (G0 : Phase d → ℝ) : Set (Fin L → Pos d × Pos d) :=
  {ϖ | ∃ f, IsSmoothRieszSol s 1 (LaneH.gZero G0 ℓ ϖ) (-h) h f}

theorem g4cSol_spec {L : ℕ} {s ℓ h : ℝ} {G0 : Phase d → ℝ} {ϖ : Fin L → Pos d × Pos d}
    (hϖ : ϖ ∈ g4cGood L s ℓ h G0) : IsSmoothRieszSol s 1 (LaneH.gZero G0 ℓ ϖ) (-h) h (g4cSol s ℓ h G0 ϖ) := by
  have hϖ' : ∃ f, IsSmoothRieszSol s 1 (LaneH.gZero G0 ℓ ϖ) (-h) h f := hϖ
  have e : g4cSol s ℓ h G0 ϖ = Classical.choose hϖ' := by
    simp only [g4cSol, hϖ', ↓reduceDIte]
  rw [e]; exact Classical.choose_spec hϖ'

theorem g4cSol_of_not {L : ℕ} {s ℓ h : ℝ} {G0 : Phase d → ℝ} {ϖ : Fin L → Pos d × Pos d}
    (hϖ : ϖ ∉ g4cGood L s ℓ h G0) : g4cSol s ℓ h G0 ϖ = 0 := by
  have hϖ' : ¬ ∃ f, IsSmoothRieszSol s 1 (LaneH.gZero G0 ℓ ϖ) (-h) h f := hϖ
  simp only [g4cSol, hϖ', ↓reduceDIte]

/-- `hcont` along a sequence of centers converging to a center with a solution on `[-h,h]`: clause 1 (existence) and
clause 2 at order `0` (uniform convergence). CONDITIONAL on `hcont` (byte copy of the G4b interface premise). -/
theorem hcont_seq {L : ℕ} (hL : 1 ≤ L) {s : ℝ} (hs : 0 < s) (hsd : s < d) {G0 : Phase d → ℝ}
    (hG0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G0 ∧ HasCompactSupport G0 ∧ IsProbDensity G0) {ℓ h : ℝ}
    (hℓ : 0 < ℓ) (hh : 0 ≤ h)
    (hcont : ∀ (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (κ : ℝ)
      (f₀ : Phase d → ℝ) (hf₀ : IsProbDensity f₀)
      (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀) (hcpt : HasCompactSupport f₀)
      (a b : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) (f : ℝ → Phase d → ℝ) (hf : IsSmoothRieszSol s κ f₀ a b f)
      (Φ : ℝ → Phase d → Phase d) (hΦ : IsSmoothCharFlow s κ f a b Φ)
      (C : Set (Phase d)) (hC : IsCompact C)
      (g₀ : ℕ → Phase d → ℝ) (hg₀ : ∀ n, IsProbDensity (g₀ n))
      (hg₀sm : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g₀ n)) (hg₀C : ∀ n, tsupport (g₀ n) ⊆ C)
      (hg₀lim : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z, ∀ i ≤ k,
        ‖iteratedFDeriv ℝ i (g₀ n) z - iteratedFDeriv ℝ i f₀ z‖ < ε),
      (∀ᶠ n in atTop, ∃ fn Φn, IsSmoothRieszSol s κ (g₀ n) a b fn ∧ IsSmoothCharFlow s κ fn a b Φn) ∧
      (∀ F : ℕ → ℝ → Phase d → ℝ,
        (∀ᶠ n in atTop, IsSmoothRieszSol s κ (g₀ n) a b (F n)) →
        ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ z, ∀ i ≤ k,
          ‖iteratedFDeriv ℝ i (F n t) z - iteratedFDeriv ℝ i (f t) z‖ < ε))
    {ϖ : Fin L → Pos d × Pos d} {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 (LaneH.gZero G0 ℓ ϖ) (-h) h f)
    {x : ℕ → Fin L → Pos d × Pos d} (hx : Tendsto x atTop (𝓝 ϖ)) :
    (∀ᶠ n in atTop, ∃ fn Φn, IsSmoothRieszSol s 1 (LaneH.gZero G0 ℓ (x n)) (-h) h fn ∧
      IsSmoothCharFlow s 1 fn (-h) h Φn) ∧
    ∀ F : ℕ → ℝ → Phase d → ℝ, (∀ᶠ n in atTop, IsSmoothRieszSol s 1 (LaneH.gZero G0 ℓ (x n)) (-h) h (F n)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc (-h) h, ∀ z, |F n t z - f t z| < ε := by
  have hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs, hsd⟩
  have ha : -h ≤ 0 := neg_nonpos.2 hh
  obtain ⟨Φ, hΦ⟩ := exists_smoothCharFlow hs' hf ha hh
  set ψ := packetFun G0 ℓ with hψdef
  have hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := contDiff_packetFun hG0.1 ℓ
  have hψc : HasCompactSupport ψ := hasCompactSupport_packetFun hG0.2.1 hℓ
  obtain ⟨Rψ, hRψ⟩ := isBounded_iff_forall_norm_le.1 hψc.isCompact.isBounded
  have hψR : tsupport ψ ⊆ closedBall 0 Rψ := fun z hz => mem_closedBall_zero_iff.2 (hRψ z hz)
  obtain ⟨Rx, hRx⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto x hx)
  set R := max Rx ‖ϖ‖ with hR
  have hxR : ∀ n j, ‖(x n j : Phase d)‖ ≤ R := fun n j =>
    ((norm_le_pi_norm (x n) j).trans (hRx _ (mem_range_self n))).trans (le_max_left _ _)
  have hϖR : ∀ j, ‖(ϖ j : Phase d)‖ ≤ R := fun j => (norm_le_pi_norm ϖ j).trans (le_max_right _ _)
  have hsmooth : ∀ w : Fin L → Phase d,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => (1 / (L : ℝ)) * ∑ j, ψ (z - w j)) := fun w =>
    contDiff_const.mul (ContDiff.sum fun j _ => hψ.comp (contDiff_id.sub contDiff_const))
  have hcpt : HasCompactSupport (LaneH.gZero G0 ℓ ϖ) := by
    rw [gZero_eq_sum]
    exact (isCompact_closedBall (0 : Phase d) (R + Rψ)).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_avg_subset hψR hϖR)
  have hlim : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z, ∀ i ≤ k,
      ‖iteratedFDeriv ℝ i (LaneH.gZero G0 ℓ (x n)) z - iteratedFDeriv ℝ i (LaneH.gZero G0 ℓ ϖ) z‖ < ε := by
    intro k ε hε
    simp only [gZero_eq_sum]
    exact avg_tendsto hψ hψc hx k ε hε
  obtain ⟨h1, h2⟩ := hcont s hs' 1 (LaneH.gZero G0 ℓ ϖ) (isProbDensity_gZero hL hG0.2.2 hℓ ϖ)
    (by rw [gZero_eq_sum]; exact hsmooth _) hcpt (-h) h ha hh f hf Φ hΦ (closedBall 0 (R + Rψ))
    (isCompact_closedBall _ _) (fun n => LaneH.gZero G0 ℓ (x n))
    (fun n => isProbDensity_gZero hL hG0.2.2 hℓ (x n)) (fun n => by rw [gZero_eq_sum]; exact hsmooth _)
    (fun n => by rw [gZero_eq_sum]; exact tsupport_avg_subset hψR (hxR n)) hlim
  refine ⟨h1, fun F hF ε hε => ?_⟩
  filter_upwards [h2 F hF 0 ε hε] with n hn t ht z
  have h0 := hn t ht z 0 le_rfl
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs] at h0
  exact h0

/-- the good set is open (clause 1 of `hcont`) -/
theorem isOpen_g4cGood {L : ℕ} (hL : 1 ≤ L) {s : ℝ} (hs : 0 < s) (hsd : s < d) {G0 : Phase d → ℝ}
    (hG0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G0 ∧ HasCompactSupport G0 ∧ IsProbDensity G0) {ℓ h : ℝ}
    (hℓ : 0 < ℓ) (hh : 0 ≤ h) 
    (hcont : ∀ (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (κ : ℝ)
      (f₀ : Phase d → ℝ) (hf₀ : IsProbDensity f₀)
      (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀) (hcpt : HasCompactSupport f₀)
      (a b : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) (f : ℝ → Phase d → ℝ) (hf : IsSmoothRieszSol s κ f₀ a b f)
      (Φ : ℝ → Phase d → Phase d) (hΦ : IsSmoothCharFlow s κ f a b Φ)
      (C : Set (Phase d)) (hC : IsCompact C)
      (g₀ : ℕ → Phase d → ℝ) (hg₀ : ∀ n, IsProbDensity (g₀ n))
      (hg₀sm : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g₀ n)) (hg₀C : ∀ n, tsupport (g₀ n) ⊆ C)
      (hg₀lim : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z, ∀ i ≤ k,
        ‖iteratedFDeriv ℝ i (g₀ n) z - iteratedFDeriv ℝ i f₀ z‖ < ε),
      (∀ᶠ n in atTop, ∃ fn Φn, IsSmoothRieszSol s κ (g₀ n) a b fn ∧ IsSmoothCharFlow s κ fn a b Φn) ∧
      (∀ F : ℕ → ℝ → Phase d → ℝ,
        (∀ᶠ n in atTop, IsSmoothRieszSol s κ (g₀ n) a b (F n)) →
        ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ z, ∀ i ≤ k,
          ‖iteratedFDeriv ℝ i (F n t) z - iteratedFDeriv ℝ i (f t) z‖ < ε)) : IsOpen (g4cGood L s ℓ h G0) := by
  rw [isOpen_iff_mem_nhds]
  rintro ϖ ⟨f, hf⟩
  show ∀ᶠ ϖ' in 𝓝 ϖ, ϖ' ∈ g4cGood L s ℓ h G0
  rw [eventually_iff_seq_eventually]
  intro x hx
  exact (hcont_seq hL hs hsd hG0 hℓ hh hcont hf hx).1.mono fun n ⟨fn, _, hfn, _⟩ => ⟨fn, hfn⟩

/-- joint continuity of the chosen solution on (good centers) × `[-h,h]` × phase space (clause 2 of `hcont`, order `0`) -/
theorem continuousOn_g4cSol {L : ℕ} (hL : 1 ≤ L) {s : ℝ} (hs : 0 < s) (hsd : s < d) {G0 : Phase d → ℝ}
    (hG0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G0 ∧ HasCompactSupport G0 ∧ IsProbDensity G0) {ℓ h : ℝ}
    (hℓ : 0 < ℓ) (hh : 0 ≤ h) 
    (hcont : ∀ (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (κ : ℝ)
      (f₀ : Phase d → ℝ) (hf₀ : IsProbDensity f₀)
      (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀) (hcpt : HasCompactSupport f₀)
      (a b : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) (f : ℝ → Phase d → ℝ) (hf : IsSmoothRieszSol s κ f₀ a b f)
      (Φ : ℝ → Phase d → Phase d) (hΦ : IsSmoothCharFlow s κ f a b Φ)
      (C : Set (Phase d)) (hC : IsCompact C)
      (g₀ : ℕ → Phase d → ℝ) (hg₀ : ∀ n, IsProbDensity (g₀ n))
      (hg₀sm : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g₀ n)) (hg₀C : ∀ n, tsupport (g₀ n) ⊆ C)
      (hg₀lim : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z, ∀ i ≤ k,
        ‖iteratedFDeriv ℝ i (g₀ n) z - iteratedFDeriv ℝ i f₀ z‖ < ε),
      (∀ᶠ n in atTop, ∃ fn Φn, IsSmoothRieszSol s κ (g₀ n) a b fn ∧ IsSmoothCharFlow s κ fn a b Φn) ∧
      (∀ F : ℕ → ℝ → Phase d → ℝ,
        (∀ᶠ n in atTop, IsSmoothRieszSol s κ (g₀ n) a b (F n)) →
        ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ z, ∀ i ≤ k,
          ‖iteratedFDeriv ℝ i (F n t) z - iteratedFDeriv ℝ i (f t) z‖ < ε)) :
    ContinuousOn (fun q : (Fin L → Pos d × Pos d) × ℝ × Phase d => g4cSol s ℓ h G0 q.1 q.2.1 q.2.2)
      (g4cGood L s ℓ h G0 ×ˢ (Icc (-h) h ×ˢ univ)) := by
  rintro ⟨ϖ, t, z⟩ ⟨hϖ, ht, -⟩
  have hfϖ := g4cSol_spec hϖ
  refine tendsto_of_seq_tendsto fun u hu => ?_
  obtain ⟨hu1, hu2⟩ := tendsto_nhdsWithin_iff.1 hu
  have hx : Tendsto (fun n => (u n).1) atTop (𝓝 ϖ) := ((continuous_fst.tendsto _).comp hu1 :)
  have htz : Tendsto (fun n => (u n).2) atTop (𝓝 (t, z)) := ((continuous_snd.tendsto _).comp hu1 :)
  have hF := (hcont_seq hL hs hsd hG0 hℓ hh hcont hfϖ hx).2 (fun n => g4cSol s ℓ h G0 (u n).1)
    (hu2.mono fun n hn => g4cSol_spec hn.1)
  have hc : ContinuousOn (Function.uncurry (g4cSol s ℓ h G0 ϖ)) (Icc (-h) h ×ˢ univ) :=
    (IsSmoothRieszSolExt.smooth hfϖ).continuousOn
  have hc2 : Tendsto (fun n => g4cSol s ℓ h G0 ϖ (u n).2.1 (u n).2.2) atTop
      (𝓝 (g4cSol s ℓ h G0 ϖ t z)) :=
    ((hc (t, z) ⟨ht, mem_univ _⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨htz, hu2.mono fun n hn => hn.2⟩) :)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hF (ε / 2) (half_pos hε), Metric.tendsto_nhds.1 hc2 (ε / 2) (half_pos hε), hu2]
    with n h1 h3 h4
  show dist (g4cSol s ℓ h G0 (u n).1 (u n).2.1 (u n).2.2) (g4cSol s ℓ h G0 ϖ t z) < ε
  rw [Real.dist_eq] at h3 ⊢
  have h1' := h1 (u n).2.1 h4.2.1 (u n).2.2
  calc |g4cSol s ℓ h G0 (u n).1 (u n).2.1 (u n).2.2 - g4cSol s ℓ h G0 ϖ t z|
      ≤ |g4cSol s ℓ h G0 (u n).1 (u n).2.1 (u n).2.2 - g4cSol s ℓ h G0 ϖ (u n).2.1 (u n).2.2| +
        |g4cSol s ℓ h G0 ϖ (u n).2.1 (u n).2.2 - g4cSol s ℓ h G0 ϖ t z| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1' h3
    _ = ε := add_halves ε

/-- a function continuous on an open set and zero off it is measurable -/
theorem measurable_of_piecewise_zero {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {T : Set X} (hT : IsOpen T) {F : X → ℝ} (hF : ContinuousOn F T)
    (h0 : ∀ x ∉ T, F x = 0) : Measurable F := by
  classical
  have e : F = T.piecewise F (fun _ => 0) := by
    funext x
    by_cases hx : x ∈ T
    · rw [Set.piecewise_eq_of_mem _ _ _ hx]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx, h0 x hx]
  rw [e]
  exact ContinuousOn.measurable_piecewise hF continuousOn_const hT.measurableSet

/-- G4c: IdealMajorant field 2 for `g4cSol` (CONDITIONAL on `hcont`) -/
theorem measurable_g4cSol {L : ℕ} (hL : 1 ≤ L) {s : ℝ} (hs : 0 < s) (hsd : s < d) {G0 : Phase d → ℝ}
    (hG0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G0 ∧ HasCompactSupport G0 ∧ IsProbDensity G0) {ℓ h : ℝ}
    (hℓ : 0 < ℓ) (hh : 0 ≤ h) 
    (hcont : ∀ (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (κ : ℝ)
      (f₀ : Phase d → ℝ) (hf₀ : IsProbDensity f₀)
      (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀) (hcpt : HasCompactSupport f₀)
      (a b : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) (f : ℝ → Phase d → ℝ) (hf : IsSmoothRieszSol s κ f₀ a b f)
      (Φ : ℝ → Phase d → Phase d) (hΦ : IsSmoothCharFlow s κ f a b Φ)
      (C : Set (Phase d)) (hC : IsCompact C)
      (g₀ : ℕ → Phase d → ℝ) (hg₀ : ∀ n, IsProbDensity (g₀ n))
      (hg₀sm : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g₀ n)) (hg₀C : ∀ n, tsupport (g₀ n) ⊆ C)
      (hg₀lim : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z, ∀ i ≤ k,
        ‖iteratedFDeriv ℝ i (g₀ n) z - iteratedFDeriv ℝ i f₀ z‖ < ε),
      (∀ᶠ n in atTop, ∃ fn Φn, IsSmoothRieszSol s κ (g₀ n) a b fn ∧ IsSmoothCharFlow s κ fn a b Φn) ∧
      (∀ F : ℕ → ℝ → Phase d → ℝ,
        (∀ᶠ n in atTop, IsSmoothRieszSol s κ (g₀ n) a b (F n)) →
        ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ z, ∀ i ≤ k,
          ‖iteratedFDeriv ℝ i (F n t) z - iteratedFDeriv ℝ i (f t) z‖ < ε)) :
    Measurable (fun q : (Fin L → Pos d × Pos d) × Set.Icc (-h) h × Phase d =>
      g4cSol s ℓ h G0 q.1 q.2.1 q.2.2) := by
  have hS : IsOpen (g4cGood L s ℓ h G0) := isOpen_g4cGood hL hs hsd hG0 hℓ hh hcont
  have hc := continuousOn_g4cSol hL hs hsd hG0 hℓ hh hcont
  have hmap : Continuous (fun q : (Fin L → Pos d × Pos d) × Set.Icc (-h) h × Phase d =>
      ((q.1, ((q.2.1 : ℝ), q.2.2)) : (Fin L → Pos d × Pos d) × ℝ × Phase d)) :=
    continuous_fst.prodMk ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))
  refine measurable_of_piecewise_zero (T := Prod.fst ⁻¹' g4cGood L s ℓ h G0)
    (hS.preimage continuous_fst) (hc.comp hmap.continuousOn fun q hq => ⟨hq, q.2.1.2, mem_univ _⟩) ?_
  intro q hq
  rw [g4cSol_of_not hq]
  rfl

end KineticRiesz.Impl.LaneH.G4b
