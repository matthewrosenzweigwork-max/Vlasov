module

public import KineticRiesz.Impl.LaneD.L4Neg
public import KineticRiesz.Impl.LaneD.LocalLimit
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# lem:local, node L4 (L4Exp): the L4 export `lemLocal_L4` (lane D)

Source: proof of lem:local, l.9776-9820 (uniform estimates for the regularised problem, every order, both time
directions). The statement is the body of Workers/D/shared/L4_L5_interface.lean.txt v2
(sha256 fa3bc8590aae4bd367a902eee60938bcb12c1b6dc477d54163307a43b457b318), copied verbatim by
Workers/D/tools/gen_L4Exp.py, for the frozen binders `s, hs, f₀, hf₀, hreg`.

Route:
- `pos_bounds`: base bounds on `[0, T]` (orders 1-3, L4Close) give every order through `l4_ind`; then `core_member`.
- `two_sided`: negative times by reflection (L4Neg), applying `pos_bounds` to the data `g ∘ R`.
- (R1) and (R3) use `base_R13` (window `τ`), and (R2) uses `base_R2` (threshold `κ₀`). Both thresholds come from
  the coupling bound and the weighted `C³` bound `A₀` only, before the orders. In (R3), `A₀ = B (1 + R)^{L'}`.
- The data properties come from `hreg` and `IsProbDensity` (F's `data_props`, reused from the staged LocalLimit).
-/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz Real

namespace KineticRiesz.Impl.LaneD.L4Exp

open KineticRiesz.Impl.LaneD.JointCont KineticRiesz.Impl.LaneD.L4PtM KineticRiesz.Impl.LaneD.L4Step
  KineticRiesz.Impl.LaneD.L4Member KineticRiesz.Impl.LaneD.L4Field KineticRiesz.Impl.LaneD.L4Mol
  KineticRiesz.Impl.LaneD.L4Setup KineticRiesz.Impl.LaneD.L4Wt KineticRiesz.Impl.LaneD.L4Rep
  KineticRiesz.Impl.LaneD.L4Flow KineticRiesz.Impl.LaneD.FlowDeriv KineticRiesz.Impl.LaneD.FlowDerivInt
  KineticRiesz.Impl.LaneD.L4Gron KineticRiesz.Impl.LaneD.L4JC KineticRiesz.Impl.LaneD.L4Base
  KineticRiesz.Impl.LaneD.CoordExp KineticRiesz.Impl.LaneH.MollKernel KineticRiesz.Impl.LaneD.L4Close
  KineticRiesz.Impl.LaneD.L4Ind KineticRiesz.Impl.LaneD.L4Core KineticRiesz.Impl.LaneD.L4Neg
  KineticRiesz.LaneA.LocalUniq
open scoped SchwartzMap

variable {d : ℕ}

/-- Positive times: every order, uniformly over the members with `|κ| ≤ Kκ`, from the base bounds. -/
theorem pos_bounds {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {T Kκ M K₁ A₀ : ℝ} (hT : 0 ≤ T)
    (hKκ : 0 ≤ Kκ) (hK₁ : 0 ≤ K₁) (hsm : K₁ * T ^ 2 ≤ 1 / 2)
    (hbase : (∀ {χ : Pos d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → HasCompactSupport χ →
      (∀ x, 0 ≤ χ x) → (∫ x, χ x = 1) → tsupport χ ⊆ Metric.closedBall 0 1 →
    ∀ {f₀ : Phase d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f₀ z‖ ≤ C) → Integrable f₀ →
      (s = 0 → Integrable (fun z : Phase d => f₀ z * ‖z‖)) →
      (∀ i, i ≤ 3 → ∀ y, ‖iteratedFDeriv ℝ i f₀ y‖ ≤ A₀ * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)))) →
    ∀ {κ : ℝ} {Φ : ℝ → Phase d → Phase d}, Continuous (fun p : ℝ × Phase d => Φ p.1 p.2) →
      (∀ t z, Φ t z = z + ∫ u in (0 : ℝ)..t,
        ((Φ u z).2, κ • ∫ z', f₀ z' • mollKernel s χ ((Φ u z).1 - (Φ u z').1))) →
    ∀ {fe : ℝ → Phase d → ℝ}, (∀ t z, fe t (Φ t z) = f₀ z) → |κ| ≤ Kκ →
      ∀ t ∈ Icc 0 T,
        (∀ j, 1 ≤ j → j ≤ 3 → wq ((d + 2 : ℕ) : ℝ) j (spatialDensity (fe t)) ≤ M) ∧
        ∀ x, |κ| * ‖iteratedFDeriv ℝ 1 (rieszFieldSmooth s (mollPhase χ (fe t))) x‖ ≤ K₁))
    {g : Phase d → ℝ} : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k g z‖ ≤ C) → Integrable g →
      (s = 0 → Integrable (fun z : Phase d => g z * ‖z‖)) →
      (∀ i, i ≤ 3 → ∀ y, ‖iteratedFDeriv ℝ i g y‖ ≤ A₀ * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)))) →
    (∀ k L : ℕ, ∃ C : ℝ,
      ∀ {χ : Pos d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → HasCompactSupport χ →
      (∀ x, 0 ≤ χ x) → (∫ x, χ x = 1) → tsupport χ ⊆ Metric.closedBall 0 1 →
      ∀ {κ : ℝ} {Φ : ℝ → Phase d → Phase d}, Continuous (fun p : ℝ × Phase d => Φ p.1 p.2) →
      (∀ t z, Φ t z = z + ∫ u in (0 : ℝ)..t,
        ((Φ u z).2, κ • ∫ z', g z' • mollKernel s χ ((Φ u z).1 - (Φ u z').1))) →
    ∀ {fe : ℝ → Phase d → ℝ}, (∀ t z, fe t (Φ t z) = g z) → |κ| ≤ Kκ →
        ∀ t ∈ Icc 0 T, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fe t) z‖ ≤ C) ∧
    (∀ j : ℕ, ∃ C : ℝ,
      ∀ {χ : Pos d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → HasCompactSupport χ →
      (∀ x, 0 ≤ χ x) → (∫ x, χ x = 1) → tsupport χ ⊆ Metric.closedBall 0 1 →
      ∀ {κ : ℝ} {Φ : ℝ → Phase d → Phase d}, Continuous (fun p : ℝ × Phase d => Φ p.1 p.2) →
      (∀ t z, Φ t z = z + ∫ u in (0 : ℝ)..t,
        ((Φ u z).2, κ • ∫ z', g z' • mollKernel s χ ((Φ u z).1 - (Φ u z').1))) →
    ∀ {fe : ℝ → Phase d → ℝ}, (∀ t z, fe t (Φ t z) = g z) → |κ| ≤ Kκ →
        ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (mollPhase χ (fe t))) x‖ ≤ C) := by
  intro hg hgd hgi hmom hgb
  have hI := l4_ind hs hg hgd hgi hmom hT hKκ hK₁ hsm (M := M)
  choose Cq hCq using hI
  obtain ⟨hA, hB⟩ := core_member hs hg hgd hgi hmom hT hKκ Cq
  refine ⟨fun k L => ?_, fun j => ?_⟩
  · obtain ⟨C, hC⟩ := hA k L
    exact ⟨C, fun {χ} hχ hχc hχ0 hχ1 hsupp {κ Φ} hΦc hΦ {fe} hfe hκ =>
      hC hχ hχc hχ0 hχ1 hsupp hΦc hΦ hfe hκ fun m => hCq m hχ hχc hχ0 hχ1 hsupp hΦc hΦ hfe hκ
        (hbase hχ hχc hχ0 hχ1 hsupp hg hgd hgi hmom hgb hΦc hΦ hfe hκ)⟩
  · obtain ⟨C, hC⟩ := hB j
    exact ⟨C, fun {χ} hχ hχc hχ0 hχ1 hsupp {κ Φ} hΦc hΦ {fe} hfe hκ =>
      hC hχ hχc hχ0 hχ1 hsupp hΦc hΦ hfe hκ fun m => hCq m hχ hχc hχ0 hχ1 hsupp hΦc hΦ hfe hκ
        (hbase hχ hχc hχ0 hχ1 hsupp hg hgd hgi hmom hgb hΦc hΦ hfe hκ)⟩

/-- The density at a negative time is the reflected density at the positive time. -/
theorem fe_neg_eq {fe : ℝ → Phase d → ℝ} (t : ℝ) :
    fe t = fun z => (fun r y => fe (-r) (vflip y)) (-t) (vflip z) := by
  funext z; simp only [neg_neg, vflip_vflip]

/-- Both time directions, for families with `|κ| ≤ Kκ`, on `[-T, T]`. -/
theorem two_sided {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {T Kκ M K₁ A₀ : ℝ} (hT : 0 ≤ T)
    (hKκ : 0 ≤ Kκ) (hK₁ : 0 ≤ K₁) (hsm : K₁ * T ^ 2 ≤ 1 / 2)
    (hbase : (∀ {χ : Pos d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → HasCompactSupport χ →
      (∀ x, 0 ≤ χ x) → (∫ x, χ x = 1) → tsupport χ ⊆ Metric.closedBall 0 1 →
    ∀ {f₀ : Phase d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f₀ z‖ ≤ C) → Integrable f₀ →
      (s = 0 → Integrable (fun z : Phase d => f₀ z * ‖z‖)) →
      (∀ i, i ≤ 3 → ∀ y, ‖iteratedFDeriv ℝ i f₀ y‖ ≤ A₀ * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)))) →
    ∀ {κ : ℝ} {Φ : ℝ → Phase d → Phase d}, Continuous (fun p : ℝ × Phase d => Φ p.1 p.2) →
      (∀ t z, Φ t z = z + ∫ u in (0 : ℝ)..t,
        ((Φ u z).2, κ • ∫ z', f₀ z' • mollKernel s χ ((Φ u z).1 - (Φ u z').1))) →
    ∀ {fe : ℝ → Phase d → ℝ}, (∀ t z, fe t (Φ t z) = f₀ z) → |κ| ≤ Kκ →
      ∀ t ∈ Icc 0 T,
        (∀ j, 1 ≤ j → j ≤ 3 → wq ((d + 2 : ℕ) : ℝ) j (spatialDensity (fe t)) ≤ M) ∧
        ∀ x, |κ| * ‖iteratedFDeriv ℝ 1 (rieszFieldSmooth s (mollPhase χ (fe t))) x‖ ≤ K₁))
    {g : Phase d → ℝ} : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k g z‖ ≤ C) → Integrable g →
      (s = 0 → Integrable (fun z : Phase d => g z * ‖z‖)) →
      (∀ i, i ≤ 3 → ∀ y, ‖iteratedFDeriv ℝ i g y‖ ≤ A₀ * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)))) →
    ∀ {ι : Type} (χ : ι → Pos d → ℝ) (κe : ι → ℝ),
      (∀ e, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ e)) → (∀ e, HasCompactSupport (χ e)) →
      (∀ e x, 0 ≤ χ e x) → (∀ e, ∫ x, χ e x = 1) → (∀ e, tsupport (χ e) ⊆ Metric.closedBall 0 1) →
      (∀ e, |κe e| ≤ Kκ) →
      ∀ Φ : ι → ℝ → Phase d → Phase d, (∀ e, Continuous (fun p : ℝ × Phase d => Φ e p.1 p.2)) →
      (∀ e t z, Φ e t z = z + ∫ u in (0 : ℝ)..t,
        ((Φ e u z).2, κe e • ∫ z', g z' • mollKernel s (χ e) ((Φ e u z).1 - (Φ e u z').1))) →
      ∀ fe : ι → ℝ → Phase d → ℝ, (∀ e t z, fe e t (Φ e t z) = g z) →
        (∀ e t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fe e t)) ∧
        (∀ k L : ℕ, ∃ C : ℝ, ∀ e, ∀ t ∈ Icc (-T) T, ∀ z,
          ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fe e t) z‖ ≤ C) ∧
        (∀ j : ℕ, ∃ C : ℝ, ∀ e, ∀ t ∈ Icc (-T) T, ∀ x,
          ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (mollPhase (χ e) (fe e t))) x‖ ≤ C) := by
  intro hg hgd hgi hmom hgb
  obtain ⟨hg', hgd', hgi', hmom'⟩ := neg_data hg hgd hgi hmom
  have hgb' := neg_weighted hgb
  obtain ⟨hP1, hP2⟩ := pos_bounds hs hT hKκ hK₁ hsm hbase hg hgd hgi hmom hgb
  obtain ⟨hN1, hN2⟩ := pos_bounds hs hT hKκ hK₁ hsm hbase hg' hgd' hgi' hmom' hgb'
  intro ι χ κe hχ hχc hχ0 hχ1 hsupp hκ Φ hΦc hΦ fe hfe
  have hrefl : ∀ e, Continuous (fun p : ℝ × Phase d => vflip (Φ e (-p.1) (vflip p.2))) ∧
      ∀ t z, vflip (Φ e (-t) (vflip z)) = z + ∫ u in (0 : ℝ)..t,
        ((vflip (Φ e (-u) (vflip z))).2, κe e • ∫ z', g (vflip z') •
          mollKernel s (χ e) ((vflip (Φ e (-u) (vflip z))).1 - (vflip (Φ e (-u) (vflip z'))).1)) :=
    fun e => neg_flow (hΦc e) (hΦ e)
  have hfe' : ∀ e t z, (fun r y => fe e (-r) (vflip y)) t (vflip (Φ e (-t) (vflip z))) = g (vflip z) :=
    fun e t z => neg_dens (hfe e) t z
  refine ⟨fun e t => ((l4_member_T hs (hχ e) (hχc e) hg hgd hgi hmom (κe e) (hΦc e) (hΦ e) (hfe e)
    le_rfl).1 t).1, fun k L => ?_, fun j => ?_⟩
  · obtain ⟨C₁, hC₁⟩ := hP1 k L
    obtain ⟨C₂, hC₂⟩ := hN1 k L
    refine ⟨max C₁ C₂, fun e t ht z => ?_⟩
    rcases le_total 0 t with h0 | h0
    · exact (hC₁ (hχ e) (hχc e) (hχ0 e) (hχ1 e) (hsupp e) (hΦc e) (hΦ e) (hfe e) (hκ e) t ⟨h0, ht.2⟩ z).trans
        (le_max_left _ _)
    · have h := hC₂ (κ := κe e) (Φ := fun r y => vflip (Φ e (-r) (vflip y))) (fe := fun r y => fe e (-r) (vflip y))
        (hχ e) (hχc e) (hχ0 e) (hχ1 e) (hsupp e) (hrefl e).1 (hrefl e).2 (hfe' e) (hκ e) (-t)
        ⟨by linarith, by linarith [ht.1]⟩ (vflip z)
      rw [fe_neg_eq (fe := fe e) t, norm_iter_vflip ((fun r y => fe e (-r) (vflip y)) (-t)), ← norm_vflip z]
      exact h.trans (le_max_right _ _)
  · obtain ⟨C₁, hC₁⟩ := hP2 j
    obtain ⟨C₂, hC₂⟩ := hN2 j
    refine ⟨max C₁ C₂, fun e t ht x => ?_⟩
    rcases le_total 0 t with h0 | h0
    · exact (hC₁ (hχ e) (hχc e) (hχ0 e) (hχ1 e) (hsupp e) (hΦc e) (hΦ e) (hfe e) (hκ e) t ⟨h0, ht.2⟩ x).trans
        (le_max_left _ _)
    · have h := hC₂ (κ := κe e) (Φ := fun r y => vflip (Φ e (-r) (vflip y))) (fe := fun r y => fe e (-r) (vflip y))
        (hχ e) (hχc e) (hχ0 e) (hχ1 e) (hsupp e) (hrefl e).1 (hrefl e).2 (hfe' e) (hκ e) (-t)
        ⟨by linarith, by linarith [ht.1]⟩ x
      rw [fe_neg_eq (fe := fe e) t, field_vflip s (χ e) ((fun r y => fe e (-r) (vflip y)) (-t))]
      exact h.trans (le_max_right _ _)

/-- Rapid decay of smooth compactly supported data. -/
theorem decay_cpt {g : Phase d → ℝ} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hc : HasCompactSupport g) :
    ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k g z‖ ≤ C := by
  intro k L
  have hck : Continuous (fun z : Phase d => ‖z‖ ^ L * ‖iteratedFDeriv ℝ k g z‖) :=
    (continuous_norm.pow L).mul (hg.continuous_iteratedFDeriv (by simp)).norm
  have hcs : HasCompactSupport (fun z : Phase d => ‖z‖ ^ L * ‖iteratedFDeriv ℝ k g z‖) :=
    (hc.iteratedFDeriv k).norm.mul_left
  obtain ⟨C, hC⟩ := hck.bounded_above_of_compact_support hcs
  exact ⟨C, fun z => (Real.le_norm_self _).trans (hC z)⟩

/-- Data properties of the frozen datum. -/
theorem data_full {s : ℝ} {f₀ : Phase d → ℝ} (hf₀ : IsProbDensity f₀)
    (hreg : (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∨
      ∃ φ : 𝓢(Phase d, ℝ), ⇑φ = f₀) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f₀ z‖ ≤ C) ∧ Integrable f₀ ∧
      (s = 0 → Integrable (fun z : Phase d => f₀ z * ‖z‖)) := by
  obtain ⟨hg, hgm⟩ := KineticRiesz.Impl.LaneD.LocalLimit.data_props hreg
  refine ⟨hg, ?_, hf₀.2.1, fun _ => hgm⟩
  rcases hreg with ⟨-, hc⟩ | ⟨φ, rfl⟩
  · exact decay_cpt hg hc
  · exact fun k L => ⟨SchwartzMap.seminorm ℝ L k φ, fun z => SchwartzMap.le_seminorm ℝ L k φ z⟩

/-- (R3) data: weighted `C³` bound with `A₀ = max B 0 · (1 + max R 0)^{L'}`. -/
theorem r3_weighted {g : Phase d → ℝ} {R B : ℝ} (hsupp : tsupport g ⊆ Metric.closedBall 0 R)
    (hB : ∀ j ≤ 6, ∀ z, ‖iteratedFDeriv ℝ j g z‖ ≤ B) :
    ∀ i, i ≤ 3 → ∀ y, ‖iteratedFDeriv ℝ i g y‖ ≤
      (max B 0 * (1 + max R 0) ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))) * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))) := by
  intro i hi y
  have hLp : (0 : ℝ) ≤ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)) := by positivity
  have hy1 : 0 < 1 + ‖y‖ := by positivity
  by_cases hy : y ∈ tsupport g
  · have hyR : ‖y‖ ≤ max R 0 := by
      have := hsupp hy
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    have hq : 1 ≤ (1 + max R 0) ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)) * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))) := by
      rw [Real.rpow_neg hy1.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hy1 _)]
      exact Real.rpow_le_rpow hy1.le (by linarith) hLp
    calc ‖iteratedFDeriv ℝ i g y‖ ≤ max B 0 * 1 :=
          ((hB i (by omega) y).trans (le_max_left _ _)).trans (le_of_eq (mul_one _).symm)
      _ ≤ max B 0 * ((1 + max R 0) ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)) * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left hq (le_max_right _ _)
      _ = _ := by ring
  · have h0 : iteratedFDeriv ℝ i g y = 0 := by
      by_contra h
      exact hy (support_iteratedFDeriv_subset i h)
    rw [h0, norm_zero]
    have : 0 ≤ (1 + max R 0) ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)) := Real.rpow_nonneg (by positivity) _
    exact mul_nonneg (mul_nonneg (le_max_right _ _) this) (Real.rpow_nonneg hy1.le _)

/-- **L4 export** (lem:local, node L4): the statement of shared/L4_L5_interface.lean.txt v2, verbatim. -/
theorem lemLocal_L4 (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (f₀ : Phase d → ℝ) (hf₀ : IsProbDensity f₀)
    (hreg : (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∨
      ∃ φ : 𝓢(Phase d, ℝ), ⇑φ = f₀) :
  -- (R1) any coupling bound, short symmetric window
  (∀ K : ℝ, ∃ τ : ℝ, 0 < τ ∧
    ∀ {ι : Type} (χ : ι → Pos d → ℝ) (κe : ι → ℝ),
      (∀ e, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ e)) → (∀ e, HasCompactSupport (χ e)) →
      (∀ e x, 0 ≤ χ e x) → (∀ e, ∫ x, χ e x = 1) → (∀ e, tsupport (χ e) ⊆ Metric.closedBall 0 1) →
      (∀ e, |κe e| ≤ K) →
      ∀ Φ : ι → ℝ → Phase d → Phase d, (∀ e, Continuous (fun p : ℝ × Phase d => Φ e p.1 p.2)) →
      (∀ e t z, Φ e t z = z + ∫ u in (0 : ℝ)..t,
        ((Φ e u z).2, κe e • ∫ z', f₀ z' • mollKernel s (χ e) ((Φ e u z).1 - (Φ e u z').1))) →
      ∀ fe : ι → ℝ → Phase d → ℝ, (∀ e t z, fe e t (Φ e t z) = f₀ z) →
        (∀ e t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fe e t)) ∧
        (∀ k L : ℕ, ∃ C : ℝ, ∀ e, ∀ t ∈ Icc (-τ) τ, ∀ z,
          ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fe e t) z‖ ≤ C) ∧
        (∀ j : ℕ, ∃ C : ℝ, ∀ e, ∀ t ∈ Icc (-τ) τ, ∀ x,
          ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (mollPhase (χ e) (fe e t))) x‖ ≤ C)) ∧
  -- (R2) any window [a, b] ∋ 0, small coupling
  (∀ a b : ℝ, a ≤ 0 → 0 ≤ b → ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ {ι : Type} (χ : ι → Pos d → ℝ) (κe : ι → ℝ),
      (∀ e, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ e)) → (∀ e, HasCompactSupport (χ e)) →
      (∀ e x, 0 ≤ χ e x) → (∀ e, ∫ x, χ e x = 1) → (∀ e, tsupport (χ e) ⊆ Metric.closedBall 0 1) →
      (∀ e, |κe e| < κ₀) →
      ∀ Φ : ι → ℝ → Phase d → Phase d, (∀ e, Continuous (fun p : ℝ × Phase d => Φ e p.1 p.2)) →
      (∀ e t z, Φ e t z = z + ∫ u in (0 : ℝ)..t,
        ((Φ e u z).2, κe e • ∫ z', f₀ z' • mollKernel s (χ e) ((Φ e u z).1 - (Φ e u z').1))) →
      ∀ fe : ι → ℝ → Phase d → ℝ, (∀ e t z, fe e t (Φ e t z) = f₀ z) →
        (∀ e t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fe e t)) ∧
        (∀ k L : ℕ, ∃ C : ℝ, ∀ e, ∀ t ∈ Icc a b, ∀ z,
          ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fe e t) z‖ ≤ C) ∧
        (∀ j : ℕ, ∃ C : ℝ, ∀ e, ∀ t ∈ Icc a b, ∀ x,
          ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (mollPhase (χ e) (fe e t))) x‖ ≤ C)) ∧
  -- (R3) any coupling bound, uniformly over signed data with support radius R and C⁶ norm ≤ B
  (∀ K R B : ℝ, ∃ τ : ℝ, 0 < τ ∧
    ∀ g : Phase d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → tsupport g ⊆ Metric.closedBall 0 R →
      (∀ j ≤ 6, ∀ z, ‖iteratedFDeriv ℝ j g z‖ ≤ B) →
    ∀ {ι : Type} (χ : ι → Pos d → ℝ) (κe : ι → ℝ),
      (∀ e, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ e)) → (∀ e, HasCompactSupport (χ e)) →
      (∀ e x, 0 ≤ χ e x) → (∀ e, ∫ x, χ e x = 1) → (∀ e, tsupport (χ e) ⊆ Metric.closedBall 0 1) →
      (∀ e, |κe e| ≤ K) →
      ∀ Φ : ι → ℝ → Phase d → Phase d, (∀ e, Continuous (fun p : ℝ × Phase d => Φ e p.1 p.2)) →
      (∀ e t z, Φ e t z = z + ∫ u in (0 : ℝ)..t,
        ((Φ e u z).2, κe e • ∫ z', g z' • mollKernel s (χ e) ((Φ e u z).1 - (Φ e u z').1))) →
      ∀ fe : ι → ℝ → Phase d → ℝ, (∀ e t z, fe e t (Φ e t z) = g z) →
        (∀ e t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fe e t)) ∧
        (∀ k L : ℕ, ∃ C : ℝ, ∀ e, ∀ t ∈ Icc (-τ) τ, ∀ z,
          ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fe e t) z‖ ≤ C) ∧
        (∀ j : ℕ, ∃ C : ℝ, ∀ e, ∀ t ∈ Icc (-τ) τ, ∀ x,
          ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (mollPhase (χ e) (fe e t))) x‖ ≤ C)) := by
  obtain ⟨hg, hgd, hgi, hmom⟩ := data_full (s := s) hf₀ hreg
  obtain ⟨A₀, hA₀, hgb0⟩ := weighted_of_decay hgd 3 (2 * d + 3)
  have hgb : ∀ i, i ≤ 3 → ∀ y, ‖iteratedFDeriv ℝ i f₀ y‖ ≤ A₀ * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))) :=
    fun i hi y => by rw [← cast_L]; exact hgb0 i hi y
  refine ⟨fun K => ?_, fun a b ha hb => ?_, fun K R B => ?_⟩
  · obtain ⟨τ, M, K₁, hτ, hM, hK₁, hsm, hbase⟩ := base_R13 hs (max K 0) A₀ (le_max_right _ _) hA₀
    refine ⟨τ, hτ, fun χ κe hχ hχc hχ0 hχ1 hsupp hκ Φ hΦc hΦ fe hfe => ?_⟩
    exact two_sided hs hτ.le (le_max_right _ _) hK₁ hsm hbase hg hgd hgi hmom hgb χ κe hχ hχc hχ0 hχ1 hsupp
      (fun e => (hκ e).trans (le_max_left _ _)) Φ hΦc hΦ fe hfe
  · set T : ℝ := max b (-a) with hT
    have hT0 : 0 ≤ T := hb.trans (le_max_left _ _)
    obtain ⟨κ₀, M, K₁, hκ₀, hM, hK₁, hsm, hbase⟩ := base_R2 hs T A₀ hT0 hA₀
    refine ⟨κ₀, hκ₀, fun χ κe hχ hχc hχ0 hχ1 hsupp hκ Φ hΦc hΦ fe hfe => ?_⟩
    obtain ⟨h1, h2, h3⟩ := two_sided hs hT0 hκ₀.le hK₁ hsm hbase hg hgd hgi hmom hgb χ κe hχ hχc hχ0 hχ1
      hsupp (fun e => (hκ e).le) Φ hΦc hΦ fe hfe
    have hsub : Icc a b ⊆ Icc (-T) T := fun t ht =>
      ⟨by linarith [ht.1, neg_le_neg (le_max_right b (-a))], ht.2.trans (le_max_left _ _)⟩
    refine ⟨h1, fun k L => ?_, fun j => ?_⟩
    · obtain ⟨C, hC⟩ := h2 k L
      exact ⟨C, fun e t ht => hC e t (hsub ht)⟩
    · obtain ⟨C, hC⟩ := h3 j
      exact ⟨C, fun e t ht => hC e t (hsub ht)⟩
  · obtain ⟨τ, M, K₁, hτ, hM, hK₁, hsm, hbase⟩ := base_R13 hs (max K 0)
      (max B 0 * (1 + max R 0) ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))) (le_max_right _ _)
      (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (by positivity) _))
    refine ⟨τ, hτ, fun g hg hsupp hB {ι} χ κe hχ hχc hχ0 hχ1 hsuppχ hκ Φ hΦc hΦ fe hfe => ?_⟩
    have hc : HasCompactSupport g :=
      (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_tsupport g) hsupp
    obtain ⟨hgi', hgm'⟩ := KineticRiesz.Impl.LaneD.LocalLimit.data_props_cpt hg hc
    exact two_sided hs hτ.le (le_max_right _ _) hK₁ hsm hbase hg (decay_cpt hg hc) hgi' (fun _ => hgm')
      (r3_weighted hsupp hB) χ κe hχ hχc hχ0 hχ1 hsuppχ (fun e => (hκ e).trans (le_max_left _ _)) Φ hΦc hΦ
      fe hfe

end KineticRiesz.Impl.LaneD.L4Exp
