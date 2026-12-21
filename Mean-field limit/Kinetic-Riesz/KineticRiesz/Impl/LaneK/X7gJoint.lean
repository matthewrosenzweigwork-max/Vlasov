module

public import KineticRiesz.Impl.LaneK.X7gSmallMeas

/-!
# X7g GP.5 helper: joint measurability of the time-integrand (lane K)

Used by H-a / H-b (the velocity bridge and the per-step bound of GP.5) to exchange the time integral
with the countable sum over dyadic groups.

Mathlib's Caratheodory-type lemma `measurable_uncurry_of_continuous_of_measurable` needs continuity in
time for each fixed label. That fails for `z ↦ ‖rieszForce s (X_t z - X_t z₀)‖` in time, because the
norm blows up when `X_t z = X_t z₀`. The proof here instead uses the joint continuity of
`(t, z) ↦ Φ t z` on `[0, b] × Phase d` (the map `Y` of `charFlow_eq_flow_mp` is jointly continuous and
equals `Φ` on `[0, b]`) together with measurability of `x ↦ ‖rieszForce s x‖`.

Time is projected to `[0, b]` by `pr`, so the statements concern `t ↦ Φ (pr t) z`, which agrees with
`Φ t z` for `t ∈ [0, b]` (`pr_eq_self`).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneK.X7gJoint

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The projection of time onto `[0, b]`, as a real number. -/
noncomputable def pr (b : ℝ) (hb : 0 < b) (t : ℝ) : ℝ := (projIcc (0 : ℝ) b hb.le t : ℝ)

theorem pr_mem {b : ℝ} (hb : 0 < b) (t : ℝ) : pr b hb t ∈ Icc (0 : ℝ) b :=
  (projIcc (0 : ℝ) b hb.le t).2

theorem pr_eq_self {b : ℝ} (hb : 0 < b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) : pr b hb t = t := by
  unfold pr
  rw [projIcc_of_mem hb.le ht]

theorem continuous_pr {b : ℝ} (hb : 0 < b) : Continuous (pr b hb) :=
  continuous_subtype_val.comp continuous_projIcc

/-- Joint continuity of the characteristic flow in `(t, z)` after projecting time to `[0, b]`. -/
theorem continuous_charFlow_joint {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) :
    Continuous (fun p : ℝ × Phase d => Φ (pr b hb p.1) p.2) := by
  obtain ⟨Y, -, hYc, -, -, -, hΦY, -⟩ :=
    KineticRiesz.Impl.LaneH.charFlow_eq_flow_mp hs hb le_rfl hb.le hf hΦ
  have e : (fun p : ℝ × Phase d => Φ (pr b hb p.1) p.2)
      = fun p => Y (pr b hb p.1) p.2 := by
    funext p
    exact hΦY _ (pr_mem hb p.1) p.2
  rw [e]
  exact hYc.comp (((continuous_pr hb).comp continuous_fst).prodMk continuous_snd)

/-- Joint measurability in `(t, z)` of the time-integrand `ofReal (‖rieszForce s (X_t z - X_t z₀)‖ f₀ z)`. -/
theorem measurable_joint_integrand {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) (z₀ : Phase d) :
    Measurable (fun p : ℝ × Phase d =>
      ENNReal.ofReal (‖rieszForce s ((Φ (pr b hb p.1) p.2).1 - (Φ (pr b hb p.1) z₀).1)‖ * f₀ p.2)) := by
  have hc := continuous_charFlow_joint hs hb hf hΦ
  have hc0 : Continuous (fun p : ℝ × Phase d => Φ (pr b hb p.1) z₀) :=
    hc.comp (continuous_fst.prodMk continuous_const)
  have hw : Continuous (fun p : ℝ × Phase d =>
      (Φ (pr b hb p.1) p.2).1 - (Φ (pr b hb p.1) z₀).1) :=
    hc.fst.sub hc0.fst
  have hr : Measurable (fun x : Pos d => ‖rieszForce s x‖) :=
    (KineticRiesz.Impl.LaneH.measurable_rieszForce (d := d) s).norm
  have hf0 : Measurable f₀ := KineticRiesz.Impl.LaneK.X7gMeas.measurable_f0 hb hf
  exact ENNReal.measurable_ofReal.comp ((hr.comp hw.measurable).mul (hf0.comp measurable_snd))

/-- The inner label integral over any set `G` is a measurable function of time (Tonelli). -/
theorem measurable_group_time {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) (z₀ : Phase d) (G : Set (Phase d)) :
    Measurable (fun t : ℝ => ∫⁻ z in G,
      ENNReal.ofReal (‖rieszForce s ((Φ (pr b hb t) z).1 - (Φ (pr b hb t) z₀).1)‖ * f₀ z)) :=
  (measurable_joint_integrand hs hb hf hΦ z₀).lintegral_prod_right'

/-- On `[0, b]` the projected time integrand is the original one. -/
theorem lintegral_group_pr {s : ℝ} {b : ℝ} (hb : 0 < b) {f₀ : Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} (z₀ : Phase d) (G : Set (Phase d)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) b) :
    ∫⁻ z in G, ENNReal.ofReal (‖rieszForce s ((Φ t z).1 - (Φ t z₀).1)‖ * f₀ z) =
      ∫⁻ z in G,
        ENNReal.ofReal (‖rieszForce s ((Φ (pr b hb t) z).1 - (Φ (pr b hb t) z₀).1)‖ * f₀ z) := by
  rw [pr_eq_self hb ht]

end KineticRiesz.Impl.LaneK.X7gJoint
