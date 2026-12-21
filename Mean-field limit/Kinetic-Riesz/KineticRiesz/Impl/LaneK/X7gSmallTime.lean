module

public import KineticRiesz.Impl.LaneD.X7gNear
public import KineticRiesz.Impl.LaneK.X7gSmallMeas

/-!
# X7g node GP.4c, sub-step c7: the small-velocity piece (source l.8818-8822; v2 conclusion (iii))

For the small group `G_small = {z | min(|V_{a₁} z|, |V_{a₁} z - V_{a₁} z₀|) < 4}`:
`∫_I ∫_{G_small} |K_s(X_t z - X_t z₀)| f₀(z) dz dt ≤ C Δ`, with `C` depending only on `d, s, M₀, N₀, M₁`.

Proof. The kernel is split at `|y| = 1` pointwise (`split_pointwise`):
* near part `|y| < 1`: D's `near_part_time_le` with `W = 2` (the small group is `min < 2W`, so no lower bound is
  needed), `R = 1`, `A ≥ 2` (from `hA` at `z₀`), `min 2 A = 2`, and `slabSum f₀ ≤ N₀`;
* far part `|y| ≥ 1`: `|K_s(y)| ≤ 1`, so the integrand is at most `f₀(z)`, and `∫ f₀ ≤ M₁`.
Measurability of the group and of `f₀` comes from `X7gSmallMeas`. The bound is `(nearConst + M₁) Δ`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneK.X7gSmall

open Set MeasureTheory Metric
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The near-part constant of c7: D's `near_part_time_le` at `W = 2`, `R = 1`, with `slabSum f₀` replaced by `N₀`. -/
noncomputable def nearConst {d : ℕ} (s M₀ N₀ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * (3 * Real.sqrt (d : ℝ)) ^ d) * volume (ball (0 : Pos d) 1) *
    (ENNReal.ofReal M₀ + ENNReal.ofReal N₀) * ENNReal.ofReal (2 ^ d) *
    ∫⁻ y in ball (0 : Pos d) 1, ‖rieszForce s y‖ₑ

/-- Pointwise split of the kernel at `|y| = 1`: `|K(u - c)| a ≤ 1_{B(c,1)}(u) |K(u - c)| a + a` for `a ≥ 0`. -/
theorem split_pointwise {s : ℝ} (hs0 : 0 < s) (c u : Pos d) {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal (‖rieszForce s (u - c)‖ * a) ≤
      (ball c 1).indicator (fun x => ‖rieszForce s (x - c)‖ₑ) u * ENNReal.ofReal a +
        ENNReal.ofReal a := by
  by_cases hu : u ∈ ball c 1
  · rw [indicator_of_mem hu, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    exact le_self_add
  · rw [indicator_of_notMem hu, zero_mul, zero_add]
    apply ENNReal.ofReal_le_ofReal
    have h1 : 1 ≤ ‖u - c‖ := by
      rw [← dist_eq_norm]
      exact not_lt.1 (fun h => hu (mem_ball.2 h))
    have hne : u - c ≠ 0 := by
      intro h
      rw [h, norm_zero] at h1
      norm_num at h1
    have hK : ‖rieszForce s (u - c)‖ ≤ 1 := by
      rw [KineticRiesz.Impl.LaneD.X7g.norm_rieszForce_eq hne]
      exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
    exact mul_le_of_le_one_left ha hK

/-- **GP.4c c7, small-velocity conclusion.** The constant depends only on `d, s, M₀, N₀, M₁`. -/
theorem small_velocity_time_le {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < (d : ℝ))
    (M₀ N₀ M₁ : ℝ) :
    ∃ C : ℝ, ∀ f₀ : Phase d → ℝ,
      (∀ z, 0 ≤ f₀ z) → (∀ z, f₀ z ≤ M₀) → HasCompactSupport f₀ →
      (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (f₀ z)) ≤ ENNReal.ofReal N₀ →
      (∫⁻ z, ENNReal.ofReal (f₀ z)) ≤ ENNReal.ofReal M₁ →
      ∀ (b : ℝ), 0 < b → ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 b f →
      ∀ Φ : ℝ → Phase d → Phase d, IsSmoothCharFlow s 1 f 0 b Φ →
      ∀ (a₁ Δ A : ℝ) (z₀ : Phase d), 0 ≤ Δ → Icc a₁ (a₁ + Δ) ⊆ Icc (0 : ℝ) b →
      (∀ t ∈ Icc a₁ (a₁ + Δ), ∀ z, ‖(Φ t z).2 - (Φ a₁ z).2‖ ≤ 1) →
      (∀ z, ‖(Φ a₁ z).2 - z.2‖ ≤ A - 2) →
      (∫⁻ t in Icc a₁ (a₁ + Δ),
          ∫⁻ z in {z : Phase d | min ‖(Φ a₁ z).2‖ ‖(Φ a₁ z).2 - (Φ a₁ z₀).2‖ < 4},
            ENNReal.ofReal (‖rieszForce s ((Φ t z).1 - (Φ t z₀).1)‖ * f₀ z))
        ≤ ENNReal.ofReal (C * Δ) := by
  have hd : 1 ≤ d := by
    have h1 : (1 : ℝ) ≤ d := by linarith
    exact_mod_cast h1
  have hs : (0 < s ∧ s < (d : ℝ)) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, by linarith⟩
  have hfin0 : nearConst (d := d) s M₀ N₀ + ENNReal.ofReal M₁ ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨?_, ENNReal.ofReal_ne_top⟩
    unfold nearConst
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) ?_) ?_) ?_
    all_goals first
      | exact ENNReal.ofReal_ne_top
      | exact measure_ball_lt_top.ne
      | exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
      | exact (KineticRiesz.Impl.LaneD.X7g.lintegral_unitBall_rieszForce_lt_top hs0.le hsd).ne
  refine ⟨(nearConst (d := d) s M₀ N₀ + ENNReal.ofReal M₁).toReal, ?_⟩
  intro f₀ hf0 hM₀ hc₀ hN₀ hM₁ b hb f hf Φ hΦ a₁ Δ A z₀ hΔ hI hstop hA
  have hI' : a₁ ∈ Icc (0 : ℝ) b := hI ⟨le_rfl, by linarith⟩
  set G : Set (Phase d) := {z : Phase d | min ‖(Φ a₁ z).2‖ ‖(Φ a₁ z).2 - (Φ a₁ z₀).2‖ < 4} with hGdef
  have hGm : MeasurableSet G :=
    KineticRiesz.Impl.LaneK.X7gMeas.measurableSet_group_lt hs hb hf hΦ hI' z₀ 4
  have hFm : Measurable (G.indicator (fun z => ENNReal.ofReal (f₀ z))) :=
    KineticRiesz.Impl.LaneK.X7gMeas.measurable_group_indicator hb hf hGm
  -- A ≥ 2, hence min 2 A = 2
  have hA2 : (2 : ℝ) ≤ A := by linarith [le_trans (norm_nonneg _) (hA z₀)]
  have hmin : min (2 : ℝ) A = 2 := min_eq_left hA2
  have hslab : KineticRiesz.Impl.LaneD.X7g.slabSum f₀ ≤ ENNReal.ofReal N₀ := hN₀
  have hgw : ∀ z ∈ G, min ‖(Φ a₁ z).2‖ ‖(Φ a₁ z).2 - (Φ a₁ z₀).2‖ < 2 * 2 := by
    intro z hz
    have h : min ‖(Φ a₁ z).2‖ ‖(Φ a₁ z).2 - (Φ a₁ z₀).2‖ < 4 := hz
    linarith
  -- near part: D's time-integrated bound at W = 2, R = 1
  have hnear := KineticRiesz.Impl.LaneD.X7g.near_part_time_le hd hs hb hf hΦ hM₀ hI hstop hA
    (by norm_num : (1 : ℝ) ≤ 2) hgw z₀ zero_lt_one
  have hnear' : ∫⁻ t in Icc a₁ (a₁ + Δ), ∫⁻ z,
      G.indicator (fun z => ENNReal.ofReal (f₀ z)) z *
        (ball (Φ t z₀).1 1).indicator (fun x => ‖rieszForce s (x - (Φ t z₀).1)‖ₑ) (Φ t z).1
      ≤ nearConst (d := d) s M₀ N₀ * ENNReal.ofReal Δ := by
    refine hnear.trans ?_
    rw [hmin, Real.one_rpow, ENNReal.ofReal_one, one_mul]
    unfold nearConst
    gcongr
  -- pointwise split of the integrand
  have hpt : ∀ t ∈ Icc a₁ (a₁ + Δ), ∀ z : Phase d,
      G.indicator (fun z => ENNReal.ofReal (‖rieszForce s ((Φ t z).1 - (Φ t z₀).1)‖ * f₀ z)) z ≤
        G.indicator (fun z => ENNReal.ofReal (f₀ z)) z +
          G.indicator (fun z => ENNReal.ofReal (f₀ z)) z *
            (ball (Φ t z₀).1 1).indicator (fun x => ‖rieszForce s (x - (Φ t z₀).1)‖ₑ) (Φ t z).1 := by
    intro t _ z
    by_cases hz : z ∈ G
    · simp only [indicator_of_mem hz]
      have h := split_pointwise (d := d) hs0 (Φ t z₀).1 (Φ t z).1 (hf0 z)
      exact h.trans_eq (by ring)
    · simp [indicator_of_notMem hz]
  have hsplit : ∀ t ∈ Icc a₁ (a₁ + Δ), ∫⁻ z in G,
      ENNReal.ofReal (‖rieszForce s ((Φ t z).1 - (Φ t z₀).1)‖ * f₀ z) ≤
        (∫⁻ z, G.indicator (fun z => ENNReal.ofReal (f₀ z)) z) +
          ∫⁻ z, G.indicator (fun z => ENNReal.ofReal (f₀ z)) z *
            (ball (Φ t z₀).1 1).indicator (fun x => ‖rieszForce s (x - (Φ t z₀).1)‖ₑ) (Φ t z).1 := by
    intro t ht
    rw [← lintegral_indicator hGm, ← lintegral_add_left hFm]
    exact lintegral_mono (fun z => hpt t ht z)
  -- far part mass and the time integral
  have hF : ∫⁻ z, G.indicator (fun z => ENNReal.ofReal (f₀ z)) z ≤ ENNReal.ofReal M₁ :=
    (lintegral_mono (fun z => indicator_le_self _ _ z)).trans hM₁
  calc ∫⁻ t in Icc a₁ (a₁ + Δ), ∫⁻ z in G,
        ENNReal.ofReal (‖rieszForce s ((Φ t z).1 - (Φ t z₀).1)‖ * f₀ z)
      ≤ ∫⁻ t in Icc a₁ (a₁ + Δ), ((∫⁻ z, G.indicator (fun z => ENNReal.ofReal (f₀ z)) z) +
          ∫⁻ z, G.indicator (fun z => ENNReal.ofReal (f₀ z)) z *
            (ball (Φ t z₀).1 1).indicator (fun x => ‖rieszForce s (x - (Φ t z₀).1)‖ₑ) (Φ t z).1) :=
        setLIntegral_mono' measurableSet_Icc hsplit
    _ = (∫⁻ z, G.indicator (fun z => ENNReal.ofReal (f₀ z)) z) * ENNReal.ofReal Δ +
          ∫⁻ t in Icc a₁ (a₁ + Δ), ∫⁻ z, G.indicator (fun z => ENNReal.ofReal (f₀ z)) z *
            (ball (Φ t z₀).1 1).indicator (fun x => ‖rieszForce s (x - (Φ t z₀).1)‖ₑ) (Φ t z).1 := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Icc,
          add_sub_cancel_left]
    _ ≤ ENNReal.ofReal M₁ * ENNReal.ofReal Δ + nearConst (d := d) s M₀ N₀ * ENNReal.ofReal Δ :=
        add_le_add (by gcongr) hnear'
    _ = (nearConst (d := d) s M₀ N₀ + ENNReal.ofReal M₁) * ENNReal.ofReal Δ := by ring
    _ = ENNReal.ofReal ((nearConst (d := d) s M₀ N₀ + ENNReal.ofReal M₁).toReal * Δ) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin0]

end KineticRiesz.Impl.LaneK.X7gSmall
