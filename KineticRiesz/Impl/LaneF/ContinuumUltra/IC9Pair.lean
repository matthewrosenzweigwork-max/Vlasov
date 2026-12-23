module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.IC9Time
public import KineticRiesz.Impl.LaneF.ContinuumUltra.ICVelocity
public import KineticRiesz.Impl.LaneK.X7gJoint
public import KineticRiesz.Impl.LaneD.X7gFar

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open MeasureTheory Set Filter KineticRiesz
open KineticRiesz.Impl.LaneK.X7gGP5a KineticRiesz.Impl.LaneK.X7gJoint
open KineticRiesz.Impl.LaneD.X7g KineticRiesz.Impl.LaneI.X7gIC5
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Geometric screening applied to a differentiable relative trajectory and a monotone
clock that bounds both velocity increments. -/
theorem screened_far_of_relpath {b W Λ R : ℝ} (hW : 0 < W) (hWΛ : W ≤ Λ)
    {G : Set ℝ} (hG : MeasurableSet G) (hR : 0 < R)
    {Y V : ℝ → Pos d} {a : ℝ → ℝ} (hYc : Continuous Y) (haC : Continuous a)
    (ham : Monotone a) (haBound : ∀ t ∈ Icc (0 : ℝ) b, 0 ≤ a t ∧ a t ≤ 2 * Λ)
    (hDeriv : ∀ t ∈ Icc (0 : ℝ) b, HasDerivWithinAt Y (V t) (Icc 0 b) t)
    (hvel : ∀ t ∈ Icc (0 : ℝ) b, ∀ u ∈ Icc (0 : ℝ) b, ‖V t - V u‖ ≤ |a t - a u|)
    (hV : ∀ t ∈ G, t ∈ Icc (0 : ℝ) b → W ≤ ‖V t‖) :
    ∫⁻ t in Icc (0 : ℝ) b ∩ G, ENNReal.ofReal
      (if R ≤ ‖Y t‖ then ‖Y t‖ ^ (-3 : ℝ) else 0) ≤
      ENNReal.ofReal (40 * Λ / W ^ 2 * R ^ (-2 : ℝ)) := by
  let G' := Icc (0 : ℝ) b ∩ G
  have hG' : MeasurableSet G' := measurableSet_Icc.inter hG
  let μ : Measure ℝ := volume.restrict G'
  have hBall (r : ℝ) (hr0 : 0 < r) : μ {t | ‖Y t‖ < r} ≤
      ENNReal.ofReal ((80 / 3) * Λ / W ^ 2 * r) := by
    change (volume.restrict G') _ ≤ _
    rw [Measure.restrict_apply (measurableSet_lt hYc.norm.measurable measurable_const)]
    have hSet : {t | ‖Y t‖ < r} ∩ G' = {t ∈ Icc (0 : ℝ) b | t ∈ G' ∧ ‖Y t‖ < r} := by
      ext t
      simp only [mem_inter_iff, mem_ofPred_eq, G']
      tauto
    rw [hSet]
    exact screened_time_in_ball b hW hWΛ haC (ham.monotoneOn _) haBound hDeriv hvel
      (fun t ht => hV t ht.2 ht.1) hr0
  have hΛ0 : 0 ≤ Λ := hW.le.trans hWΛ
  have hC : 0 ≤ (80 / 3) * Λ / W ^ 2 := by positivity
  have hFar := lintegral_far_layer μ hYc.norm.measurable.aemeasurable
    (show 0 < (2 : ℝ) by norm_num) hR hC hBall
  have hConst : (80 / 3 : ℝ) * Λ / W ^ 2 * ((2 + 1) / 2) * R ^ (-2 : ℝ) =
      40 * Λ / W ^ 2 * R ^ (-2 : ℝ) := by ring
  rw [hConst] at hFar
  norm_num [μ, G'] at hFar ⊢
  exact hFar

/-- Extend the original relative paths by endpoint projection solely to provide globally
continuous test functions. On the physical interval the paths and their velocities are unchanged. -/
theorem relative_clock_data {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < (d : ℝ))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) (z z₀ : Phase d)
    {Λ : ℝ} (hΛ : ∀ z, 1 + accel s f Φ b z ≤ Λ) :
    let V := fun t => (Φ (pr b hb t) z).2 - (Φ (pr b hb t) z₀).2
    ∃ a : ℝ → ℝ, Continuous a ∧ Monotone a ∧
      (∀ t ∈ Icc (0 : ℝ) b, 0 ≤ a t ∧ a t ≤ 2 * Λ) ∧
      (∀ t ∈ Icc (0 : ℝ) b, ∀ u ∈ Icc (0 : ℝ) b, ‖V t - V u‖ ≤ |a t - a u|) := by
  intro V
  let U := fun (t : ℝ) (w : Phase d) => ‖rieszFieldSmooth s (f (pr b hb t)) (Φ (pr b hb t) w).1‖
  have hU (w : Phase d) : Continuous (fun t => U t w) := by
    exact (continuousOn_field_along hs0 hsd hb hf hΦ w).norm.comp_continuous
      (continuous_pr hb) (pr_mem hb)
  let a := fun t => ∫ u in (0 : ℝ)..t, (U u z + U u z₀)
  have hE : Continuous (fun u => U u z + U u z₀) := (hU z).add (hU z₀)
  have haC : Continuous a := intervalIntegral.continuous_primitive
    (fun u v => hE.intervalIntegrable u v) 0
  have haEq {t u : ℝ} (htu : t ≤ u) :
      a u - a t = ∫ v in t..u, (U v z + U v z₀) := by
    simp only [a]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hE.intervalIntegrable 0 t) (hE.intervalIntegrable t u)]
    ring
  have ham : Monotone a := by
    intro t u htu
    rw [← sub_nonneg, haEq htu]
    exact intervalIntegral.integral_nonneg htu fun v _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
  have heval (w : Phase d) {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) (hu : u ≤ b) :
      ∫ v in t..u, U v w = ∫ v in t..u, ‖rieszFieldSmooth s (f v) (Φ v w).1‖ := by
    refine intervalIntegral.integral_congr_Ioo_of_le htu fun v hv => ?_
    change ‖rieszFieldSmooth s (f (pr b hb v)) (Φ (pr b hb v) w).1‖ = _
    rw [pr_eq_self hb ⟨ht.trans hv.1.le, hv.2.le.trans hu⟩]
  have haB : a b = accel s f Φ b z + accel s f Φ b z₀ := by
    change (∫ u in (0 : ℝ)..b, (U u z + U u z₀)) = _
    unfold accel
    rw [intervalIntegral.integral_add ((hU z).intervalIntegrable _ _)
      ((hU z₀).intervalIntegrable _ _), heval z le_rfl hb.le le_rfl, heval z₀ le_rfl hb.le le_rfl]
  have haBound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) : 0 ≤ a t ∧ a t ≤ 2 * Λ := by
    have h0 : a 0 = 0 := intervalIntegral.integral_same
    refine ⟨?_, (ham ht.2).trans ?_⟩
    · simpa only [h0] using ham ht.1
    · rw [haB]
      linarith [hΛ z, hΛ z₀]
  have hvel : ∀ t ∈ Icc (0 : ℝ) b, ∀ u ∈ Icc (0 : ℝ) b, ‖V t - V u‖ ≤ |a t - a u| := by
    have hOne : ∀ t ∈ Icc (0 : ℝ) b, ∀ u ∈ Icc (0 : ℝ) b, t ≤ u →
        ‖V u - V t‖ ≤ |a u - a t| := by
      intro t ht u hu htu
      rw [abs_of_nonneg (sub_nonneg.2 (ham htu)), haEq htu,
        intervalIntegral.integral_add ((hU z).intervalIntegrable _ _)
          ((hU z₀).intervalIntegrable _ _), heval z ht.1 htu hu.2, heval z₀ ht.1 htu hu.2]
      have h := add_le_add (velocity_cost hs0 hsd hb hf hΦ ht.1 htu hu.2 z)
        (velocity_cost hs0 hsd hb hf hΦ ht.1 htu hu.2 z₀)
      change ‖(Φ (pr b hb u) z).2 - (Φ (pr b hb u) z₀).2 -
        ((Φ (pr b hb t) z).2 - (Φ (pr b hb t) z₀).2)‖ ≤ _
      rw [pr_eq_self hb ht, pr_eq_self hb hu]
      exact (le_of_eq (congrArg norm (show
        (Φ u z).2 - (Φ u z₀).2 - ((Φ t z).2 - (Φ t z₀).2) =
          ((Φ u z).2 - (Φ t z).2) - ((Φ u z₀).2 - (Φ t z₀).2) by abel))).trans
          ((norm_sub_le _ _).trans h)
    intro t ht u hu
    rcases le_total u t with hut | htu
    · exact hOne u hu t ht hut
    · simpa only [norm_sub_rev (V t) (V u), abs_sub_comm (a t) (a u)] using hOne t ht u hu htu
  exact ⟨a,haC,ham,haBound,hvel⟩

/-- Two trajectories, cumulative acceleration along exactly those trajectories, and the
time-in-ball estimate for every measurable velocity-screening set. -/
theorem physical_pair_screened_far {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < (d : ℝ))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {W Λ : ℝ} (hW : 0 < W) (hWΛ : W ≤ Λ)
    (z z₀ : Phase d) (hΛ : ∀ z, 1 + accel s f Φ b z ≤ Λ)
    {G : Set ℝ} (hG : MeasurableSet G)
    (hV : ∀ t ∈ G, t ∈ Icc (0 : ℝ) b → W ≤ ‖(Φ t z).2 - (Φ t z₀).2‖)
    {R : ℝ} (hR : 0 < R) :
    ∫⁻ t in Icc (0 : ℝ) b ∩ G,
        ENNReal.ofReal (if R ≤ ‖(Φ t z).1 - (Φ t z₀).1‖
          then ‖(Φ t z).1 - (Φ t z₀).1‖ ^ (-3 : ℝ) else 0) ≤
      ENNReal.ofReal (40 * Λ / W ^ 2 * R ^ (-2 : ℝ)) := by
  let Y := fun t : ℝ => (Φ (pr b hb t) z).1 - (Φ (pr b hb t) z₀).1
  let V := fun t : ℝ => (Φ (pr b hb t) z).2 - (Φ (pr b hb t) z₀).2
  have hr : (0 < s ∧ s < (d : ℝ)) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, by linarith⟩
  have hFlow (w : Phase d) : Continuous (fun t : ℝ => Φ (pr b hb t) w) :=
    (continuous_charFlow_joint hr hb hf hΦ).comp
      (continuous_id.prodMk continuous_const : Continuous (fun t : ℝ => (t,w)))
  have hYc : Continuous Y :=
    (continuous_fst.comp (hFlow z)).sub (continuous_fst.comp (hFlow z₀))
  obtain ⟨a,haC,ham,haBound,hvel⟩ := relative_clock_data hs0 hsd hb hf hΦ z z₀ hΛ
  have hDeriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) :
      HasDerivWithinAt Y (V t) (Icc 0 b) t := by
    have hΦ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) f 0 b Φ := hΦ
    have hd (w : Phase d) :
        HasDerivWithinAt (fun τ => (Φ τ w).1) (Φ t w).2 (Icc 0 b) t :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := Pos d) (F := Pos d)).comp_hasDerivWithinAt t (hΦ'.2 w t ht)
    simp only [V, pr_eq_self hb ht]
    refine ((hd z).sub (hd z₀)).congr ?_ ?_
    · intro u hu
      simp only [Y, pr_eq_self hb hu, Pi.sub_apply]
    · simp only [Y, pr_eq_self hb ht, Pi.sub_apply]
  have h' : ∀ t ∈ G, t ∈ Icc (0 : ℝ) b → W ≤ ‖V t‖ := by
    intro t ht ht'
    simpa only [V, pr_eq_self hb ht'] using hV t ht ht'
  have hFar := screened_far_of_relpath hW hWΛ hG hR
    (Y := Y) (V := V) hYc haC ham haBound hDeriv hvel h'
  refine (le_of_eq (setLIntegral_congr_fun (measurableSet_Icc.inter hG) fun t ht => ?_)).trans hFar
  simp only [Y, pr_eq_self hb ht.1]

end KineticRiesz.Impl.LaneF.ContinuumUltra
