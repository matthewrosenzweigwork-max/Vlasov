module

public import KineticRiesz.Impl.LaneD.TriCompare
public import KineticRiesz.LaneG.PerturbTriple

/-!
# th:failure (i), node Fi6 parts c-f: triple orbits on the line near `tripleRef`

Author: worker-D. Reviewer: worker-B. Route PRD-48 (accepted).

Source: l.6026-6067 ("all pair distances are comparable to `1+|t|`", "the limiting velocity vectors
`U±` exist and depend [continuously] on the phase").

Reuse (provenance): `triple_asymptotics`, `tri_ball`, `tri_sign`, `tri_force_ordered`,
`tri_deriv_comp`, `tri_pos1_norm` (staged `KineticRiesz.LaneG.PerturbTriple`, author H/G) and
`tri_rpow_diff` (staged `PerturbTripleScalar`).

* `tri_setup`: a ball `ball tripleRef r` (`r ≤ 1/4`) of collision-free phases on which every
  mean-zero orbit is ordered with both gaps `≥ c (1+|t|)` for all `t`;
* `norm_triAcc_le`, `norm_triAcc_sub_le`: the force and its Lipschitz bound outside `c(1+t)`;
* `tri_lim_exists`: the velocities converge at `+∞`;
* `tri_cmp`: two orbits stay `Λ`-close in velocity and `(1+t)Λ`-close in position, and their limiting
  velocities differ by at most `Λ = 2 dist(X,Y) e^{L/s}`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.FailTriple

open Set Filter Topology Metric KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Perturb

/-- positions of a triple -/
@[expose] def triPos (Z : Config 1 3) : Fin 3 → Pos 1 := fun a => (Z a).1

/-- velocities of a triple -/
@[expose] def triVel (Z : Config 1 3) : Fin 3 → Pos 1 := fun a => (Z a).2

/-- accelerations of a triple (unit coupling) -/
@[expose] def triAcc (s : ℝ) (Z : Config 1 3) : Fin 3 → Pos 1 :=
  fun a => (pairField 1 (rieszForce s) Z a).2

theorem hasDerivAt_triPos {s : ℝ} {u : ℝ → Config 1 3} (hu : IsGroupOrbit s 1 u) (t : ℝ) :
    HasDerivAt (fun t => triPos (u t)) (triVel (u t)) t := by
  rw [hasDerivAt_pi]
  intro a
  exact ((ContinuousLinearMap.fst ℝ (Pos 1) (Pos 1)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Phase 1) a)).hasFDerivAt.comp_hasDerivAt
      t (hu.2 t)

theorem hasDerivAt_triVel {s : ℝ} {u : ℝ → Config 1 3} (hu : IsGroupOrbit s 1 u) (t : ℝ) :
    HasDerivAt (fun t => triVel (u t)) (triAcc s (u t)) t := by
  rw [hasDerivAt_pi]
  intro a
  exact ((ContinuousLinearMap.snd ℝ (Pos 1) (Pos 1)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Phase 1) a)).hasFDerivAt.comp_hasDerivAt
      t (hu.2 t)

theorem norm_triPos_sub_le (Z Z' : Config 1 3) : ‖triPos Z - triPos Z'‖ ≤ dist Z Z' := by
  refine (pi_norm_le_iff_of_nonneg dist_nonneg).2 fun a => ?_
  calc ‖triPos Z a - triPos Z' a‖ = ‖(Z a - Z' a).1‖ := rfl
    _ ≤ ‖Z a - Z' a‖ := norm_fst_le _
    _ = dist (Z a) (Z' a) := (dist_eq_norm _ _).symm
    _ ≤ dist Z Z' := dist_le_pi_dist Z Z' a

theorem norm_triVel_sub_le (Z Z' : Config 1 3) : ‖triVel Z - triVel Z'‖ ≤ dist Z Z' := by
  refine (pi_norm_le_iff_of_nonneg dist_nonneg).2 fun a => ?_
  calc ‖triVel Z a - triVel Z' a‖ = ‖(Z a - Z' a).2‖ := rfl
    _ ≤ ‖Z a - Z' a‖ := norm_snd_le _
    _ = dist (Z a) (Z' a) := (dist_eq_norm _ _).symm
    _ ≤ dist Z Z' := dist_le_pi_dist Z Z' a

/-- the neighbourhood: ordered orbits with gaps `≥ c (1+|t|)` (from `triple_asymptotics`) -/
theorem tri_setup {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ r c : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ 0 < c ∧
      ball (tripleRef (0 : Fin 1)) r ⊆ {X : Config 1 3 | NoCollision X} ∧
      ∀ X ∈ ball (tripleRef (0 : Fin 1)) r, IsMeanZero X → ∀ u : ℝ → Config 1 3,
        IsGroupOrbit s 1 u → u 0 = X → ∀ t,
          c * (1 + |t|) ≤ (u t 1).1 0 - (u t 0).1 0 ∧ c * (1 + |t|) ≤ (u t 2).1 0 - (u t 1).1 0 := by
  obtain ⟨U, hU, c, Cv, hc, -, hUnc, hasym⟩ := triple_asymptotics s ⟨hs, hs1⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hsub : ball (tripleRef (0 : Fin 1)) (min ε (1 / 4)) ⊆ U :=
    (ball_subset_ball (min_le_left _ _)).trans hball
  refine ⟨min ε (1 / 4), c, lt_min hε (by norm_num), min_le_right _ _, hc,
    fun X hX => hUnc (hsub hX), ?_⟩
  intro X hX hmz u hu hu0 t
  have hg := fun τ => (hasym X (hsub hX) hmz u hu hu0 τ).1
  have hder := tri_deriv_comp hu.2
  have hcont : ∀ a, Continuous fun t => (u t a).1 0 := fun a =>
    continuous_iff_continuousAt.2 fun t => (hder a t).1.continuousAt
  obtain ⟨b0, b1, b2, -⟩ := tri_ball hX
  rw [abs_lt] at b0 b1 b2
  have hr := min_le_right ε (1 / 4 : ℝ)
  have hX0 : ∀ a, (u 0 a).1 0 = (X a).1 0 := fun a => by rw [hu0]
  have key : ∀ a b : Fin 3, a ≠ b → ∀ τ, c * (1 + |τ|) ≤ |(u τ b).1 0 - (u τ a).1 0| := by
    intro a b hab τ
    have := hg τ b a (Ne.symm hab)
    rwa [tri_pos1_norm, PiLp.sub_apply] at this
  have hc1 : ∀ τ : ℝ, c ≤ c * (1 + |τ|) := fun τ =>
    le_mul_of_one_le_right hc.le (by linarith [abs_nonneg τ])
  have g1 : ∀ τ, c ≤ (u τ 1).1 0 - (u τ 0).1 0 :=
    tri_sign ((hcont 1).sub (hcont 0)) hc (fun τ => (hc1 τ).trans (key 0 1 (by decide) τ))
      (by show 0 < (u 0 1).1 0 - (u 0 0).1 0; rw [hX0, hX0]; linarith)
  have g2 : ∀ τ, c ≤ (u τ 2).1 0 - (u τ 1).1 0 :=
    tri_sign ((hcont 2).sub (hcont 1)) hc (fun τ => (hc1 τ).trans (key 1 2 (by decide) τ))
      (by show 0 < (u 0 2).1 0 - (u 0 1).1 0; rw [hX0, hX0]; linarith)
  refine ⟨?_, ?_⟩
  · have := key 0 1 (by decide) t
    rwa [abs_of_pos (show (0 : ℝ) < (u t 1).1 0 - (u t 0).1 0 by linarith [g1 t])] at this
  · have := key 1 2 (by decide) t
    rwa [abs_of_pos (show (0 : ℝ) < (u t 2).1 0 - (u t 1).1 0 by linarith [g2 t])] at this

/-! ### scalar force bounds -/

theorem k_le {s μ g : ℝ} (hs : 0 < s) (hμ : 0 < μ) (hg : μ ≤ g) :
    0 ≤ g ^ (-(s + 1)) ∧ g ^ (-(s + 1)) ≤ μ ^ (-(s + 1)) :=
  ⟨Real.rpow_nonneg (hμ.le.trans hg) _, Real.rpow_le_rpow_of_nonpos hμ hg (by linarith)⟩

theorem acc_abs_le {s μ x0 x1 x2 : ℝ} (hs : 0 < s) (hμ : 0 < μ) (h1 : μ ≤ x1 - x0)
    (h2 : μ ≤ x2 - x1) :
    |-((x1 - x0) ^ (-(s + 1))) - (x2 - x0) ^ (-(s + 1))| ≤ 2 * μ ^ (-(s + 1)) ∧
      |(x1 - x0) ^ (-(s + 1)) - (x2 - x1) ^ (-(s + 1))| ≤ 2 * μ ^ (-(s + 1)) ∧
      |(x2 - x0) ^ (-(s + 1)) + (x2 - x1) ^ (-(s + 1))| ≤ 2 * μ ^ (-(s + 1)) := by
  obtain ⟨a0, a1⟩ := k_le hs hμ h1
  obtain ⟨b0, b1⟩ := k_le hs hμ h2
  obtain ⟨c0, c1⟩ := k_le hs hμ (by linarith : μ ≤ x2 - x0)
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
    abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem acc_sub_abs_le {s μ P x0 x1 x2 y0 y1 y2 : ℝ} (hs : 0 < s) (hμ : 0 < μ)
    (hx1 : μ ≤ x1 - x0) (hx2 : μ ≤ x2 - x1) (hy1 : μ ≤ y1 - y0) (hy2 : μ ≤ y2 - y1)
    (h0 : |x0 - y0| ≤ P) (h1 : |x1 - y1| ≤ P) (h2 : |x2 - y2| ≤ P) :
    |(-((x1 - x0) ^ (-(s + 1))) - (x2 - x0) ^ (-(s + 1))) -
        (-((y1 - y0) ^ (-(s + 1))) - (y2 - y0) ^ (-(s + 1)))| ≤
        4 * (s + 1) * μ ^ (-(s + 1) - 1) * P ∧
      |((x1 - x0) ^ (-(s + 1)) - (x2 - x1) ^ (-(s + 1))) -
        ((y1 - y0) ^ (-(s + 1)) - (y2 - y1) ^ (-(s + 1)))| ≤
        4 * (s + 1) * μ ^ (-(s + 1) - 1) * P ∧
      |((x2 - x0) ^ (-(s + 1)) + (x2 - x1) ^ (-(s + 1))) -
        ((y2 - y0) ^ (-(s + 1)) + (y2 - y1) ^ (-(s + 1)))| ≤
        4 * (s + 1) * μ ^ (-(s + 1) - 1) * P := by
  have hp : (0 : ℝ) ≤ s + 1 := by linarith
  set κ := (s + 1) * μ ^ (-(s + 1) - 1) with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg hp (Real.rpow_nonneg hμ.le _)
  rw [abs_le] at h0 h1 h2
  have piece : ∀ a b : ℝ, μ ≤ a → μ ≤ b → |a - b| ≤ 2 * P →
      |a ^ (-(s + 1)) - b ^ (-(s + 1))| ≤ κ * (2 * P) := fun a b ha hb hab =>
    (tri_rpow_diff hp hμ ha hb).trans (mul_le_mul_of_nonneg_left hab hκ0)
  have A := abs_le.1 (piece (x1 - x0) (y1 - y0) hx1 hy1 (abs_le.2 ⟨by linarith, by linarith⟩))
  have B := abs_le.1 (piece (x2 - x1) (y2 - y1) hx2 hy2 (abs_le.2 ⟨by linarith, by linarith⟩))
  have C := abs_le.1 (piece (x2 - x0) (y2 - y0) (by linarith) (by linarith)
    (abs_le.2 ⟨by linarith, by linarith⟩))
  have e : 4 * (s + 1) * μ ^ (-(s + 1) - 1) * P = 2 * (κ * (2 * P)) := by rw [hκ]; ring
  rw [e]
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
    abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem mul_rpow_one_add {c t p : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    (c * (1 + t)) ^ p = c ^ p * (1 + t) ^ p := Real.mul_rpow hc.le (by linarith)

/-! ### the force on ordered triples -/

theorem norm_triAcc_le {s c t : ℝ} (hs : 0 < s) (hc : 0 < c) (ht : 0 ≤ t) {Z : Config 1 3}
    (h1 : c * (1 + t) ≤ (Z 1).1 0 - (Z 0).1 0) (h2 : c * (1 + t) ≤ (Z 2).1 0 - (Z 1).1 0) :
    ‖triAcc s Z‖ ≤ 2 * c ^ (-(s + 1)) * (1 + t) ^ (-(s + 1)) := by
  have hμ : 0 < c * (1 + t) := mul_pos hc (by linarith)
  obtain ⟨e0, e1, e2⟩ := tri_force_ordered s Z (by linarith) (by linarith)
  obtain ⟨a0, a1, a2⟩ := acc_abs_le hs hμ h1 h2
  rw [mul_rpow_one_add hc ht, ← mul_assoc] at a0 a1 a2
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
  rw [tri_pos1_norm]
  fin_cases a
  · show |(pairField 1 (rieszForce s) Z 0).2 0| ≤ _; rw [e0]; exact a0
  · show |(pairField 1 (rieszForce s) Z 1).2 0| ≤ _; rw [e1]; exact a1
  · show |(pairField 1 (rieszForce s) Z 2).2 0| ≤ _; rw [e2]; exact a2

theorem norm_triAcc_sub_le {s c t : ℝ} (hs : 0 < s) (hc : 0 < c) (ht : 0 ≤ t) {Z Z' : Config 1 3}
    (h1 : c * (1 + t) ≤ (Z 1).1 0 - (Z 0).1 0) (h2 : c * (1 + t) ≤ (Z 2).1 0 - (Z 1).1 0)
    (h1' : c * (1 + t) ≤ (Z' 1).1 0 - (Z' 0).1 0) (h2' : c * (1 + t) ≤ (Z' 2).1 0 - (Z' 1).1 0) :
    ‖triAcc s Z - triAcc s Z'‖ ≤
      4 * (s + 1) * c ^ (-(s + 2)) * (1 + t) ^ (-(s + 2)) * ‖triPos Z - triPos Z'‖ := by
  have hμ : 0 < c * (1 + t) := mul_pos hc (by linarith)
  have hP : ∀ i, |(Z i).1 0 - (Z' i).1 0| ≤ ‖triPos Z - triPos Z'‖ := fun i => by
    have := norm_le_pi_norm (triPos Z - triPos Z') i
    rwa [Pi.sub_apply, tri_pos1_norm, PiLp.sub_apply] at this
  obtain ⟨e0, e1, e2⟩ := tri_force_ordered s Z (by linarith) (by linarith)
  obtain ⟨f0, f1, f2⟩ := tri_force_ordered s Z' (by linarith) (by linarith)
  obtain ⟨a0, a1, a2⟩ := acc_sub_abs_le hs hμ h1 h2 h1' h2' (hP 0) (hP 1) (hP 2)
  have hpow : (c * (1 + t)) ^ (-(s + 1) - 1) = c ^ (-(s + 2)) * (1 + t) ^ (-(s + 2)) := by
    rw [show -(s + 1) - 1 = -(s + 2) by ring, mul_rpow_one_add hc ht]
  have e : 4 * (s + 1) * (c * (1 + t)) ^ (-(s + 1) - 1) * ‖triPos Z - triPos Z'‖ =
      4 * (s + 1) * c ^ (-(s + 2)) * (1 + t) ^ (-(s + 2)) * ‖triPos Z - triPos Z'‖ := by
    rw [hpow]; ring
  rw [e] at a0 a1 a2
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
  rw [Pi.sub_apply, tri_pos1_norm, PiLp.sub_apply]
  fin_cases a
  · show |(pairField 1 (rieszForce s) Z 0).2 0 - (pairField 1 (rieszForce s) Z' 0).2 0| ≤ _
    rw [e0, f0]; exact a0
  · show |(pairField 1 (rieszForce s) Z 1).2 0 - (pairField 1 (rieszForce s) Z' 1).2 0| ≤ _
    rw [e1, f1]; exact a1
  · show |(pairField 1 (rieszForce s) Z 2).2 0 - (pairField 1 (rieszForce s) Z' 2).2 0| ≤ _
    rw [e2, f2]; exact a2

/-! ### limits and the two-orbit comparison -/

theorem tri_lim_exists {s c : ℝ} (hs : 0 < s) (hc : 0 < c) {u : ℝ → Config 1 3}
    (hu : IsGroupOrbit s 1 u)
    (hgap : ∀ t, c * (1 + |t|) ≤ (u t 1).1 0 - (u t 0).1 0 ∧
      c * (1 + |t|) ≤ (u t 2).1 0 - (u t 1).1 0) :
    ∃ ℓ, Tendsto (fun t => triVel (u t)) atTop (𝓝 ℓ) := by
  obtain ⟨ℓ, hℓ, -⟩ := cauchy_tail (K := 2 * c ^ (-(s + 1))) hs (hasDerivAt_triVel hu)
    (fun t ht => by
      obtain ⟨g1, g2⟩ := hgap t
      rw [abs_of_nonneg ht] at g1 g2
      exact norm_triAcc_le hs hc ht g1 g2)
  exact ⟨ℓ, hℓ⟩

/-- the two-orbit comparison (PRD-48, `β = 0`): `Λ = 2 dist(u 0, u' 0) e^{L/s}`,
`L = 4(s+1)c^{-(s+2)}` -/
theorem tri_cmp {s c : ℝ} (hs : 0 < s) (hc : 0 < c) {u u' : ℝ → Config 1 3}
    (hu : IsGroupOrbit s 1 u) (hu' : IsGroupOrbit s 1 u')
    (hgap : ∀ t, c * (1 + |t|) ≤ (u t 1).1 0 - (u t 0).1 0 ∧
      c * (1 + |t|) ≤ (u t 2).1 0 - (u t 1).1 0)
    (hgap' : ∀ t, c * (1 + |t|) ≤ (u' t 1).1 0 - (u' t 0).1 0 ∧
      c * (1 + |t|) ≤ (u' t 2).1 0 - (u' t 1).1 0) :
    (∀ t, 0 ≤ t →
      ‖triVel (u t) - triVel (u' t)‖ ≤
        2 * dist (u 0) (u' 0) * Real.exp (4 * (s + 1) * c ^ (-(s + 2)) / s) ∧
      ‖triPos (u t) - triPos (u' t)‖ ≤
        (1 + t) * (2 * dist (u 0) (u' 0) * Real.exp (4 * (s + 1) * c ^ (-(s + 2)) / s))) ∧
    ∃ ℓ ℓ', Tendsto (fun t => triVel (u t)) atTop (𝓝 ℓ) ∧
      Tendsto (fun t => triVel (u' t)) atTop (𝓝 ℓ') ∧
      ‖ℓ - ℓ'‖ ≤ 2 * dist (u 0) (u' 0) * Real.exp (4 * (s + 1) * c ^ (-(s + 2)) / s) := by
  set L := 4 * (s + 1) * c ^ (-(s + 2)) with hL
  have hL0 : 0 ≤ L := by positivity
  have hb := cmp_bound (L := L) (β := 0) hs hL0 le_rfl
    (p := fun t => triPos (u t) - triPos (u' t)) (q := fun t => triVel (u t) - triVel (u' t))
    (f := fun t => triAcc s (u t) - triAcc s (u' t))
    (fun t => (hasDerivAt_triPos hu t).sub (hasDerivAt_triPos hu' t))
    (fun t => (hasDerivAt_triVel hu t).sub (hasDerivAt_triVel hu' t))
    (fun t ht => by
      obtain ⟨g1, g2⟩ := hgap t
      obtain ⟨g1', g2'⟩ := hgap' t
      rw [abs_of_nonneg ht] at g1 g2 g1' g2'
      simp only [zero_mul, add_zero]
      exact norm_triAcc_sub_le hs hc ht g1 g2 g1' g2')
  have hΛ : (‖triPos (u 0) - triPos (u' 0)‖ + ‖triVel (u 0) - triVel (u' 0)‖ + 0 / s) *
      Real.exp (L / s) ≤ 2 * dist (u 0) (u' 0) * Real.exp (L / s) := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have := norm_triPos_sub_le (u 0) (u' 0)
    have := norm_triVel_sub_le (u 0) (u' 0)
    rw [zero_div, add_zero]; linarith
  have hb' : ∀ t, 0 ≤ t →
      ‖triVel (u t) - triVel (u' t)‖ ≤ 2 * dist (u 0) (u' 0) * Real.exp (L / s) ∧
      ‖triPos (u t) - triPos (u' t)‖ ≤ (1 + t) * (2 * dist (u 0) (u' 0) * Real.exp (L / s)) :=
    fun t ht => ⟨(hb t ht).1.trans hΛ,
      (hb t ht).2.trans (mul_le_mul_of_nonneg_left hΛ (by linarith))⟩
  refine ⟨hb', ?_⟩
  obtain ⟨ℓ, hℓ⟩ := tri_lim_exists hs hc hu hgap
  obtain ⟨ℓ', hℓ'⟩ := tri_lim_exists hs hc hu' hgap'
  exact ⟨ℓ, ℓ', hℓ, hℓ', le_of_tendsto (hℓ.sub hℓ').norm
    (eventually_atTop.2 ⟨0, fun t ht => (hb' t ht).1⟩)⟩

end KineticRiesz.Impl.LaneD.FailTriple
