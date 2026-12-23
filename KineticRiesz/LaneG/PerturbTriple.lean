module

public import KineticRiesz.LaneG.PerturbTripleScalar
public import KineticRiesz.Frozen.LaneG.IsGroupOrbit
public import KineticRiesz.Frozen.LaneG.TripleRef
public import KineticRiesz.Frozen.LaneG.IsMeanZero

/-!
# lem:perturb, sec:triple#asymptotics: `triple_asymptotics` at Lane G's interface
`IFACE_perturb_v1` (sha256 6ce17546…), statement copied byte-for-byte. Author Lane H.

The energy (`KineticRiesz.LaneG.groupEnergy`, conserved) bounds the velocities and the pair distances from
below on a ball around `tripleRef 0`; the order of the three particles is preserved; the scalar analysis
`tri_scalar` (in `PerturbTripleScalar`) gives the linear growth of both gaps in both time directions.
-/

set_option autoImplicit false

public section

noncomputable section

namespace KineticRiesz.Impl.LaneG.Perturb

open Set Filter Topology KineticRiesz.LaneG

theorem tri_pos1_norm (y : Pos 1) : ‖y‖ = |y 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

theorem tri_force_comp (s : ℝ) (Z : Config 1 3) (a : Fin 3) :
    (pairField 1 (rieszForce s) Z a).2 0 = ∑ b ∈ Finset.univ.filter (· ≠ a),
      (|(Z a).1 0 - (Z b).1 0| ^ (s + 2))⁻¹ * ((Z a).1 0 - (Z b).1 0) := by
  simp [pairField, rieszForce, tri_pos1_norm]

theorem tri_kpos (s : ℝ) {r : ℝ} (hr : 0 < r) : (|r| ^ (s + 2))⁻¹ * r = r ^ (-(s + 1)) := by
  rw [abs_of_pos hr, ← Real.rpow_neg hr.le, ← Real.rpow_add_one hr.ne']
  congr 1; ring

theorem tri_kneg (s : ℝ) {a b : ℝ} (h : a < b) :
    (|a - b| ^ (s + 2))⁻¹ * (a - b) = -((b - a) ^ (-(s + 1))) := by
  rw [abs_sub_comm, show a - b = -(b - a) by ring, mul_neg, tri_kpos s (by linarith)]

/-- the accelerations of the ordered triple -/
theorem tri_force_ordered (s : ℝ) (Z : Config 1 3) (h01 : (Z 0).1 0 < (Z 1).1 0)
    (h12 : (Z 1).1 0 < (Z 2).1 0) :
    (pairField 1 (rieszForce s) Z 0).2 0 =
        -(((Z 1).1 0 - (Z 0).1 0) ^ (-(s + 1))) - ((Z 2).1 0 - (Z 0).1 0) ^ (-(s + 1)) ∧
      (pairField 1 (rieszForce s) Z 1).2 0 =
        ((Z 1).1 0 - (Z 0).1 0) ^ (-(s + 1)) - ((Z 2).1 0 - (Z 1).1 0) ^ (-(s + 1)) ∧
      (pairField 1 (rieszForce s) Z 2).2 0 =
        ((Z 2).1 0 - (Z 0).1 0) ^ (-(s + 1)) + ((Z 2).1 0 - (Z 1).1 0) ^ (-(s + 1)) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [tri_force_comp, Finset.sum_filter, Fin.sum_univ_three] <;> simp
  · rw [tri_kneg s h01, tri_kneg s (h01.trans h12)]; ring_nf
  · rw [tri_kpos s (by linarith), tri_kneg s h12]; ring_nf
  · rw [tri_kpos s (by linarith), tri_kpos s (by linarith)]; ring_nf

theorem tri_deriv_comp {u : ℝ → Config 1 3} {F : ℝ → Config 1 3} (hu : ∀ t, HasDerivAt u (F t) t)
    (a : Fin 3) (t : ℝ) :
    HasDerivAt (fun t => (u t a).1 0) ((F t a).1 0) t ∧
      HasDerivAt (fun t => (u t a).2 0) ((F t a).2 0) t := by
  constructor
  · exact ((EuclideanSpace.proj (0 : Fin 1)).comp ((ContinuousLinearMap.fst ℝ (Pos 1) (Pos 1)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Phase 1) a))).hasFDerivAt.comp_hasDerivAt
      t (hu t)
  · exact ((EuclideanSpace.proj (0 : Fin 1)).comp ((ContinuousLinearMap.snd ℝ (Pos 1) (Pos 1)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Phase 1) a))).hasFDerivAt.comp_hasDerivAt
      t (hu t)

/-- coordinates near the reference triple -/
theorem tri_ball {X : Config 1 3} {r : ℝ} (hX : X ∈ Metric.ball (tripleRef (0 : Fin 1)) r) :
    |(X 0).1 0 + 1| < r ∧ |(X 1).1 0| < r ∧ |(X 2).1 0 - 1| < r ∧ ∀ a, ‖(X a).2‖ < r := by
  have hd : ∀ a, dist (X a) (tripleRef 0 a) < r := fun a =>
    lt_of_le_of_lt (dist_le_pi_dist X _ a) (Metric.mem_ball.1 hX)
  have h1 : ∀ a, ‖(X a).1 - (tripleRef 0 a).1‖ < r := fun a => by
    have := hd a; rw [Prod.dist_eq] at this; rw [← dist_eq_norm]
    exact (le_max_left _ _).trans_lt this
  have h2 : ∀ a, ‖(X a).2 - (tripleRef 0 a).2‖ < r := fun a => by
    have := hd a; rw [Prod.dist_eq] at this; rw [← dist_eq_norm]
    exact (le_max_right _ _).trans_lt this
  refine ⟨?_, ?_, ?_, fun a => ?_⟩
  · have := h1 0; rw [tri_pos1_norm] at this; simpa [tripleRef] using this
  · have := h1 1; rw [tri_pos1_norm] at this; simpa [tripleRef] using this
  · have := h1 2; rw [tri_pos1_norm] at this; simpa [tripleRef] using this
  · have := h2 a; fin_cases a <;> simpa [tripleRef] using this

/-- pairwise distances `≥ 1/2` in the ball of radius `1/4` -/
theorem tri_ball_sep {X : Config 1 3} {r : ℝ} (hr : r ≤ 1 / 4)
    (hX : X ∈ Metric.ball (tripleRef (0 : Fin 1)) r) :
    ∀ i j : Fin 3, i ≠ j → 1 / 2 ≤ ‖(X i).1 - (X j).1‖ := by
  obtain ⟨h0, h1, h2, -⟩ := tri_ball hX
  rw [abs_lt] at h0 h1 h2
  intro i j hij
  rw [tri_pos1_norm]
  simp only [PiLp.sub_apply]
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
    first
    | (rw [abs_of_neg (by linarith)]; linarith)
    | (rw [abs_of_pos (by linarith)]; linarith)

theorem tri_pot_le {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {y : Pos 1} (hy : 1 / 2 ≤ ‖y‖) :
    KineticRiesz.rieszPotential s y ≤ 2 / s := by
  simp only [KineticRiesz.rieszPotential, hs.ne', ite_false]
  have h1 : ‖y‖ ^ (-s) ≤ (1 / 2 : ℝ) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hy (by linarith)
  have h2 : (1 / 2 : ℝ) ^ (-s) = 2 ^ s := by
    rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]; norm_num
  have h3 : (2 : ℝ) ^ s ≤ 2 := by
    calc (2 : ℝ) ^ s ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
      _ = 2 := Real.rpow_one 2
  exact div_le_div_of_nonneg_right (by linarith) hs.le

/-- the energy is bounded on the ball of radius `1/4` -/
theorem tri_energy_le {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {X : Config 1 3} {r : ℝ} (hr : r ≤ 1 / 4)
    (hX : X ∈ Metric.ball (tripleRef (0 : Fin 1)) r) : groupEnergy s 1 X ≤ 1 + 9 / s := by
  obtain ⟨-, -, -, hv⟩ := tri_ball hX
  have hsep := tri_ball_sep hr hX
  unfold groupEnergy
  have hkin : ∑ i, ‖(X i).2‖ ^ 2 / 2 ≤ 1 := by
    rw [Fin.sum_univ_three]
    have : ∀ a, ‖(X a).2‖ ^ 2 / 2 ≤ 1 / 3 := fun a => by
      have h := hv a; have h0 := norm_nonneg (X a).2; nlinarith
    linarith [this 0, this 1, this 2]
  have hpot : ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i),
      KineticRiesz.rieszPotential s ((X i).1 - (X j).1) ≤ 18 / s := by
    calc ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i), KineticRiesz.rieszPotential s ((X i).1 - (X j).1)
        ≤ ∑ i : Fin 3, ∑ _j ∈ Finset.univ.filter (· ≠ i), 2 / s :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
            tri_pot_le hs hs1 (hsep i j (Ne.symm (Finset.mem_filter.1 hj).2))
      _ ≤ ∑ i : Fin 3, ∑ _j : Fin 3, 2 / s :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = 18 / s := by simp; ring
  have : (1 : ℝ) / 2 * (18 / s) = 9 / s := by ring
  nlinarith

/-- a continuous function bounded away from zero keeps its sign -/
theorem tri_sign {g : ℝ → ℝ} (hg : Continuous g) {c0 : ℝ} (hc0 : 0 < c0) (h : ∀ t, c0 ≤ |g t|)
    (h0 : 0 < g 0) : ∀ t, c0 ≤ g t := by
  intro t
  by_contra hlt
  have hneg : g t < 0 := by
    rcases le_or_gt 0 (g t) with h' | h'
    · exact absurd (by have := h t; rwa [abs_of_nonneg h'] at this) hlt
    · exact h'
  obtain ⟨τ, hτ⟩ := intermediate_value_univ t 0 hg ⟨hneg.le, h0.le⟩
  have := h τ
  rw [hτ, abs_zero] at this
  linarith

/-- sec:triple#asymptotics (l.6062-6110), unit coupling: near the reference triple every isolated
triple orbit has all internal distances `≥ c (1 + |τ|)` and bounded velocities, for all `τ`. -/
theorem triple_asymptotics (s : ℝ) (hs : 0 < s ∧ s < 1) :
    ∃ U ∈ 𝓝 (tripleRef (0 : Fin 1)), ∃ c Cv : ℝ, 0 < c ∧ 0 < Cv ∧
      U ⊆ {X : Config 1 3 | NoCollision X} ∧
      ∀ X ∈ U, IsMeanZero X → ∀ u : ℝ → Config 1 3, IsGroupOrbit s 1 u → u 0 = X →
        ∀ τ : ℝ, (∀ a b : Fin 3, a ≠ b → c * (1 + |τ|) ≤ ‖(u τ a).1 - (u τ b).1‖) ∧
          ∀ a : Fin 3, ‖(u τ a).2‖ ≤ Cv := by
  obtain ⟨hs0, hs1⟩ := hs
  have hEmax : 0 < 1 + 9 / s := by positivity
  obtain ⟨V, hVdef⟩ : ∃ V, V = Real.sqrt (2 * (1 + 9 / s)) := ⟨_, rfl⟩
  have hV : 0 < V := hVdef ▸ Real.sqrt_pos.2 (by positivity)
  obtain ⟨c0, hc0def⟩ : ∃ c0, c0 = (s * (2 * (1 + 9 / s))) ^ (-1 / s) := ⟨_, rfl⟩
  have hc0 : 0 < c0 := hc0def ▸ Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨ε, hε, c, hc, H⟩ := tri_scalar hs0 hc0 hV.le
  have hr : min ε (1 / 4) ≤ 1 / 4 := min_le_right _ _
  refine ⟨Metric.ball (tripleRef 0) (min ε (1 / 4)),
    Metric.ball_mem_nhds _ (lt_min hε (by norm_num)), c, V, hc, hV, ?_, ?_⟩
  · intro X hX i j hij
    have := tri_ball_sep hr hX i j hij
    intro heq
    rw [heq, sub_self, norm_zero] at this
    norm_num at this
  intro X hX _ u hu hu0 τ
  -- energy
  have hE : ∀ t, groupEnergy s 1 (u t) ≤ 1 + 9 / s := by
    intro t
    have hsol : ∀ a b : ℝ, ∀ t ∈ Icc a b, NoCollision (u t) ∧
        HasDerivWithinAt u (pairField 1 (rieszForce s) (u t)) (Icc a b) t :=
      fun a b t _ => ⟨hu.1 t, (hu.2 t).hasDerivWithinAt⟩
    have hEX : groupEnergy s 1 (u t) = groupEnergy s 1 X := by
      rcases le_total 0 t with ht | ht
      · rw [groupEnergy_eq s 1 (hsol 0 t) t ⟨ht, le_rfl⟩, hu0]
      · rw [← hu0, groupEnergy_eq s 1 (hsol t 0) 0 ⟨ht, le_rfl⟩]
    rw [hEX]
    exact tri_energy_le hs0 hs1.le hr hX
  have hvel : ∀ t a, ‖(u t a).2‖ ≤ V := by
    intro t a
    have h := (energy_bounds hs0 one_pos (u t)).1 a
    have h2 : ‖(u t a).2‖ ^ 2 ≤ 2 * (1 + 9 / s) := by linarith [hE t]
    have := Real.abs_le_sqrt h2
    rwa [abs_of_nonneg (norm_nonneg _), ← hVdef] at this
  have hdist : ∀ t a b, a ≠ b → c0 ≤ ‖(u t a).1 - (u t b).1‖ := by
    intro t a b hab
    have h := (energy_bounds hs0 one_pos (u t)).2 a b hab
    have hpot : KineticRiesz.rieszPotential s ((u t a).1 - (u t b).1) ≤ 2 * (1 + 9 / s) := by
      linarith [hE t]
    rw [hc0def]
    exact dist_lower_of_potential hs0 (by positivity) (sub_ne_zero.2 (hu.1 t a b hab)) hpot
  -- scalar coordinates
  have hder := tri_deriv_comp hu.2
  have hcont : ∀ a, Continuous fun t => (u t a).1 0 := fun a =>
    continuous_iff_continuousAt.2 fun t => (hder a t).1.continuousAt
  obtain ⟨b0, b1, b2, -⟩ := tri_ball hX
  rw [abs_lt] at b0 b1 b2
  have hX0 : ∀ a, (u 0 a).1 0 = (X a).1 0 := fun a => by rw [hu0]
  have hgap1 : ∀ t, c0 ≤ (u t 1).1 0 - (u t 0).1 0 := by
    refine tri_sign ((hcont 1).sub (hcont 0)) hc0 (fun t => ?_) ?_
    · have := hdist t 1 0 (by decide); rwa [tri_pos1_norm, PiLp.sub_apply] at this
    · show 0 < (u 0 1).1 0 - (u 0 0).1 0
      rw [hX0, hX0]; linarith [min_le_right ε (1 / 4)]
  have hgap2 : ∀ t, c0 ≤ (u t 2).1 0 - (u t 1).1 0 := by
    refine tri_sign ((hcont 2).sub (hcont 1)) hc0 (fun t => ?_) ?_
    · have := hdist t 2 1 (by decide); rwa [tri_pos1_norm, PiLp.sub_apply] at this
    · show 0 < (u 0 2).1 0 - (u 0 1).1 0
      rw [hX0, hX0]; linarith [min_le_right ε (1 / 4)]
  have hord : ∀ t, (u t 0).1 0 < (u t 1).1 0 ∧ (u t 1).1 0 < (u t 2).1 0 := fun t =>
    ⟨by linarith [hgap1 t], by linarith [hgap2 t]⟩
  have hacc := fun t => tri_force_ordered s (u t) (hord t).1 (hord t).2
  have hvelc : ∀ t a, |(u t a).2 0| ≤ V := fun t a => by
    have := hvel t a; rwa [tri_pos1_norm] at this
  have hεr : min ε (1 / 4) ≤ ε := min_le_left _ _
  have hv0 : ∀ a, |(u 0 a).2 0| ≤ ε := fun a => by
    obtain ⟨-, -, -, hva⟩ := tri_ball hX
    have := hva a; rw [tri_pos1_norm, ← hu0] at this; linarith
  obtain ⟨g1, g2⟩ := H (fun t => (u t 0).1 0) (fun t => (u t 1).1 0) (fun t => (u t 2).1 0)
    (fun t => (u t 0).2 0) (fun t => (u t 1).2 0) (fun t => (u t 2).2 0)
    (fun t => (hder 0 t).1) (fun t => (hder 1 t).1) (fun t => (hder 2 t).1)
    (fun t => ((hder 0 t).2).congr_deriv (hacc t).1)
    (fun t => ((hder 1 t).2).congr_deriv (hacc t).2.1)
    (fun t => ((hder 2 t).2).congr_deriv (hacc t).2.2)
    (fun t => ⟨hgap1 t, hgap2 t⟩) (fun t => ⟨hvelc t 0, hvelc t 1, hvelc t 2⟩)
    (by rw [hX0, abs_le]; constructor <;> linarith)
    (by rw [hX0, abs_le]; constructor <;> linarith)
    (by rw [hX0, abs_le]; constructor <;> linarith)
    (hv0 0) (hv0 1) (hv0 2) τ
  simp only at g1 g2
  have hcτ : 0 ≤ c * (1 + |τ|) := by positivity
  refine ⟨fun a b hab => ?_, fun a => hvel τ a⟩
  rw [tri_pos1_norm, PiLp.sub_apply]
  obtain ⟨o1, o2⟩ := hord τ
  fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
    first
    | exact le_abs.2 (Or.inl (by linarith))
    | exact le_abs.2 (Or.inr (by linarith))

end KineticRiesz.Impl.LaneG.Perturb
