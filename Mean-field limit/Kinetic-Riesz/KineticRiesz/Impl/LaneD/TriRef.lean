module

public import KineticRiesz.Impl.LaneD.TriLimits

/-!
# th:failure (i), node Fi7 part a: the reference triple and the mode equation along it

Author: worker-D. Reviewer: worker-B. Route PRD-49 (accepted).

Source: l.6030-6036 (reference `(-r, 0, r)`, `r'' = c r^{-s-1}`, `r(0) = 1`, `r'(0) = 0`), eq:mode
l.6069-6073 (`a'' = -k r^{-s-2} a`, `k = 3(s+1)`, `a(0) = 1`, `a'(0) = 0`).

* `tri_momentum`: ordered orbits with mean-zero data keep `Σ x = Σ v = 0`;
* `tri_mid_acc_le`: `|x₁''| ≤ 3(s+1) c^{-(s+2)} (1+t)^{-(s+2)} |x₁|` (mean zero: `g₀ - g₂ = 3x₁`);
* `exists_refMode`: one autonomous system on `Config 1 3 × (ℝ × ℝ)` carries the reference orbit and
  the mode equation along it; global existence from the staged continuation theorem
  `KineticRiesz.ODECont.exists_global_of_apriori` with the a-priori bounds `apriori_group` (orbit) and
  `norm_le_of_linear_growth` (mode), both staged (lane G);
* `tri_ref_package`: the reference orbit `Z` (with `x₁ ≡ 0`, `x₀ = -x₂` on `t ≥ 0`) and the mode
  solution `a` along it.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.FailTriple

open Set Filter Topology Metric KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Perturb

/-! ### momentum -/

theorem triAcc_sum (s : ℝ) {Z : Config 1 3} (h01 : (Z 0).1 0 < (Z 1).1 0)
    (h12 : (Z 1).1 0 < (Z 2).1 0) :
    (triAcc s Z 0) 0 + (triAcc s Z 1) 0 + (triAcc s Z 2) 0 = 0 := by
  obtain ⟨e0, e1, e2⟩ := tri_force_ordered s Z h01 h12
  simp only [triAcc]; rw [e0, e1, e2]; ring

theorem tri_momentum {s c : ℝ} (hc : 0 < c) {u : ℝ → Config 1 3} (hu : IsGroupOrbit s 1 u)
    (hgap : ∀ t, c * (1 + |t|) ≤ (u t 1).1 0 - (u t 0).1 0 ∧
      c * (1 + |t|) ≤ (u t 2).1 0 - (u t 1).1 0) (hmz : IsMeanZero (u 0)) :
    ∀ t, (u t 0).1 0 + (u t 1).1 0 + (u t 2).1 0 = 0 ∧
      (u t 0).2 0 + (u t 1).2 0 + (u t 2).2 0 = 0 := by
  have hder := tri_deriv_comp hu.2
  have hpos : ∀ t, 0 < c * (1 + |t|) := fun t => mul_pos hc (by positivity)
  have hSV : ∀ t, HasDerivAt (fun t => (u t 0).2 0 + (u t 1).2 0 + (u t 2).2 0) 0 t := by
    intro t
    have h := (((hder 0 t).2.add (hder 1 t).2).add (hder 2 t).2)
    have hs := triAcc_sum s (Z := u t) (by linarith [(hgap t).1, hpos t])
      (by linarith [(hgap t).2, hpos t])
    simp only [triAcc] at hs
    rwa [hs] at h
  have hv0 : (u 0 0).2 0 + (u 0 1).2 0 + (u 0 2).2 0 = 0 := by
    have := congrArg (fun y : Pos 1 => y 0) hmz.2
    simpa [Fin.sum_univ_three] using this
  have hx0 : (u 0 0).1 0 + (u 0 1).1 0 + (u 0 2).1 0 = 0 := by
    have := congrArg (fun y : Pos 1 => y 0) hmz.1
    simpa [Fin.sum_univ_three] using this
  have hV : ∀ t, (u t 0).2 0 + (u t 1).2 0 + (u t 2).2 0 = 0 := fun t => by
    rw [← hv0]
    exact is_const_of_deriv_eq_zero (fun t => (hSV t).differentiableAt) (fun t => (hSV t).deriv) t 0
  have hSX : ∀ t, HasDerivAt (fun t => (u t 0).1 0 + (u t 1).1 0 + (u t 2).1 0) 0 t := by
    intro t
    have h := (((hder 0 t).1.add (hder 1 t).1).add (hder 2 t).1)
    have e : (pairField 1 (rieszForce s) (u t) 0).1 0 + (pairField 1 (rieszForce s) (u t) 1).1 0 +
        (pairField 1 (rieszForce s) (u t) 2).1 0 = 0 := hV t
    rwa [e] at h
  intro t
  refine ⟨?_, hV t⟩
  rw [← hx0]
  exact is_const_of_deriv_eq_zero (fun t => (hSX t).differentiableAt) (fun t => (hSX t).deriv) t 0

/-- the middle acceleration is Lipschitz in the middle position (mean zero: `g₀ - g₂ = 3x₁`) -/
theorem tri_mid_acc_le {s c t : ℝ} (hs : 0 < s) (hc : 0 < c) (ht : 0 ≤ t) {Z : Config 1 3}
    (h1 : c * (1 + t) ≤ (Z 1).1 0 - (Z 0).1 0) (h2 : c * (1 + t) ≤ (Z 2).1 0 - (Z 1).1 0)
    (hm : (Z 0).1 0 + (Z 1).1 0 + (Z 2).1 0 = 0) :
    |(triAcc s Z 1) 0| ≤ 3 * (s + 1) * c ^ (-(s + 2)) * (1 + t) ^ (-(s + 2)) * |(Z 1).1 0| := by
  have hμ : 0 < c * (1 + t) := mul_pos hc (by linarith)
  obtain ⟨-, e1, -⟩ := tri_force_ordered s Z (by linarith) (by linarith)
  have h := tri_rpow_diff (p := s + 1) (by linarith) hμ h1 h2
  have hg : ((Z 1).1 0 - (Z 0).1 0) - ((Z 2).1 0 - (Z 1).1 0) = 3 * (Z 1).1 0 := by linarith
  rw [hg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
    show -(s + 1) - 1 = -(s + 2) by ring, mul_rpow_one_add hc ht] at h
  simp only [triAcc]; rw [e1]
  calc _ ≤ (s + 1) * (c ^ (-(s + 2)) * (1 + t) ^ (-(s + 2))) * (3 * |(Z 1).1 0|) := h
    _ = _ := by ring

/-- with zero middle data, the middle particle of a mean-zero orbit stays at `0` for `t ≥ 0` -/
theorem tri_mid_zero {s c : ℝ} (hs : 0 < s) (hc : 0 < c) {u : ℝ → Config 1 3}
    (hu : IsGroupOrbit s 1 u)
    (hgap : ∀ t, c * (1 + |t|) ≤ (u t 1).1 0 - (u t 0).1 0 ∧
      c * (1 + |t|) ≤ (u t 2).1 0 - (u t 1).1 0) (hmz : IsMeanZero (u 0))
    (hx : (u 0 1).1 0 = 0) (hv : (u 0 1).2 0 = 0) : ∀ t, 0 ≤ t → (u t 1).1 0 = 0 := by
  have hder := tri_deriv_comp hu.2
  have hmom := tri_momentum hc hu hgap hmz
  have hb := cmp_bound (L := 3 * (s + 1) * c ^ (-(s + 2))) (β := 0) hs (by positivity) le_rfl
    (p := fun t => (u t 1).1 0) (q := fun t => (u t 1).2 0)
    (f := fun t => (triAcc s (u t) 1) 0) (fun t => (hder 1 t).1) (fun t => (hder 1 t).2)
    (fun t ht => by
      obtain ⟨g1, g2⟩ := hgap t
      rw [abs_of_nonneg ht] at g1 g2
      simp only [Real.norm_eq_abs, zero_mul, add_zero]
      exact tri_mid_acc_le hs hc ht g1 g2 (hmom t).1)
  intro t ht
  have := (hb t ht).2
  simp only [Real.norm_eq_abs, hx, hv, abs_zero, zero_div, add_zero, zero_mul, mul_zero] at this
  exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))

/-! ### the reference orbit together with the mode equation -/

/-- the field `(Z, a, a') ↦ (pairField Z, a', -k |x₂ - x₁|^{-(s+2)} a)` -/
@[expose] def refModeField (s : ℝ) (Y : Config 1 3 × (ℝ × ℝ)) : Config 1 3 × (ℝ × ℝ) :=
  (pairField 1 (rieszForce s) Y.1,
    (Y.2.2, -(3 * (s + 1)) * ‖(Y.1 2).1 - (Y.1 1).1‖ ^ (-(s + 2)) * Y.2.1))

theorem contDiffOn_refModeField (s : ℝ) :
    ContDiffOn ℝ 1 (refModeField s) {Y : Config 1 3 × (ℝ × ℝ) | NoCollision Y.1} := by
  intro Y hY
  have hne : (Y.1 2).1 - (Y.1 1).1 ≠ 0 := sub_ne_zero.2 (hY 2 1 (by decide))
  have hlin : ContDiff ℝ 1 (fun Y : Config 1 3 × (ℝ × ℝ) => (Y.1 2).1 - (Y.1 1).1) := by
    fun_prop
  have hn : ContDiffAt ℝ 1 (fun Y : Config 1 3 × (ℝ × ℝ) => ‖(Y.1 2).1 - (Y.1 1).1‖) Y :=
    (contDiffAt_norm ℝ hne).comp Y hlin.contDiffAt
  have hp := hn.rpow_const_of_ne (p := -(s + 2)) (norm_ne_zero_iff.2 hne)
  have h1 : ContDiffWithinAt ℝ 1 (fun Y : Config 1 3 × (ℝ × ℝ) => pairField 1 (rieszForce s) Y.1)
      {Y : Config 1 3 × (ℝ × ℝ) | NoCollision Y.1} Y :=
    ((contDiffOn_pairField_riesz 1 s).comp contDiffOn_fst fun _ h => h) Y hY
  have hsnd : ContDiff ℝ 1 (fun Y : Config 1 3 × (ℝ × ℝ) => Y.2.2) := by fun_prop
  have hfst : ContDiff ℝ 1 (fun Y : Config 1 3 × (ℝ × ℝ) => Y.2.1) := by fun_prop
  have h2 : ContDiffAt ℝ 1 (fun Y : Config 1 3 × (ℝ × ℝ) =>
      (Y.2.2, -(3 * (s + 1)) * ‖(Y.1 2).1 - (Y.1 1).1‖ ^ (-(s + 2)) * Y.2.1)) Y :=
    hsnd.contDiffAt.prodMk ((contDiffAt_const.mul hp).mul hfst.contDiffAt)
  exact h1.prodMk h2.contDiffWithinAt

theorem refMode_apriori {s : ℝ} (hs : 0 < s) (T : ℝ) :
    ∃ K : Set (Config 1 3 × (ℝ × ℝ)), IsCompact K ∧ K ⊆ {Y | NoCollision Y.1} ∧
      ∀ (γ : ℝ → Config 1 3 × (ℝ × ℝ)) (a b : ℝ), -T ≤ a → a ≤ 0 → 0 ≤ b → b ≤ T →
        γ 0 = (tripleRef (0 : Fin 1), ((1 : ℝ), (0 : ℝ))) →
        KineticRiesz.ODECont.IsSolOn (refModeField s) {Y | NoCollision Y.1} γ a b →
        ∀ t ∈ Icc a b, γ t ∈ K := by
  obtain ⟨K₁, hK₁, hK₁U, hb1⟩ := apriori_group (d := 1) (m := 3) hs one_pos (tripleRef (0 : Fin 1)) T
  have hψc : ContinuousOn (fun Z : Config 1 3 => ‖(Z 2).1 - (Z 1).1‖ ^ (-(s + 2))) K₁ := by
    intro Z hZ
    have hne : (Z 2).1 - (Z 1).1 ≠ 0 := sub_ne_zero.2 (hK₁U hZ 2 1 (by decide))
    exact (((continuous_apply 2).fst.sub (continuous_apply 1).fst).norm.continuousAt.rpow_const
      (Or.inl (norm_ne_zero_iff.2 hne))).continuousWithinAt
  obtain ⟨B, hB⟩ := hK₁.exists_bound_of_continuousOn hψc
  set β := 1 + 3 * (s + 1) * |B| with hβ
  have hk : 0 ≤ 3 * (s + 1) * |B| := by positivity
  have hβ0 : 0 < β := by linarith
  refine ⟨K₁ ×ˢ closedBall 0 ((‖((1 : ℝ), (0 : ℝ))‖ + 0 / β) * Real.exp (β * T)),
    hK₁.prod (isCompact_closedBall _ _), fun Y hY => hK₁U hY.1, ?_⟩
  intro γ a b hTa ha hb hbT hγ0 hsol t ht
  have hZsol : ∀ t ∈ Icc a b, NoCollision (γ t).1 ∧
      HasDerivWithinAt (fun t => (γ t).1) (pairField 1 (rieszForce s) (γ t).1) (Icc a b) t :=
    fun t ht => ⟨(hsol t ht).1, (ContinuousLinearMap.fst ℝ (Config 1 3) (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t (hsol t ht).2⟩
  have hZK : ∀ t ∈ Icc a b, (γ t).1 ∈ K₁ :=
    hb1 (fun t => (γ t).1) a b hTa ha hb hbT (by rw [hγ0]) hZsol
  have hu := norm_le_of_linear_growth (u := fun t => (γ t).2)
    (u' := fun t => (refModeField s (γ t)).2) (T := T) (α := 0) (β := β) ha hb hTa hbT le_rfl hβ0
    (fun t ht => (ContinuousLinearMap.snd ℝ (Config 1 3) (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t (hsol t ht).2)
    (fun t ht => by
      have hψ := hB _ (hZK t ht)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at hψ
      have hψ' : ‖((γ t).1 2).1 - ((γ t).1 1).1‖ ^ (-(s + 2)) ≤ |B| := hψ.trans (le_abs_self B)
      have hψ0 : 0 ≤ ‖((γ t).1 2).1 - ((γ t).1 1).1‖ ^ (-(s + 2)) :=
        Real.rpow_nonneg (norm_nonneg _) _
      have n1 := norm_fst_le (γ t).2
      have n2 := norm_snd_le (γ t).2
      simp only [refModeField, zero_add]
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · nlinarith [norm_nonneg (γ t).2]
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 3 * (s + 1)),
          abs_of_nonneg hψ0]
        rw [Real.norm_eq_abs] at n1
        have h3 : 0 ≤ 3 * (s + 1) := by positivity
        have := mul_le_mul hψ' n1 (abs_nonneg _) (abs_nonneg _)
        nlinarith [norm_nonneg (γ t).2])
    t ht
  refine ⟨hZK t ht, ?_⟩
  rw [mem_closedBall_zero_iff]
  simpa [hγ0] using hu

theorem exists_refMode {s r c : ℝ} (hs : 0 < s) (H : TriSetup s r c) :
    ∃ γ : ℝ → Config 1 3 × (ℝ × ℝ), γ 0 = (tripleRef (0 : Fin 1), ((1 : ℝ), (0 : ℝ))) ∧
      ∀ t, γ t ∈ {Y : Config 1 3 × (ℝ × ℝ) | NoCollision Y.1} ∧
        HasDerivAt γ (refModeField s (γ t)) t := by
  have hU : IsOpen {Y : Config 1 3 × (ℝ × ℝ) | NoCollision Y.1} :=
    (isOpen_noCollision 1 3).preimage continuous_fst
  have h0 : NoCollision (tripleRef (0 : Fin 1)) := H.2.2.2.1 (mem_ball_self H.1)
  exact KineticRiesz.ODECont.exists_global_of_apriori hU (contDiffOn_refModeField s)
    (x₀ := (tripleRef (0 : Fin 1), ((1 : ℝ), (0 : ℝ)))) h0
    (fun T _ => refMode_apriori hs T)

theorem tripleRef_coords :
    (tripleRef (0 : Fin 1) 0).1 0 = -1 ∧ (tripleRef (0 : Fin 1) 1).1 0 = 0 ∧
      (tripleRef (0 : Fin 1) 2).1 0 = 1 ∧ ∀ a, (tripleRef (0 : Fin 1) a).2 = 0 := by
  refine ⟨by simp [tripleRef], by simp [tripleRef], by simp [tripleRef], fun a => ?_⟩
  fin_cases a <;> simp [tripleRef]

/-- the reference orbit `Z` through `tripleRef` and the mode solution `a` along it -/
theorem tri_ref_package {s r c : ℝ} (hs : 0 < s) (H : TriSetup s r c) :
    ∃ Z : ℝ → Config 1 3, ∃ a w : ℝ → ℝ, IsGroupOrbit s 1 Z ∧ Z 0 = tripleRef (0 : Fin 1) ∧
      a 0 = 1 ∧ w 0 = 0 ∧ (∀ t, HasDerivAt a (w t) t) ∧
      (∀ t, HasDerivAt w (-(3 * (s + 1)) * ‖(Z t 2).1 - (Z t 1).1‖ ^ (-(s + 2)) * a t) t) ∧
      (∀ t, 0 ≤ t → (Z t 1).1 0 = 0 ∧ (Z t 0).1 0 = -(Z t 2).1 0) := by
  obtain ⟨γ, hγ0, hγ⟩ := exists_refMode hs H
  have hZ : IsGroupOrbit s 1 (fun t => (γ t).1) :=
    ⟨fun t => (hγ t).1, fun t => (ContinuousLinearMap.fst ℝ (Config 1 3) (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (hγ t).2⟩
  have hZ0 : (fun t => (γ t).1) 0 = tripleRef (0 : Fin 1) := by simp [hγ0]
  have h2 : ∀ t, HasDerivAt (fun t => (γ t).2) ((refModeField s (γ t)).2) t := fun t =>
    (ContinuousLinearMap.snd ℝ (Config 1 3) (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (hγ t).2
  obtain ⟨hr, -, hc, hnc, hgap⟩ := H
  have hrefb : tripleRef (0 : Fin 1) ∈ ball (tripleRef (0 : Fin 1)) r := mem_ball_self hr
  have hg := hgap _ hrefb isMeanZero_tripleRef _ hZ hZ0
  have hmz0 : IsMeanZero ((fun t => (γ t).1) 0) := by rw [hZ0]; exact isMeanZero_tripleRef
  obtain ⟨c0, c1, -, cv⟩ := tripleRef_coords
  have hmid := tri_mid_zero hs hc hZ hg hmz0 (by rw [hγ0]; simp [tripleRef])
    (by rw [hγ0]; simp [tripleRef])
  have hmom := tri_momentum hc hZ hg hmz0
  refine ⟨fun t => (γ t).1, fun t => (γ t).2.1, fun t => (γ t).2.2, hZ, hZ0, by simp [hγ0],
    by simp [hγ0], fun t => (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (h2 t),
    fun t => (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (h2 t), fun t ht => ⟨hmid t ht, ?_⟩⟩
  have := (hmom t).1
  have h1 := hmid t ht
  simp only at this h1 ⊢
  linarith

end KineticRiesz.Impl.LaneD.FailTriple
