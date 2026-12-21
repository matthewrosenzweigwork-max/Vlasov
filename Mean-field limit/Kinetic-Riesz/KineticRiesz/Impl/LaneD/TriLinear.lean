module

public import KineticRiesz.Impl.LaneD.TriRef
public import KineticRiesz.Impl.LaneD.TriMode

/-!
# th:failure (i), node Fi7 part c: a nondegenerate mean-zero datum near `tripleRef`

Author: worker-D. Reviewer: worker-B. Route PRD-49 (accepted), item 3, with N4/N5.

Source: claim l.6074-6080 (`x₁ ≈ -2ε a`, `U₁ ≈ -2ε α`), l.6128-6140 (choice of `ε`).

* `rpow_taylor`, `mid_force_bound`, `e_force_le`: the linearization of the middle force with a Taylor
  remainder (mean value theorem + `tri_rpow_diff`), so nothing is divided by `x₁` (N4);
* `ref_alpha`: the reference orbit, its mode `a`, and `α = lim a' ≠ 0` (`mode_alpha`);
* `e_limit`: for `X_ε = epsData ε`, `e = x₁ + 2ε a` has `e(0) = e'(0) = 0` and
  `|e''+ k ρ e| ≤ C ε² (1+t)^{-(s+1)}`, so `x₁' + 2ε a' → qi` with `|qi| ≤ M ε²` (`cmp_tendsto`, N1);
* `fi7_nondeg`: every neighbourhood of `tripleRef` contains a mean-zero, zero-velocity datum whose
  outgoing velocities satisfy `U_a ≠ -U_b` for all `a, b` (outer signs, `U₁ ≠ 0`, momentum).

Implementation variant of PRD-49 item 3 (recorded): a Taylor remainder replaces the integral mean `M`;
same estimate, same conclusion.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.FailTriple

open Set Filter Topology Metric KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Perturb

/-! ### scalar linearization -/

theorem rpow_taylor {s μ x y z : ℝ} (hs : 0 < s) (hμ : 0 < μ) (hx : μ ≤ x) (hy : μ ≤ y)
    (hz : μ ≤ z) :
    |x ^ (-(s + 1)) - y ^ (-(s + 1)) + (s + 1) * z ^ (-(s + 2)) * (x - y)| ≤
      (s + 1) * ((s + 2) * μ ^ (-(s + 2) - 1) * (|x - z| + |y - z|)) * |x - y| := by
  set h : ℝ → ℝ := fun τ => τ ^ (-(s + 1)) + (s + 1) * z ^ (-(s + 2)) * τ with hh
  have hmem : ∀ τ ∈ uIcc y x, μ ≤ τ := fun τ hτ => by
    rcases mem_uIcc.1 hτ with h | h <;> linarith [h.1]
  have hd : ∀ τ ∈ uIcc y x, HasDerivWithinAt h ((s + 1) * (z ^ (-(s + 2)) - τ ^ (-(s + 2))))
      (uIcc y x) τ := by
    intro τ hτ
    have hτ0 : τ ≠ 0 := ne_of_gt (hμ.trans_le (hmem τ hτ))
    have h1 := Real.hasDerivAt_rpow_const (p := -(s + 1)) (Or.inl hτ0)
    have h2 := (hasDerivAt_id τ).const_mul ((s + 1) * z ^ (-(s + 2)))
    refine (h1.add h2).hasDerivWithinAt.congr_deriv ?_
    rw [show -(s + 1) - 1 = -(s + 2) by ring]; ring
  have hb : ∀ τ ∈ uIcc y x, ‖(s + 1) * (z ^ (-(s + 2)) - τ ^ (-(s + 2)))‖ ≤
      (s + 1) * ((s + 2) * μ ^ (-(s + 2) - 1) * (|x - z| + |y - z|)) := by
    intro τ hτ
    have hτμ := hmem τ hτ
    have hdf := tri_rpow_diff (p := s + 2) (by linarith) hμ hz hτμ
    have hτz : |z - τ| ≤ |x - z| + |y - z| := by
      have a1 := le_abs_self (x - z); have a2 := neg_abs_le (x - z)
      have b1 := le_abs_self (y - z); have b2 := neg_abs_le (y - z)
      rw [abs_le]
      rcases mem_uIcc.1 hτ with h | h <;> constructor <;> linarith [h.1, h.2]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < s + 1)]
    refine mul_le_mul_of_nonneg_left (hdf.trans ?_) (by linarith)
    exact mul_le_mul_of_nonneg_left hτz
      (mul_nonneg (by linarith) (Real.rpow_nonneg hμ.le _))
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_uIcc y x) left_mem_uIcc
    right_mem_uIcc
  simp only [hh, Real.norm_eq_abs] at this
  convert this using 2; ring

theorem mid_force_bound {s μ P R y0 y1 y2 : ℝ} (hs : 0 < s) (hμ : 0 < μ) (h1 : μ ≤ y1 - y0)
    (h2 : μ ≤ y2 - y1) (hR : μ ≤ R) (hm : y0 + y1 + y2 = 0) (p0 : |y0 + R| ≤ P) (p1 : |y1| ≤ P)
    (p2 : |y2 - R| ≤ P) :
    |((y1 - y0) ^ (-(s + 1)) - (y2 - y1) ^ (-(s + 1))) + 3 * (s + 1) * R ^ (-(s + 2)) * y1| ≤
      12 * (s + 1) * (s + 2) * μ ^ (-(s + 2) - 1) * P ^ 2 := by
  have hT := rpow_taylor hs hμ h1 h2 hR
  have hd : (y1 - y0) - (y2 - y1) = 3 * y1 := by linarith
  have e : ((y1 - y0) ^ (-(s + 1)) - (y2 - y1) ^ (-(s + 1))) + 3 * (s + 1) * R ^ (-(s + 2)) * y1 =
      (y1 - y0) ^ (-(s + 1)) - (y2 - y1) ^ (-(s + 1)) +
        (s + 1) * R ^ (-(s + 2)) * ((y1 - y0) - (y2 - y1)) := by rw [hd]; ring
  rw [e]
  refine hT.trans ?_
  rw [hd]
  rw [abs_le] at p0 p1 p2
  have q1 : |y1 - y0 - R| ≤ 2 * P := abs_le.2 ⟨by linarith, by linarith⟩
  have q2 : |y2 - y1 - R| ≤ 2 * P := abs_le.2 ⟨by linarith, by linarith⟩
  have q3 : |3 * y1| ≤ 3 * P := abs_le.2 ⟨by linarith, by linarith⟩
  have hK : 0 ≤ (s + 1) * (s + 2) * μ ^ (-(s + 2) - 1) :=
    mul_nonneg (by nlinarith) (Real.rpow_nonneg hμ.le _)
  have hP : 0 ≤ P := by linarith
  calc (s + 1) * ((s + 2) * μ ^ (-(s + 2) - 1) * (|y1 - y0 - R| + |y2 - y1 - R|)) * |3 * y1|
      = (s + 1) * (s + 2) * μ ^ (-(s + 2) - 1) * ((|y1 - y0 - R| + |y2 - y1 - R|) * |3 * y1|) := by
        ring
    _ ≤ (s + 1) * (s + 2) * μ ^ (-(s + 2) - 1) * ((2 * P + 2 * P) * (3 * P)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) q3 (abs_nonneg _) (by linarith)) hK
    _ = _ := by ring

theorem e_force_le {s c t Λ R y0 y1 y2 ε a : ℝ} (hs : 0 < s) (hc : 0 < c) (ht : 0 ≤ t)
    (g1 : c * (1 + t) ≤ y1 - y0) (g2 : c * (1 + t) ≤ y2 - y1) (gR : c * (1 + t) ≤ R)
    (hm : y0 + y1 + y2 = 0) (p0 : |y0 + R| ≤ (1 + t) * Λ) (p1 : |y1| ≤ (1 + t) * Λ)
    (p2 : |y2 - R| ≤ (1 + t) * Λ) :
    |((y1 - y0) ^ (-(s + 1)) - (y2 - y1) ^ (-(s + 1))) +
        2 * ε * (-(3 * (s + 1)) * R ^ (-(s + 2)) * a)| ≤
      3 * (s + 1) * c ^ (-(s + 2)) * (1 + t) ^ (-(s + 2)) * |y1 + 2 * ε * a| +
        12 * (s + 1) * (s + 2) * c ^ (-(s + 2) - 1) * Λ ^ 2 * (1 + t) ^ (-(s + 1)) := by
  have hμ : 0 < c * (1 + t) := mul_pos hc (by linarith)
  have hT := mid_force_bound hs hμ g1 g2 gR hm p0 p1 p2
  have hpow : (c * (1 + t)) ^ (-(s + 2) - 1) * ((1 + t) * Λ) ^ 2 =
      c ^ (-(s + 2) - 1) * Λ ^ 2 * (1 + t) ^ (-(s + 1)) := by
    rw [mul_rpow_one_add hc ht, mul_pow]
    have h1 : (1 + t) ^ (-(s + 2) - 1) * (1 + t) ^ 2 = (1 + t) ^ (-(s + 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith)]; congr 1; push_cast; ring
    rw [← h1]; ring
  have hR : R ^ (-(s + 2)) ≤ c ^ (-(s + 2)) * (1 + t) ^ (-(s + 2)) := by
    rw [← mul_rpow_one_add hc ht]
    exact Real.rpow_le_rpow_of_nonpos hμ gR (by linarith)
  have hR0 : 0 ≤ R ^ (-(s + 2)) := Real.rpow_nonneg (hμ.le.trans gR) _
  set T := ((y1 - y0) ^ (-(s + 1)) - (y2 - y1) ^ (-(s + 1))) +
    3 * (s + 1) * R ^ (-(s + 2)) * y1 with hTdef
  have e : ((y1 - y0) ^ (-(s + 1)) - (y2 - y1) ^ (-(s + 1))) +
      2 * ε * (-(3 * (s + 1)) * R ^ (-(s + 2)) * a) =
      T - 3 * (s + 1) * R ^ (-(s + 2)) * (y1 + 2 * ε * a) := by rw [hTdef]; ring
  rw [e]
  have hk : 0 ≤ 3 * (s + 1) := by linarith
  have h2 : |3 * (s + 1) * R ^ (-(s + 2)) * (y1 + 2 * ε * a)| ≤
      3 * (s + 1) * c ^ (-(s + 2)) * (1 + t) ^ (-(s + 2)) * |y1 + 2 * ε * a| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hk, abs_of_nonneg hR0]
    calc 3 * (s + 1) * R ^ (-(s + 2)) * |y1 + 2 * ε * a|
        ≤ 3 * (s + 1) * (c ^ (-(s + 2)) * (1 + t) ^ (-(s + 2))) * |y1 + 2 * ε * a| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR hk) (abs_nonneg _)
      _ = _ := by ring
  have h1 : |T| ≤ 12 * (s + 1) * (s + 2) * c ^ (-(s + 2) - 1) * Λ ^ 2 * (1 + t) ^ (-(s + 1)) := by
    refine hT.trans (le_of_eq ?_)
    calc 12 * (s + 1) * (s + 2) * (c * (1 + t)) ^ (-(s + 2) - 1) * ((1 + t) * Λ) ^ 2
        = 12 * (s + 1) * (s + 2) * ((c * (1 + t)) ^ (-(s + 2) - 1) * ((1 + t) * Λ) ^ 2) := by ring
      _ = _ := by rw [hpow]; ring
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- a limit of a function starting at `0` with negative derivative on `t > 0` is negative -/
theorem lim_neg_of_deriv_neg {v A : ℝ → ℝ} {ℓ : ℝ} (hv : ∀ t, HasDerivAt v (A t) t)
    (hA : ∀ t, 0 < t → A t < 0) (hv0 : v 0 = 0) (hl : Tendsto v atTop (𝓝 ℓ)) : ℓ < 0 := by
  have hanti : StrictAntiOn v (Ici 0) :=
    strictAntiOn_of_hasDerivWithinAt_neg (f' := A) (convex_Ici 0)
      (fun x _ => (hv x).continuousAt.continuousWithinAt) (fun x _ => (hv x).hasDerivWithinAt)
      (fun x hx => by rw [interior_Ici] at hx; exact hA x hx)
  have h1 : v 1 < 0 := by
    rw [← hv0]; exact hanti (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) zero_lt_one
  have h2 : ℓ ≤ v 1 := le_of_tendsto hl (eventually_atTop.2 ⟨1, fun t ht =>
    hanti.antitoneOn (mem_Ici.2 zero_le_one) (mem_Ici.2 (zero_le_one.trans ht)) ht⟩)
  linarith

/-! ### the perturbed datum -/

/-- `X_ε`: positions `(-1+ε, -2ε, 1+ε)`, zero velocities -/
@[expose] def epsData (ε : ℝ) : Config 1 3 :=
  ![(EuclideanSpace.single 0 (-1 + ε), 0), (EuclideanSpace.single 0 (-2 * ε), 0),
    (EuclideanSpace.single 0 (1 + ε), 0)]

theorem epsData_vel (ε : ℝ) (i : Fin 3) : (epsData ε i).2 = 0 := by
  fin_cases i <;> simp [epsData]

theorem epsData_mid (ε : ℝ) : (epsData ε 1).1 0 = -2 * ε := by simp [epsData]

theorem isMeanZero_epsData (ε : ℝ) : IsMeanZero (epsData ε) := by
  refine ⟨?_, ?_⟩
  · rw [Fin.sum_univ_three]
    ext i
    fin_cases i
    simp [epsData]
    ring
  · rw [Fin.sum_univ_three]; simp [epsData]

theorem dist_epsData (ε : ℝ) : dist (epsData ε) (tripleRef (0 : Fin 1)) ≤ 2 * |ε| := by
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · rw [dist_eq_norm, tri_pos1_norm]
    have h := abs_nonneg ε
    fin_cases i <;> simp [epsData, tripleRef] <;> linarith
  · fin_cases i <;> simp [epsData, tripleRef]

theorem triUp_of_isMeanZero {s : ℝ} {X : Config 1 3} (hmz : IsMeanZero X) :
    triUp s X = triLp s X := by
  funext a
  simp [triUp, triProj_of_isMeanZero hmz, meanVel_eq_zero hmz]

theorem tri_vel_coord {u : ℝ → Config 1 3} {ℓ : Fin 3 → Pos 1}
    (h : Tendsto (fun t => triVel (u t)) atTop (𝓝 ℓ)) (i : Fin 3) :
    Tendsto (fun t => (u t i).2 0) atTop (𝓝 (ℓ i 0)) := by
  have h1 := tendsto_pi_nhds.1 h i
  have h2 := ((EuclideanSpace.proj (0 : Fin 1) : Pos 1 →L[ℝ] ℝ).continuous.tendsto _).comp h1
  simpa [triVel, Function.comp_def] using h2

/-! ### the reference mode and its limit -/

theorem ref_alpha {s r c : ℝ} (hs : 0 < s) (hs1 : s < 1) (H : TriSetup s r c) :
    ∃ Z : ℝ → Config 1 3, ∃ a w : ℝ → ℝ, ∃ α : ℝ, IsGroupOrbit s 1 Z ∧
      Z 0 = tripleRef (0 : Fin 1) ∧ a 0 = 1 ∧ w 0 = 0 ∧ (∀ t, HasDerivAt a (w t) t) ∧
      (∀ t, HasDerivAt w (-(3 * (s + 1)) * ‖(Z t 2).1 - (Z t 1).1‖ ^ (-(s + 2)) * a t) t) ∧
      (∀ t, 0 ≤ t → (Z t 1).1 0 = 0 ∧ (Z t 0).1 0 = -(Z t 2).1 0) ∧
      α ≠ 0 ∧ Tendsto w atTop (𝓝 α) := by
  obtain ⟨Z, a, w, hZ, hZ0, ha0, hw0, ha, hw, hZx⟩ := tri_ref_package hs H
  obtain ⟨hr, -, hc, -, hgap⟩ := H
  have gZ := hgap _ (mem_ball_self hr) isMeanZero_tripleRef Z hZ hZ0
  have hder := tri_deriv_comp hZ.2
  have hgt : ∀ t, 0 ≤ t → c * (1 + t) ≤ (Z t 2).1 0 := fun t ht => by
    obtain ⟨-, g2⟩ := gZ t
    rw [abs_of_nonneg ht, (hZx t ht).1, sub_zero] at g2
    exact g2
  have hV : ∀ t, 0 ≤ t → (pairField 1 (rieszForce s) (Z t) 2).2 0 =
      refC s * (Z t 2).1 0 ^ (-(s + 1)) := by
    intro t ht
    obtain ⟨h1, h0⟩ := hZx t ht
    have hR := hgt t ht
    have hμ : 0 < c * (1 + t) := mul_pos hc (by linarith)
    obtain ⟨-, -, e2⟩ := tri_force_ordered s (Z t) (by rw [h1, h0]; linarith)
      (by rw [h1]; linarith)
    rw [e2, h1, h0, sub_zero, show (Z t 2).1 0 - -(Z t 2).1 0 = 2 * (Z t 2).1 0 by ring,
      Real.mul_rpow (by norm_num) (by linarith)]
    simp only [refC]; ring
  have hr0 : (Z 0 2).1 0 = 1 := by rw [hZ0]; simp [tripleRef]
  have hv0 : (Z 0 2).2 0 = 0 := by rw [hZ0]; simp [tripleRef]
  have hA : ∀ t, 0 ≤ t → -(3 * (s + 1)) * ‖(Z t 2).1 - (Z t 1).1‖ ^ (-(s + 2)) * a t =
      -(3 * (s + 1)) * (Z t 2).1 0 ^ (-(s + 2)) * a t := by
    intro t ht
    have hμ : 0 < c * (1 + t) := mul_pos hc (by linarith)
    rw [tri_pos1_norm, PiLp.sub_apply, (hZx t ht).1, sub_zero,
      abs_of_pos (by linarith [hgt t ht])]
  obtain ⟨α, hα, hlim⟩ := mode_alpha (c₀ := c) (r := fun t => (Z t 2).1 0)
    (v := fun t => (Z t 2).2 0) (V := fun t => (pairField 1 (rieszForce s) (Z t) 2).2 0)
    (A := fun t => -(3 * (s + 1)) * ‖(Z t 2).1 - (Z t 1).1‖ ^ (-(s + 2)) * a t)
    hs hs1 hc (fun t => (hder 2 t).1) (fun t => (hder 2 t).2) hV hr0 hv0 hgt ha hw hA ha0 hw0
  exact ⟨Z, a, w, α, hZ, hZ0, ha0, hw0, ha, hw, hZx, hα, hlim⟩

/-! ### the middle particle of `X_ε` -/

theorem e_limit {s r c ε : ℝ} (hs : 0 < s) (H : TriSetup s r c) {Z : ℝ → Config 1 3}
    {a w : ℝ → ℝ} (hZ : IsGroupOrbit s 1 Z) (hZ0 : Z 0 = tripleRef (0 : Fin 1))
    (ha : ∀ t, HasDerivAt a (w t) t)
    (hw : ∀ t, HasDerivAt w (-(3 * (s + 1)) * ‖(Z t 2).1 - (Z t 1).1‖ ^ (-(s + 2)) * a t) t)
    (ha0 : a 0 = 1) (hw0 : w 0 = 0)
    (hZx : ∀ t, 0 ≤ t → (Z t 1).1 0 = 0 ∧ (Z t 0).1 0 = -(Z t 2).1 0)
    (hX : epsData ε ∈ ball (tripleRef (0 : Fin 1)) r) {u : ℝ → Config 1 3}
    (hu : IsGroupOrbit s 1 u) (hu0 : u 0 = epsData ε) :
    ∃ qi : ℝ, |qi| ≤ 12 * (s + 1) * (s + 2) * c ^ (-(s + 2) - 1) *
        (2 * dist (epsData ε) (tripleRef (0 : Fin 1)) *
          Real.exp (4 * (s + 1) * c ^ (-(s + 2)) / s)) ^ 2 / s *
        Real.exp (3 * (s + 1) * c ^ (-(s + 2)) / s) ∧
      Tendsto (fun t => (u t 1).2 0 + 2 * ε * w t) atTop (𝓝 qi) := by
  obtain ⟨hr, -, hc, -, hgap⟩ := H
  have hmzX := isMeanZero_epsData ε
  have gu := hgap _ hX hmzX u hu hu0
  have gZ := hgap _ (mem_ball_self hr) isMeanZero_tripleRef Z hZ hZ0
  obtain ⟨hcmp, -⟩ := tri_cmp hs hc hu hZ gu gZ
  rw [hu0, hZ0] at hcmp
  set Λ := 2 * dist (epsData ε) (tripleRef (0 : Fin 1)) *
    Real.exp (4 * (s + 1) * c ^ (-(s + 2)) / s) with hΛ
  have hmu := tri_momentum hc hu gu (by rw [hu0]; exact hmzX)
  have hder := tri_deriv_comp hu.2
  have hP : ∀ t, 0 ≤ t → ∀ i, |(u t i).1 0 - (Z t i).1 0| ≤ (1 + t) * Λ := by
    intro t ht i
    have h1 := norm_le_pi_norm (triPos (u t) - triPos (Z t)) i
    rw [Pi.sub_apply, tri_pos1_norm, PiLp.sub_apply] at h1
    exact h1.trans (hcmp t ht).2
  have hL : 0 ≤ 3 * (s + 1) * c ^ (-(s + 2)) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hc.le _)
  have hβ : 0 ≤ 12 * (s + 1) * (s + 2) * c ^ (-(s + 2) - 1) * Λ ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg hc.le _))
      (sq_nonneg _)
  obtain ⟨qi, hqi, hqb, -⟩ := cmp_tendsto (E := ℝ) (L := 3 * (s + 1) * c ^ (-(s + 2)))
    (β := 12 * (s + 1) * (s + 2) * c ^ (-(s + 2) - 1) * Λ ^ 2) hs hL hβ
    (p := fun t => (u t 1).1 0 + 2 * ε * a t) (q := fun t => (u t 1).2 0 + 2 * ε * w t)
    (f := fun t => (pairField 1 (rieszForce s) (u t) 1).2 0 +
      2 * ε * (-(3 * (s + 1)) * ‖(Z t 2).1 - (Z t 1).1‖ ^ (-(s + 2)) * a t))
    (fun t => (hder 1 t).1.add ((ha t).const_mul (2 * ε)))
    (fun t => (hder 1 t).2.add ((hw t).const_mul (2 * ε)))
    (fun t ht => by
      obtain ⟨g1, g2⟩ := gu t
      obtain ⟨z1, z2⟩ := gZ t
      rw [abs_of_nonneg ht] at g1 g2 z1 z2
      obtain ⟨hx1, hx0⟩ := hZx t ht
      have hμ : 0 < c * (1 + t) := mul_pos hc (by linarith)
      obtain ⟨-, e1, -⟩ := tri_force_ordered s (u t) (by linarith) (by linarith)
      have hn : ‖(Z t 2).1 - (Z t 1).1‖ = (Z t 2).1 0 := by
        rw [tri_pos1_norm, PiLp.sub_apply, hx1, sub_zero, abs_of_pos (by linarith)]
      simp only [Real.norm_eq_abs]
      rw [e1, hn]
      have p0 := hP t ht 0
      have p1 := hP t ht 1
      have p2 := hP t ht 2
      rw [hx0, sub_neg_eq_add] at p0
      rw [hx1, sub_zero] at p1
      rw [hx1, sub_zero] at z2
      exact e_force_le hs hc ht g1 g2 z2 (hmu t).1 p0 p1 p2)
  refine ⟨qi, ?_, hqi⟩
  have hp0 : (u 0 1).1 0 + 2 * ε * a 0 = 0 := by rw [hu0, ha0, epsData_mid]; ring
  have hq0 : (u 0 1).2 0 + 2 * ε * w 0 = 0 := by rw [hu0, hw0, epsData_vel]; simp
  simp only [hp0, hq0, norm_zero, zero_add, Real.norm_eq_abs] at hqb
  exact hqb.trans (le_of_eq (by ring))

/-! ### the Fi7 export -/

/-- Fi7 (PRD-49): every neighbourhood of `tripleRef` contains a mean-zero datum with zero
velocities whose outgoing velocities are pairwise non-opposite (conjunct 5 of I1-tri v2). -/
theorem fi7_nondeg {s r c : ℝ} (hs : 0 < s) (hs1 : s < 1) (H : TriSetup s r c) :
    ∀ W ∈ 𝓝 (tripleRef (⟨0, Nat.one_pos⟩ : Fin 1)), ∃ X₀ ∈ W, IsMeanZero X₀ ∧
      (∀ a, (X₀ a).2 = 0) ∧ ∀ a b, triUp s X₀ a ≠ -triUp s X₀ b := by
  intro W hW
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hW
  obtain ⟨Z, a, w, α, hZ, hZ0, ha0, hw0, ha, hw, hZx, hα, hlim⟩ := ref_alpha hs hs1 H
  have hr : 0 < r := H.1
  have hc : 0 < c := H.2.2.1
  have hnc := H.2.2.2.1
  have hgap := H.2.2.2.2
  set E := Real.exp (4 * (s + 1) * c ^ (-(s + 2)) / s) with hE
  set M := 12 * (s + 1) * (s + 2) * c ^ (-(s + 2) - 1) * (4 * E) ^ 2 / s *
    Real.exp (3 * (s + 1) * c ^ (-(s + 2)) / s) with hM
  have hM0 : 0 ≤ M := by
    have h1 : 0 ≤ 12 * (s + 1) * (s + 2) * c ^ (-(s + 2) - 1) * (4 * E) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
        (Real.rpow_nonneg hc.le _)) (sq_nonneg _)
    exact mul_nonneg (div_nonneg h1 hs.le) (Real.exp_pos _).le
  have hα' : 0 < |α| := abs_pos.2 hα
  set ε := min (min (ρ / 4) (r / 4)) (|α| / (M + 1)) with hε
  have hε0 : 0 < ε := lt_min (lt_min (by linarith) (by linarith)) (div_pos hα' (by linarith))
  have hε1 : ε ≤ ρ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ r / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ |α| / (M + 1) := min_le_right _ _
  have hdist : dist (epsData ε) (tripleRef (0 : Fin 1)) ≤ 2 * ε := by
    have := dist_epsData ε; rwa [abs_of_pos hε0] at this
  have hXr : epsData ε ∈ ball (tripleRef (0 : Fin 1)) r := mem_ball.2 (by linarith)
  have hXW : epsData ε ∈ W := hball (show epsData ε ∈ ball (tripleRef (0 : Fin 1)) ρ from
    mem_ball.2 (by linarith))
  set X := epsData ε with hXdef
  have hmzX : IsMeanZero X := isMeanZero_epsData ε
  obtain ⟨hu, hu0⟩ := triOrbit_spec hs (hnc hXr)
  set u := triOrbit s X with hudef
  obtain ⟨qi, hqb, hq⟩ := e_limit hs H hZ hZ0 ha hw ha0 hw0 hZx hXr hu hu0
  have hco := tri_vel_coord (triLp_spec hs H hXr hmzX hu hu0)
  -- the middle limit
  have h1lim : Tendsto (fun t => (u t 1).2 0) atTop (𝓝 (qi - 2 * ε * α)) := by
    have h := hq.sub (hlim.const_mul (2 * ε))
    refine h.congr fun t => ?_
    ring
  have hl1 : triLp s X 1 0 = qi - 2 * ε * α := tendsto_nhds_unique (hco 1) h1lim
  have hqsmall : |qi| < 2 * ε * |α| := by
    have hd0 : 0 ≤ dist (epsData ε) (tripleRef (0 : Fin 1)) := dist_nonneg
    have hΛ : (2 * dist (epsData ε) (tripleRef (0 : Fin 1)) * E) ^ 2 ≤ (4 * E) ^ 2 * ε ^ 2 := by
      have hE0 : 0 < E := Real.exp_pos _
      have h1 : 2 * dist (epsData ε) (tripleRef (0 : Fin 1)) * E ≤ 4 * E * ε := by nlinarith
      have h2 : 0 ≤ 2 * dist (epsData ε) (tripleRef (0 : Fin 1)) * E := by positivity
      calc (2 * dist (epsData ε) (tripleRef (0 : Fin 1)) * E) ^ 2 ≤ (4 * E * ε) ^ 2 :=
            pow_le_pow_left₀ h2 h1 2
        _ = (4 * E) ^ 2 * ε ^ 2 := by ring
    have hK0 : 0 ≤ 12 * (s + 1) * (s + 2) * c ^ (-(s + 2) - 1) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg hc.le _)
    have hqM : |qi| ≤ M * ε ^ 2 := by
      refine hqb.trans ?_
      have hx : 0 ≤ Real.exp (3 * (s + 1) * c ^ (-(s + 2)) / s) / s :=
        div_nonneg (Real.exp_pos _).le hs.le
      calc 12 * (s + 1) * (s + 2) * c ^ (-(s + 2) - 1) *
            (2 * dist (epsData ε) (tripleRef (0 : Fin 1)) * E) ^ 2 / s *
            Real.exp (3 * (s + 1) * c ^ (-(s + 2)) / s)
          = 12 * (s + 1) * (s + 2) * c ^ (-(s + 2) - 1) *
            (2 * dist (epsData ε) (tripleRef (0 : Fin 1)) * E) ^ 2 *
            (Real.exp (3 * (s + 1) * c ^ (-(s + 2)) / s) / s) := by ring
        _ ≤ 12 * (s + 1) * (s + 2) * c ^ (-(s + 2) - 1) * ((4 * E) ^ 2 * ε ^ 2) *
            (Real.exp (3 * (s + 1) * c ^ (-(s + 2)) / s) / s) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ hK0) hx
        _ = M * ε ^ 2 := by rw [hM]; ring
    have hMε : M * ε < 2 * |α| := by
      have h := (le_div_iff₀ (by linarith : (0 : ℝ) < M + 1)).1 hε3
      nlinarith
    calc |qi| ≤ M * ε ^ 2 := hqM
      _ = (M * ε) * ε := by ring
      _ < (2 * |α|) * ε := mul_lt_mul_of_pos_right hMε hε0
      _ = 2 * ε * |α| := by ring
  have hl1ne : triLp s X 1 0 ≠ 0 := by
    rw [hl1]
    intro h
    have e : qi = 2 * ε * α := by linarith
    rw [e, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * ε)] at hqsmall
    linarith
  -- the outer limits
  have gu := hgap X hXr hmzX u hu hu0
  have hder := tri_deriv_comp hu.2
  have hacc : ∀ t, (pairField 1 (rieszForce s) (u t) 0).2 0 < 0 ∧
      0 < (pairField 1 (rieszForce s) (u t) 2).2 0 := by
    intro t
    obtain ⟨g1, g2⟩ := gu t
    have hμ : 0 < c * (1 + |t|) := mul_pos hc (by positivity)
    obtain ⟨e0, -, e2⟩ := tri_force_ordered s (u t) (by linarith) (by linarith)
    have q1 := Real.rpow_pos_of_pos (by linarith : 0 < (u t 1).1 0 - (u t 0).1 0) (-(s + 1))
    have q2 := Real.rpow_pos_of_pos (by linarith : 0 < (u t 2).1 0 - (u t 0).1 0) (-(s + 1))
    have q3 := Real.rpow_pos_of_pos (by linarith : 0 < (u t 2).1 0 - (u t 1).1 0) (-(s + 1))
    rw [e0, e2]
    constructor <;> linarith
  have hv0 : ∀ i, (u 0 i).2 0 = 0 := fun i => by rw [hu0, epsData_vel]; simp
  have hl0 : triLp s X 0 0 < 0 :=
    lim_neg_of_deriv_neg (A := fun t => (pairField 1 (rieszForce s) (u t) 0).2 0)
      (fun t => (hder 0 t).2) (fun t _ => (hacc t).1) (hv0 0) (hco 0)
  have hl2 : 0 < triLp s X 2 0 := by
    have := lim_neg_of_deriv_neg (v := fun t => -(u t 2).2 0)
      (A := fun t => -(pairField 1 (rieszForce s) (u t) 2).2 0)
      (fun t => (hder 2 t).2.neg) (fun t _ => by linarith [(hacc t).2])
      (by simp [hv0 2]) (hco 2).neg
    linarith
  -- momentum
  have hmu := tri_momentum hc hu gu (by rw [hu0]; exact hmzX)
  have hsum : triLp s X 0 0 + triLp s X 1 0 + triLp s X 2 0 = 0 := by
    have h := ((hco 0).add (hco 1)).add (hco 2)
    have h' : Tendsto (fun t => (u t 0).2 0 + (u t 1).2 0 + (u t 2).2 0) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun t => ((hmu t).2).symm
    exact tendsto_nhds_unique h h'
  refine ⟨X, hXW, hmzX, epsData_vel ε, ?_⟩
  rw [triUp_of_isMeanZero hmzX]
  intro i j hij
  have h := congrArg (fun v : Pos 1 => v 0) hij
  simp only [PiLp.neg_apply] at h
  rcases hl1ne.lt_or_gt with h1 | h1 <;> fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at h <;> linarith

end KineticRiesz.Impl.LaneD.FailTriple
