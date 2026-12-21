module

public import KineticRiesz.Impl.LaneE.N6TopFlow
public import KineticRiesz.Impl.LaneE.N6Log

/-!
# B2 / N6-top, order 1 in the borderline case `s = d - 2` (route L, PRD-37): log-Gronwall

* `gronwall_back_var`: backward Gronwall with a variable coefficient,
  `φ u ≤ 1 + ∫_u^t κ φ` on `[0,t]` gives `φ 0 ≤ exp (∫_0^t κ)`.
* `norm_fderiv_Z_le`: for backward characteristics with D's variational identity,
  `‖D Z_{t,0}‖ ≤ exp (∫_0^t κ)` when `‖D H_r‖ ≤ κ r` on `[0,t]`.
* `one_closure`: the generic order-1 closure. If the field bound `k` (continuous on `[0,b]`) obeys the
  feedback `‖D (f₀ ∘ Z t 0)‖ ≤ G → k t ≤ c1 + c2 log (max 1 G)`, then `k ≤ M` on `[0,b]`, with `M`
  depending only on `(T, C0, c1, c2)`. The logarithm turns the exponential flow bound into a linear
  Gronwall inequality.
* `rho_deriv_le`: the spatial density of a smooth function vanishing off `closedBall 0 R` is `C^{j+1}`,
  compactly supported, with `‖D^j ρ‖ ≤ vol(B_R) · A` when `‖D^j f‖ ≤ A`.
* `n6_one_log`: N6-F(iii) closed: for `s = d - 2`, a uniform bound on `‖D F(f t)‖` along every smooth
  solution with support in `closedBall 0 R` and `|ρ_t| ≤ Bρ`. Input: own `N6Log` (the bound
  `C (G ε + B (1 + log (1/ε)) + ‖ρ‖₁)`) with `ε = 1 / (2 max 1 (V · supD 1 (f t) R))`.

Generic; no frozen statement.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.N6Top

open Set MeasureTheory Metric
open scoped ContDiff
open KineticRiesz.Impl.LaneD.JointCont

/-- Backward Gronwall with a variable coefficient. -/
theorem gronwall_back_var {φ κ : ℝ → ℝ} (hφ : Continuous φ) (hκ : Continuous κ) {t : ℝ}
    (ht : 0 ≤ t) (hκ0 : ∀ u ∈ Icc (0 : ℝ) t, 0 ≤ κ u)
    (h : ∀ u ∈ Icc (0 : ℝ) t, φ u ≤ 1 + ∫ r in u..t, κ r * φ r) :
    φ 0 ≤ Real.exp (∫ r in (0 : ℝ)..t, κ r) := by
  set Ψ : ℝ → ℝ := fun u => 1 + ∫ r in u..t, κ r * φ r with hΨdef
  set E : ℝ → ℝ := fun u => Real.exp (-∫ r in u..t, κ r) with hEdef
  have hg : Continuous (fun r => κ r * φ r) := hκ.mul hφ
  have hΨ : ∀ u, HasDerivAt Ψ (-(κ u * φ u)) u := fun u =>
    (intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add 1
  have hI : ∀ u, HasDerivAt (fun u => -∫ r in u..t, κ r) (κ u) u := fun u => by
    have h := (intervalIntegral.integral_hasDerivAt_left (a := u) (b := t)
      (hκ.intervalIntegrable u t) hκ.aestronglyMeasurable.stronglyMeasurableAtFilter
      hκ.continuousAt).neg
    rw [neg_neg] at h
    exact h
  have hE : ∀ u, HasDerivAt E (E u * κ u) u := fun u => (hI u).exp
  have hG : ∀ u, HasDerivAt (fun u => Ψ u * E u) (-(κ u * φ u) * E u + Ψ u * (E u * κ u)) u :=
    fun u => (hΨ u).mul (hE u)
  have hmono : MonotoneOn (fun u => Ψ u * E u) (Icc 0 t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (fun u _ => (hG u).continuousAt.continuousWithinAt) (fun u _ => (hG u).hasDerivWithinAt)
      (fun u hu => by
        rw [interior_Icc] at hu
        have hu' : u ∈ Icc 0 t := Ioo_subset_Icc_self hu
        have h1 := h u hu'
        have h2 := hκ0 u hu'
        have h3 : 0 < E u := Real.exp_pos _
        have e : -(κ u * φ u) * E u + Ψ u * (E u * κ u) = κ u * E u * (Ψ u - φ u) := by ring
        rw [e]
        exact mul_nonneg (mul_nonneg h2 h3.le) (by simp only [hΨdef] at h1 ⊢; linarith))
  have h0t : Ψ 0 * E 0 ≤ Ψ t * E t := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hGt : Ψ t * E t = 1 := by simp [hΨdef, hEdef]
  rw [hGt] at h0t
  have hpos := Real.exp_pos (∫ r in (0 : ℝ)..t, κ r)
  have hΨ0 : Ψ 0 ≤ Real.exp (∫ r in (0 : ℝ)..t, κ r) := by
    have e : E 0 = (Real.exp (∫ r in (0 : ℝ)..t, κ r))⁻¹ := by simp [hEdef, Real.exp_neg]
    rw [e, mul_inv_le_iff₀ hpos, one_mul] at h0t
    exact h0t
  exact (h 0 ⟨le_rfl, ht⟩).trans hΨ0

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- `‖D Z_{t,0}‖ ≤ exp (∫_0^t κ)` along backward characteristics. -/
theorem norm_fderiv_Z_le {H Z : ℝ → B → B} (hH : JC H) (hZ : JC Z) {t : ℝ} (ht : 0 ≤ t)
    (hvar : ∀ u z, fderiv ℝ (Z u) z =
      1 - ∫ r in u..t, (fderiv ℝ (H r) (Z r z)).comp (fderiv ℝ (Z r) z))
    {κ : ℝ → ℝ} (hκ : Continuous κ) (hκb : ∀ r ∈ Icc (0 : ℝ) t, ∀ y, ‖fderiv ℝ (H r) y‖ ≤ κ r)
    (z : B) : ‖fderiv ℝ (Z 0) z‖ ≤ Real.exp (∫ r in (0 : ℝ)..t, κ r) := by
  have hZ1 : Continuous (fun u => fderiv ℝ (Z u) z) :=
    (JC.fderiv hZ).continuous.comp (continuous_id.prodMk continuous_const)
  have hA : Continuous (fun r => fderiv ℝ (H r) (Z r z)) :=
    (JC.fderiv hH).continuous.comp (continuous_id.prodMk
      (hZ.continuous.comp (continuous_id.prodMk continuous_const)))
  have hφ : Continuous (fun u => ‖fderiv ℝ (Z u) z‖) := continuous_norm.comp hZ1
  refine gronwall_back_var hφ hκ ht (fun u hu => (norm_nonneg _).trans (hκb u hu z)) fun u hu => ?_
  rw [hvar u z]
  have hint : IntervalIntegrable (fun r => κ r * ‖fderiv ℝ (Z r) z‖) volume u t :=
    (hκ.mul hφ).intervalIntegrable _ _
  have h1 : ‖(1 : B →L[ℝ] B)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h2 : ‖∫ r in u..t, (fderiv ℝ (H r) (Z r z)).comp (fderiv ℝ (Z r) z)‖ ≤
      ∫ r in u..t, κ r * ‖fderiv ℝ (Z r) z‖ := by
    refine intervalIntegral.norm_integral_le_of_norm_le hu.2 (ae_of_all _ fun r hr => ?_) hint
    have hr' : r ∈ Icc (0 : ℝ) t := ⟨hu.1.trans hr.1.le, hr.2⟩
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hκb r hr' _) (norm_nonneg _))
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

/-- The generic order-1 closure (log-Gronwall). -/
theorem one_closure {T C0 c1 c2 : ℝ} (hC0 : 0 ≤ C0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) :
    ∃ M : ℝ, ∀ (H : ℝ → B → B) (Z : ℝ → ℝ → B → B) (f₀ : B → ℝ) (k : ℝ → ℝ) (b : ℝ),
      0 ≤ b → b ≤ T → JC H → (∀ t, JC (Z t)) →
      (∀ t u z, fderiv ℝ (Z t u) z =
        1 - ∫ r in u..t, (fderiv ℝ (H r) (Z t r z)).comp (fderiv ℝ (Z t r) z)) →
      Differentiable ℝ f₀ → (∀ z, ‖fderiv ℝ f₀ z‖ ≤ C0) →
      ContinuousOn k (Icc 0 b) → (∀ r ∈ Icc 0 b, ∀ y, ‖fderiv ℝ (H r) y‖ ≤ k r) →
      (∀ t ∈ Icc 0 b, ∀ G : ℝ, (∀ z, ‖fderiv ℝ (f₀ ∘ Z t 0) z‖ ≤ G) →
        k t ≤ c1 + c2 * Real.log (max 1 G)) →
      ∀ t ∈ Icc 0 b, k t ≤ M := by
  set A : ℝ := c1 + c2 * Real.log (max 1 C0) with hAdef
  have hlC : 0 ≤ Real.log (max 1 C0) := Real.log_nonneg (le_max_left _ _)
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A * Real.exp (c2 * T), ?_⟩
  intro H Z f₀ k b hb0 hbT hH hZ hvar hf₀ hf₀b hkc hk hfeed
  have hk0 : ∀ r ∈ Icc 0 b, 0 ≤ k r := fun r hr => (norm_nonneg _).trans (hk r hr 0)
  set k' : ℝ → ℝ := fun r => k (projIcc 0 b hb0 r) with hk'def
  have hk'c : Continuous k' :=
    hkc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun r => (projIcc 0 b hb0 r).2)
  have hk'eq : ∀ r ∈ Icc 0 b, k' r = k r := fun r hr => by
    simp only [hk'def, projIcc_of_mem hb0 hr]
  have hstep : ∀ t ∈ Icc (0 : ℝ) b, k t ≤ A + c2 * ∫ r in (0 : ℝ)..t, k r := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc le_rfl ht.2
    have hint : ∫ r in (0 : ℝ)..t, k' r = ∫ r in (0 : ℝ)..t, k r :=
      intervalIntegral.integral_congr fun r hr => by
        rw [uIcc_of_le ht.1] at hr; exact hk'eq r (hsub hr)
    set I : ℝ := ∫ r in (0 : ℝ)..t, k r with hIdef
    have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg ht.1 fun r hr => hk0 r (hsub hr)
    have hZ0 : ∀ z, ‖fderiv ℝ (Z t 0) z‖ ≤ Real.exp I := fun z => by
      have := norm_fderiv_Z_le hH (hZ t) ht.1 (hvar t) hk'c
        (fun r hr y => (hk r (hsub hr) y).trans_eq (hk'eq r (hsub hr)).symm) z
      rwa [hint] at this
    have hcomp : ∀ z, ‖fderiv ℝ (f₀ ∘ Z t 0) z‖ ≤ C0 * Real.exp I := fun z => by
      rw [fderiv_comp z (hf₀ _) (((hZ t).1 0).differentiable (by simp) z)]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hf₀b _) (hZ0 z) (norm_nonneg _) hC0)
    have h1 := hfeed t ht _ hcomp
    have hmax : max 1 (C0 * Real.exp I) ≤ max 1 C0 * Real.exp I := by
      have he : 1 ≤ Real.exp I := Real.one_le_exp hI0
      refine max_le ?_ ?_
      · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) he
      · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    have hlog : Real.log (max 1 (C0 * Real.exp I)) ≤ Real.log (max 1 C0) + I := by
      have hpos : 0 < max 1 (C0 * Real.exp I) := lt_of_lt_of_le one_pos (le_max_left _ _)
      refine (Real.log_le_log hpos hmax).trans_eq ?_
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    have h2 := mul_le_mul_of_nonneg_left hlog hc2
    rw [hAdef]
    linarith
  have hg := Impl.Holtsmark.gronwall_integral hc2 hkc hstep
  intro t ht
  exact (hg t ht).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (ht.2.trans hbT) hc2)) hA0)

variable {d : ℕ}

/-- Spatial density of a smooth function vanishing off `closedBall 0 R`: regularity, support and the
order-`j` bound `‖D^j ρ‖ ≤ vol(B_R) · A`. -/
theorem rho_deriv_le (j : ℕ) {f : Phase d → ℝ} (hf : ContDiff ℝ ∞ f) {R : ℝ}
    (hR : ∀ z, f z ≠ 0 → ‖z‖ ≤ R) {A : ℝ} (hA : ∀ z, ‖iteratedFDeriv ℝ j f z‖ ≤ A) :
    ContDiff ℝ (j + 1 : ℕ) (spatialDensity f) ∧ HasCompactSupport (spatialDensity f) ∧
      (∀ y : Pos d, R < ‖y‖ → spatialDensity f y = 0) ∧
      ∀ y, ‖iteratedFDeriv ℝ j (spatialDensity f) y‖ ≤
        (volume : Measure (Pos d)).real (closedBall 0 R) * A := by
  have hfc := hasCompactSupport_of_le hR
  have hbdd : ∀ i : ℕ, ∃ M : ℝ, ∀ p, ‖iteratedFDeriv ℝ i f p‖ ≤ M := fun i => by
    obtain ⟨M, hM⟩ := ((hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
      ).bddAbove_range_of_hasCompactSupport (hfc.iteratedFDeriv (𝕜 := ℝ) i).norm
    exact ⟨M, fun p => hM ⟨p, rfl⟩⟩
  choose M hM using hbdd
  classical
  set M' : ℕ → ℝ := fun i => if i = j then A else M i with hM'
  have hvan : ∀ (y : Pos d) (v : Pos d), R < ‖v‖ → f (y, v) = 0 := fun y v hv => by
    by_contra hne
    have h1 := hR _ hne
    have h2 := norm_snd_le ((y, v) : Phase d)
    linarith
  have hfj : ContDiff ℝ (j + 1 : ℕ) f := hf.of_le (by exact_mod_cast le_top)
  obtain ⟨hρC, hρb⟩ := VInt.vInt_contDiff_bound (X := Pos d) (V := Pos d) volume (j + 1) f R M' hfj
    hvan (fun i _ p => by
      simp only [hM']
      split_ifs with h
      · subst h; exact hA p
      · exact hM i p)
  have hρ : spatialDensity f = VInt.vInt volume f := rfl
  have hρvan : ∀ y : Pos d, R < ‖y‖ → spatialDensity f y = 0 := fun y hy => by
    have h0 : ∀ v, f (y, v) = 0 := fun v => by
      by_contra hne
      have h1 := hR _ hne
      have h2 := norm_fst_le ((y, v) : Phase d)
      linarith
    simp only [spatialDensity, h0, integral_zero]
  have hρc : HasCompactSupport (spatialDensity f) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) R) fun y hy => by
      rw [mem_closedBall, dist_zero_right, not_le] at hy
      exact hρvan y hy
  rw [← hρ] at hρC hρb
  refine ⟨hρC, hρc, hρvan, fun y => ?_⟩
  have := hρb j (Nat.le_succ j) y
  simpa [hM'] using this

/-- Elementary choice of `ε` in the N6Log bound. -/
theorem log_choice {X C G' V m Bρ I : ℝ} (hC : 0 ≤ C) (hV : 0 ≤ V) (hm : 0 ≤ m) (hB : 0 ≤ Bρ)
    (hG' : G' ≤ V * m)
    (h : ∀ ε : ℝ, 0 < ε → 2 * ε ≤ 1 → X ≤ C * (G' * ε + Bρ * (1 + Real.log (1 / ε)) + I)) :
    X ≤ C * (1 / 2 + Bρ * (1 + Real.log 2 + Real.log (max 1 V) + Real.log (max 1 m)) + I) := by
  set Q : ℝ := max 1 (V * m) with hQ
  have hQ1 : 1 ≤ Q := le_max_left _ _
  have hQ0 : 0 < Q := lt_of_lt_of_le one_pos hQ1
  have hε : 0 < 1 / (2 * Q) := by positivity
  have h2ε : 2 * (1 / (2 * Q)) ≤ 1 := by
    rw [show 2 * (1 / (2 * Q)) = 1 / Q by field_simp]
    exact div_le_one_of_le₀ hQ1 hQ0.le
  have hX := h _ hε h2ε
  have hG'Q : G' ≤ Q := hG'.trans (le_max_right _ _)
  have h1 : G' * (1 / (2 * Q)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hQle : Q ≤ max 1 V * max 1 m := by
    refine max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)) ?_
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) hm (hV.trans (le_max_right _ _))
  have hlog : Real.log (1 / (1 / (2 * Q))) ≤
      Real.log 2 + Real.log (max 1 V) + Real.log (max 1 m) := by
    rw [one_div_one_div, Real.log_mul (by norm_num) hQ0.ne', add_assoc]
    suffices hs : Real.log Q ≤ Real.log (max 1 V) + Real.log (max 1 m) by linarith
    have hpos : 0 < max 1 V := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hpos' : 0 < max 1 m := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [← Real.log_mul hpos.ne' hpos'.ne']
    exact Real.log_le_log hQ0 hQle
  refine hX.trans (mul_le_mul_of_nonneg_left ?_ hC)
  have := mul_le_mul_of_nonneg_left hlog hB
  nlinarith

/-- **N6-F(iii) closed (order 1, `s = d - 2`).** -/
theorem n6_one_log {s : ℝ} (hs0 : 0 ≤ s) (hsd : s = d - 2) {T C0 R Bρ : ℝ}
    (hC0 : 0 ≤ C0) (hR0 : 0 ≤ R) (hB : 0 ≤ Bρ) {f₀ : Phase d → ℝ}
    (hf₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀) (hf₀b : ∀ z, ‖fderiv ℝ f₀ z‖ ≤ C0) :
    ∃ L : ℝ, ∀ b : ℝ, 0 < b → b ≤ T → ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 b f →
      (∀ t ∈ Icc (0 : ℝ) b, ∀ z, f t z ≠ 0 → ‖z‖ ≤ R) →
      (∀ t ∈ Icc (0 : ℝ) b, ∀ y, |spatialDensity (f t) y| ≤ Bρ) →
      ∀ t ∈ Icc (0 : ℝ) b, ∀ x, ‖fderiv ℝ (rieszFieldSmooth s (f t)) x‖ ≤ L := by
  have hsd1 : s + 1 < d := by linarith
  obtain ⟨C, hC, hlog⟩ := N6Log.exists_norm_fderiv_rieszFieldSmooth_le_log hs0 hsd
  set V : ℝ := (volume : Measure (Pos d)).real (closedBall 0 R) with hVdef
  have hV : 0 ≤ V := measureReal_nonneg
  set c1 : ℝ := 1 + C * (1 / 2 + Bρ * (1 + Real.log 2 + Real.log (max 1 V)) + V * Bρ) with hc1def
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlV : 0 ≤ Real.log (max 1 V) := Real.log_nonneg (le_max_left _ _)
  have hc1 : 0 ≤ c1 := by positivity
  obtain ⟨M, hM⟩ := one_closure (B := Phase d) (T := T) hC0 hc1 (mul_nonneg hC hB)
  refine ⟨M, fun b hb hbT f hf hR hρB t ht x => ?_⟩
  have hs := X5b.lemRange_of hs0 hsd1
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  obtain ⟨Z, hHJ, hZ, hvar, hft⟩ := n6_setup hs hb hf
  obtain ⟨hJC, -⟩ := LaneD.LocalKappa.extField_reg (κ := 1) hs hb hf
  set F := LaneD.LocalKappa.extField s hb.le f with hFdef
  have hJ1 : FlowFin.IsJCn 1 F :=
    ⟨fun r => (hJC.1 r).of_le (by exact_mod_cast le_top), fun j _ => hJC.2 j⟩
  have hFr : ∀ r ∈ Icc (0 : ℝ) b, F r = rieszFieldSmooth s (f r) := fun r hr =>
    LaneD.LocalKappa.extField_of_mem s hb.le f hr
  have hsl : ∀ r ∈ Icc (0 : ℝ) b, ContDiff ℝ ∞ (f r) := fun r hr =>
    LaneD.SpatialDecay.contDiff_slice hr hf'.smooth
  set m : ℝ → ℝ := fun r => supD 1 (f r) R with hmdef
  have hm0 : ∀ r ∈ Icc (0 : ℝ) b, 0 ≤ m r := fun r hr =>
    (norm_nonneg _).trans (le_supD 1 (hsl r hr) hR0 (hR r hr) 0)
  set k : ℝ → ℝ := fun r => 1 + C * (1 / 2 + Bρ * (1 + Real.log 2 + Real.log (max 1 V) +
    Real.log (max 1 (m r))) + V * Bρ) with hkdef
  -- the field bound at each time
  have hF1 : ∀ r ∈ Icc (0 : ℝ) b, ∀ y, ‖fderiv ℝ (rieszFieldSmooth s (f r)) y‖ ≤ k r - 1 := by
    intro r hr y
    obtain ⟨hρC, hρc, hρvan, hρ1⟩ := rho_deriv_le 1 (hsl r hr) (hR r hr)
      (le_supD 1 (hsl r hr) hR0 (hR r hr))
    have hI : ∫ w, |spatialDensity (f r) w| ≤ V * Bρ := by
      have := integral_norm_le_of_support (g := spatialDensity (f r)) hρvan
        (fun w => by rw [Real.norm_eq_abs]; exact hρB r hr w)
      simpa [Real.norm_eq_abs] using this
    have hG : ∀ w, ‖fderiv ℝ (spatialDensity (f r)) w‖ ≤ V * m r := fun w => by
      rw [← norm_iteratedFDeriv_one]; exact hρ1 w
    have key := log_choice (X := ‖fderiv ℝ (rieszFieldSmooth s (f r)) y‖) (I := V * Bρ) hC hV
      (hm0 r hr) hB le_rfl fun ε hε h2ε =>
        (hlog (f r) (hρC.of_le (by exact_mod_cast Nat.le_add_left 1 1)) hρc Bρ (V * m r)
          (hρB r hr) hG ε hε h2ε y).trans
          (mul_le_mul_of_nonneg_left (by linarith) hC)
    simp only [hkdef]
    linarith
  have hlc : ContinuousOn (fun r => Real.log (max 1 (m r))) (Icc 0 b) :=
    (ContinuousOn.sup continuousOn_const (continuousOn_supD 1 hb hf'.smooth R)).log fun r _ =>
      (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
  have hkc : ContinuousOn k (Icc 0 b) :=
    continuousOn_const.add (continuousOn_const.mul ((continuousOn_const.add
      (continuousOn_const.mul (continuousOn_const.add hlc))).add continuousOn_const))
  have key := hM (FlowFin.kinV F) Z f₀ k b hb.le hbT hHJ hZ hvar
    (hf₀.differentiable (by simp)) hf₀b hkc
    (fun r hr y => by
      have h1 := norm_iteratedFDeriv_kinV_le hJ1 le_rfl le_rfl r y
      rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one, hFr r hr] at h1
      have h2 := hF1 r hr y.1
      linarith)
    (fun r hr G hG => by
      have he : f r = f₀ ∘ Z r 0 := funext (hft r hr)
      have hmG : m r ≤ G := supD_le 1 hR0 fun z => by
        rw [norm_iteratedFDeriv_one, he]; exact hG z
      have hl : Real.log (max 1 (m r)) ≤ Real.log (max 1 G) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl hmG)
      have := mul_le_mul_of_nonneg_left hl (mul_nonneg hC hB)
      simp only [hkdef, hc1def]
      nlinarith)
    t ht
  have := hF1 t ht x
  linarith

end KineticRiesz.Impl.LaneE.N6Top
