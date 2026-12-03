import Mathlib

/-!
# Global flows of locally-in-time Lipschitz vector fields

Infrastructure for Glassey §4.2.1, eq. (4.3) (supporting estimate `g_char_measure`).

For a jointly continuous time-dependent vector field `f : ℝ → E → E` on a Banach space that is
Lipschitz in space uniformly on every bounded time interval (`IsLipField f`), every initial value
problem `γ' = f t γ`, `γ t₀ = x₀` has a unique global `C¹` solution. We construct it
(`IsLipField.flow`), prove the cocycle/inverse identities, the Lipschitz dependence on the initial
point and joint continuity.

Mathlib's Picard–Lindelöf theorem is local; global existence is obtained with a Lipschitz radial
cut-off of the field and a two-sided Grönwall a-priori bound.
-/

namespace TerminalFieldCoulomb.Glassey

open Set Filter Topology Metric Function
open scoped NNReal

section Gronwall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem gronwallBound_le_mul_exp {δ K ε x : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K) :
    gronwallBound δ K ε x ≤ (δ + ε * x) * Real.exp (K * x) := by
  rcases eq_or_lt_of_le hK with rfl | hK
  · simp only [gronwallBound_K0, zero_mul, Real.exp_zero, mul_one, le_refl]
  · rw [gronwallBound_of_K_ne_0 hK.ne']
    have he := Real.exp_pos (K * x)
    have key : Real.exp (K * x) - 1 ≤ K * x * Real.exp (K * x) := by
      have h := Real.add_one_le_exp (-(K * x))
      have h2 : Real.exp (-(K * x)) * Real.exp (K * x) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith
    have hεK : 0 ≤ ε / K := div_nonneg hε hK.le
    calc δ * Real.exp (K * x) + ε / K * (Real.exp (K * x) - 1)
        ≤ δ * Real.exp (K * x) + ε / K * (K * x * Real.exp (K * x)) := by gcongr
      _ = (δ + ε * x) * Real.exp (K * x) := by field_simp

/-- Two-sided Grönwall inequality on a closed interval around `t₀`. -/
theorem norm_le_gronwallBound_Icc {γ γ' : ℝ → E} {a b t₀ δ K ε : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (γ' t) (Icc a b) t)
    (h0 : ‖γ t₀‖ ≤ δ) (hb : ∀ t ∈ Icc a b, ‖γ' t‖ ≤ K * ‖γ t‖ + ε) :
    ∀ t ∈ Icc a b, ‖γ t‖ ≤ gronwallBound δ K ε |t - t₀| := by
  intro t ht
  rcases le_total t₀ t with h | h
  · have hc : ContinuousOn γ (Icc t₀ b) := fun s hs =>
      ((hγ s ⟨ht₀.1.trans hs.1, hs.2⟩).continuousWithinAt).mono (Icc_subset_Icc_left ht₀.1)
    have hd : ∀ s ∈ Ico t₀ b, HasDerivWithinAt γ (γ' s) (Ici s) s := fun s hs =>
      (hγ s ⟨ht₀.1.trans hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left (ht₀.1.trans hs.1)))
    have := norm_le_gronwallBound_of_norm_deriv_right_le hc hd h0
      (fun s hs => hb s ⟨ht₀.1.trans hs.1, hs.2.le⟩) t ⟨h, ht.2⟩
    rwa [abs_of_nonneg (sub_nonneg.2 h)]
  · set σ : ℝ → E := fun s => γ (-s) with hσ
    have hc : ContinuousOn σ (Icc (-t₀) (-a)) := by
      intro s hs
      have hs' : -s ∈ Icc a b := ⟨by linarith [hs.2], by linarith [hs.1, ht₀.2]⟩
      have h1 := ((hγ _ hs').continuousWithinAt).mono (Icc_subset_Icc_right ht₀.2)
      have h2 : ContinuousWithinAt (fun s : ℝ => -s) (Icc (-t₀) (-a)) s :=
        continuous_neg.continuousWithinAt
      refine h1.comp h2 fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hd : ∀ s ∈ Ico (-t₀) (-a), HasDerivWithinAt σ (-γ' (-s)) (Ici s) s := by
      intro s hs
      have hs' : -s ∈ Icc a b := ⟨by linarith [hs.2], by linarith [hs.1, ht₀.2]⟩
      have h1 : HasDerivWithinAt γ (γ' (-s)) (Iic (-s)) (-s) :=
        (hγ _ hs').mono_of_mem_nhdsWithin (mem_of_superset
          (Icc_mem_nhdsLE (by linarith [hs.2] : a < -s)) (Icc_subset_Icc_right hs'.2))
      have h2 : HasDerivWithinAt (fun s : ℝ => -s) (-1) (Ici s) s :=
        (hasDerivAt_neg s).hasDerivWithinAt
      have := h1.scomp s h2 (fun u hu => by
        simp only [mem_Ici, mem_Iic] at hu ⊢; linarith)
      simpa [σ, Function.comp_def] using this
    have := norm_le_gronwallBound_of_norm_deriv_right_le hc hd (by simpa [σ] using h0)
      (fun s hs => by
        have hs' : -s ∈ Icc a b := ⟨by linarith [hs.2], by linarith [hs.1, ht₀.2]⟩
        simpa [σ] using hb (-s) hs') (-t) ⟨by linarith, by linarith [ht.1]⟩
    simp only [σ, neg_neg] at this
    rw [abs_of_nonpos (sub_nonpos.2 h)]
    convert this using 2
    ring

end Gronwall

section Retract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial retraction onto the closed ball of radius `R` about `0`. -/
noncomputable def ballRetract (R : ℝ) (x : E) : E :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

theorem ballRetract_of_norm_le {R : ℝ} {x : E} (h : ‖x‖ ≤ R) : ballRetract R x = x := ite_eq_left h

theorem norm_ballRetract_le {R : ℝ} (hR : 0 ≤ R) (x : E) :
    ‖ballRetract R x‖ ≤ R ∧ ‖ballRetract R x‖ ≤ ‖x‖ := by
  unfold ballRetract
  split_ifs with h
  · exact ⟨h, le_rfl⟩
  · push Not at h
    have hx : 0 < ‖x‖ := hR.trans_lt h
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hx.le), div_mul_cancel₀ _ hx.ne']
    exact ⟨le_rfl, h.le⟩

theorem dist_ballRetract_le {R : ℝ} (hR : 0 ≤ R) (x y : E) :
    dist (ballRetract R x) (ballRetract R y) ≤ 2 * dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  -- general bound when the first point is outside the ball
  have out : ∀ u v : E, R < ‖u‖ →
      ‖(R / ‖u‖) • u - ballRetract R v‖ ≤ 2 * ‖u - v‖ := by
    intro u v hu
    have hu0 : 0 < ‖u‖ := hR.trans_lt hu
    unfold ballRetract
    split_ifs with hv
    · have h1 : ‖(R / ‖u‖) • u - u‖ = ‖u‖ - R := by
        rw [show (R / ‖u‖) • u - u = (R / ‖u‖ - 1) • u by rw [sub_smul, one_smul], norm_smul]
        rw [show R / ‖u‖ - 1 = -((‖u‖ - R) / ‖u‖) by field_simp; ring, norm_neg,
          Real.norm_of_nonneg (div_nonneg (by linarith) hu0.le), div_mul_cancel₀ _ hu0.ne']
      have h2 : ‖u‖ - ‖v‖ ≤ ‖u - v‖ := norm_sub_norm_le u v
      calc ‖(R / ‖u‖) • u - v‖ ≤ ‖(R / ‖u‖) • u - u‖ + ‖u - v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 2 * ‖u - v‖ := by rw [h1]; linarith
    · push Not at hv
      have hv0 : 0 < ‖v‖ := hR.trans_lt hv
      have e : (R / ‖u‖) • u - (R / ‖v‖) • v =
          (R / ‖u‖) • (u - v) + (R * ((‖v‖ - ‖u‖) / (‖u‖ * ‖v‖))) • v := by
        rw [smul_sub]
        have : (R / ‖u‖) • v - (R / ‖v‖) • v = (R * ((‖v‖ - ‖u‖) / (‖u‖ * ‖v‖))) • v := by
          rw [← sub_smul]; congr 1; field_simp
        rw [sub_add_eq_add_sub, ← this]; abel
      rw [e]
      have hRu : R / ‖u‖ ≤ 1 := (div_le_one hu0).2 hu.le
      calc ‖(R / ‖u‖) • (u - v) + (R * ((‖v‖ - ‖u‖) / (‖u‖ * ‖v‖))) • v‖
          ≤ ‖(R / ‖u‖) • (u - v)‖ + ‖(R * ((‖v‖ - ‖u‖) / (‖u‖ * ‖v‖))) • v‖ := norm_add_le _ _
        _ = R / ‖u‖ * ‖u - v‖ + R * (|‖v‖ - ‖u‖| / ‖u‖) := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hR hu0.le), Real.norm_eq_abs,
              abs_mul, abs_of_nonneg hR, abs_div, abs_of_pos (mul_pos hu0 hv0)]
            congr 1
            field_simp
        _ ≤ 1 * ‖u - v‖ + R * (‖u - v‖ / ‖u‖) := by
            gcongr
            rw [abs_sub_comm]; exact abs_norm_sub_norm_le u v
        _ = 1 * ‖u - v‖ + R / ‖u‖ * ‖u - v‖ := by ring
        _ ≤ 1 * ‖u - v‖ + 1 * ‖u - v‖ := by gcongr
        _ = 2 * ‖u - v‖ := by ring
  by_cases hx : ‖x‖ ≤ R
  · by_cases hy : ‖y‖ ≤ R
    · rw [ballRetract_of_norm_le hx, ballRetract_of_norm_le hy]
      linarith [norm_nonneg (x - y)]
    · push Not at hy
      rw [norm_sub_rev, norm_sub_rev x y]
      have := out y x hy
      unfold ballRetract at this ⊢
      rwa [ite_eq_right (not_le.2 hy)]
  · push Not at hx
    have := out x y hx
    unfold ballRetract at this ⊢
    rwa [ite_eq_right (not_le.2 hx)]

end Retract

/-- A time-dependent vector field that is jointly continuous and Lipschitz in space, uniformly
on every bounded time interval. -/
structure IsLipField {E : Type*} [NormedAddCommGroup E] (f : ℝ → E → E) : Prop where
  continuous : Continuous (uncurry f)
  lipschitz : ∀ T : ℝ, ∃ K : ℝ≥0, ∀ t ∈ Icc (-T) T, LipschitzWith K (f t)

section Existence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E → E}

/-- Uniqueness on a closed interval for a field that is Lipschitz on that interval. -/
theorem eqOn_Icc_of_hasDerivWithinAt {K : ℝ≥0} {a b t₀ : ℝ}
    (hK : ∀ t ∈ Icc a b, LipschitzWith K (f t)) (ht₀ : t₀ ∈ Icc a b) {γ₁ γ₂ : ℝ → E}
    (h₁ : ∀ t ∈ Icc a b, HasDerivWithinAt γ₁ (f t (γ₁ t)) (Icc a b) t)
    (h₂ : ∀ t ∈ Icc a b, HasDerivWithinAt γ₂ (f t (γ₂ t)) (Icc a b) t)
    (h : γ₁ t₀ = γ₂ t₀) : EqOn γ₁ γ₂ (Icc a b) := by
  have hc₁ : ContinuousOn γ₁ (Icc a b) := fun t ht => (h₁ t ht).continuousWithinAt
  have hc₂ : ContinuousOn γ₂ (Icc a b) := fun t ht => (h₂ t ht).continuousWithinAt
  rw [← Icc_union_Icc_eq_Icc ht₀.1 ht₀.2]
  apply EqOn.union
  · have hsub : Icc a t₀ ⊆ Icc a b := Icc_subset_Icc_right ht₀.2
    have hd : ∀ γ : ℝ → E, (∀ t ∈ Icc a b, HasDerivWithinAt γ (f t (γ t)) (Icc a b) t) →
        ∀ t ∈ Ioc a t₀, HasDerivWithinAt γ (f t (γ t)) (Iic t) t := fun γ hγ t ht =>
      (hγ t (hsub (Ioc_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsLE ht.1) (Icc_subset_Icc_right (ht.2.trans ht₀.2)))
    exact ODE_solution_unique_of_mem_Icc_left (s := fun _ => univ)
      (fun t ht => (hK t (hsub (Ioc_subset_Icc_self ht))).lipschitzOnWith)
      (hc₁.mono hsub) (hd γ₁ h₁) (fun _ _ => trivial) (hc₂.mono hsub) (hd γ₂ h₂)
      (fun _ _ => trivial) h
  · have hsub : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left ht₀.1
    have hd : ∀ γ : ℝ → E, (∀ t ∈ Icc a b, HasDerivWithinAt γ (f t (γ t)) (Icc a b) t) →
        ∀ t ∈ Ico t₀ b, HasDerivWithinAt γ (f t (γ t)) (Ici t) t := fun γ hγ t ht =>
      (hγ t (hsub (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left (ht₀.1.trans ht.1)))
    exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ)
      (fun t ht => (hK t (hsub (Ico_subset_Icc_self ht))).lipschitzOnWith)
      (hc₁.mono hsub) (hd γ₁ h₁) (fun _ _ => trivial) (hc₂.mono hsub) (hd γ₂ h₂)
      (fun _ _ => trivial) h

/-- Existence on a closed interval for a jointly continuous field that is Lipschitz on it. -/
theorem exists_hasDerivWithinAt_Icc [CompleteSpace E] (hc : Continuous (uncurry f)) {K : ℝ≥0} {a b t₀ : ℝ}
    (hK : ∀ t ∈ Icc a b, LipschitzWith K (f t)) (ht₀ : t₀ ∈ Icc a b) (x₀ : E) :
    ∃ γ : ℝ → E, γ t₀ = x₀ ∧ ∀ t ∈ Icc a b, HasDerivWithinAt γ (f t (γ t)) (Icc a b) t := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  -- bound of the field along the constant curve `x₀`
  obtain ⟨M₀', hM₀'⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (f := fun t => f t x₀) (hc.comp (continuous_id.prodMk continuous_const)).continuousOn
  set M₀ : ℝ := max M₀' 0 with hM₀def
  have hM₀ : ∀ t ∈ Icc a b, ‖f t x₀‖ ≤ M₀ := fun t ht => (hM₀' t ht).trans (le_max_left _ _)
  have hM₀0 : 0 ≤ M₀ := le_max_right _ _
  set T : ℝ := b - a with hT
  have hT0 : 0 ≤ T := sub_nonneg.2 hab
  set R : ℝ := gronwallBound 0 K M₀ T + 1 with hR
  have hG0 : 0 ≤ gronwallBound 0 K M₀ T := by
    have := gronwallBound_mono le_rfl hM₀0 K.2 hT0
    rwa [gronwallBound_x0] at this
  have hR0 : 0 ≤ R := by linarith
  set g : ℝ → E → E := fun t x => f t (x₀ + ballRetract R (x - x₀)) with hg
  have hgnorm : ∀ t ∈ Icc a b, ∀ x, ‖g t x‖ ≤ M₀ + K * ‖x - x₀‖ ∧ ‖g t x‖ ≤ M₀ + K * R := by
    intro t ht x
    have h1 : ‖f t (x₀ + ballRetract R (x - x₀)) - f t x₀‖ ≤ K * ‖ballRetract R (x - x₀)‖ := by
      have := (hK t ht).dist_le_mul (x₀ + ballRetract R (x - x₀)) x₀
      simpa [dist_eq_norm] using this
    have h2 := norm_ballRetract_le hR0 (x - x₀)
    have h3 : ‖g t x‖ ≤ M₀ + K * ‖ballRetract R (x - x₀)‖ := by
      calc ‖g t x‖ ≤ ‖f t x₀‖ + ‖f t (x₀ + ballRetract R (x - x₀)) - f t x₀‖ := by
            simp only [hg]; exact norm_le_insert' _ _
        _ ≤ M₀ + K * ‖ballRetract R (x - x₀)‖ := add_le_add (hM₀ t ht) h1
    exact ⟨h3.trans (by gcongr; exact h2.2), h3.trans (by gcongr; exact h2.1)⟩
  set L : ℝ≥0 := ⟨M₀ + K * R, by positivity⟩ with hL
  set A : ℝ≥0 := ⟨(M₀ + K * R) * T, by positivity⟩ with hA
  have hPL : IsPicardLindelof g (⟨t₀, ht₀⟩ : Icc a b) x₀ A 0 L (K * 2) := by
    refine ⟨fun t ht => ?_, fun x _ => ?_, fun t ht x _ => ?_, ?_⟩
    · refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun x y => ?_)
      have h1 := (hK t ht).dist_le_mul (x₀ + ballRetract R (x - x₀)) (x₀ + ballRetract R (y - x₀))
      have h2 := dist_ballRetract_le hR0 (x - x₀) (y - x₀)
      rw [dist_add_left] at h1
      rw [dist_sub_right] at h2
      simp only [hg, NNReal.coe_mul, NNReal.coe_ofNat]
      calc dist (f t (x₀ + ballRetract R (x - x₀))) (f t (x₀ + ballRetract R (y - x₀)))
          ≤ K * dist (ballRetract R (x - x₀)) (ballRetract R (y - x₀)) := h1
        _ ≤ K * (2 * dist x y) := by gcongr
        _ = K * 2 * dist x y := by ring
    · exact (hc.comp (continuous_id.prodMk continuous_const)).continuousOn
    · exact (hgnorm t ht x).2
    · change (M₀ + K * R) * max (b - t₀) (t₀ - a) ≤ (M₀ + K * R) * T - 0
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left (max_le (by linarith [ht₀.1]) (by linarith [ht₀.2]))
        (by positivity)
  obtain ⟨γ, hγ0, hγ⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  -- a-priori bound: the solution stays in the ball where the cut-off is inactive
  have hbd : ∀ t ∈ Icc a b, ‖γ t - x₀‖ ≤ gronwallBound 0 K M₀ T := by
    intro t ht
    have := norm_le_gronwallBound_Icc (γ := fun s => γ s - x₀) (γ' := fun s => g s (γ s))
      (δ := 0) (K := K) (ε := M₀) ht₀
      (fun s hs => (hγ s hs).sub_const x₀) (by simp [hγ0])
      (fun s hs => by
        have := (hgnorm s hs (γ s)).1
        linarith) t ht
    refine this.trans (gronwallBound_mono le_rfl hM₀0 K.2 ?_)
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2, ht₀.1, ht₀.2]
  refine ⟨γ, hγ0, fun t ht => ?_⟩
  have hin : ‖γ t - x₀‖ ≤ R := by linarith [hbd t ht]
  have : g t (γ t) = f t (γ t) := by
    simp only [hg, ballRetract_of_norm_le hin, add_sub_cancel]
  rw [← this]
  exact hγ t ht

end Existence

section GlobalFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E → E}

namespace IsLipField

omit [NormedSpace ℝ E] in
theorem exists_lipschitz_Icc (hf : IsLipField f) (a b : ℝ) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc a b, LipschitzWith K (f t) := by
  obtain ⟨K, hK⟩ := hf.lipschitz (max |a| |b|)
  exact ⟨K, fun t ht => hK t ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, ht.1],
    by linarith [le_abs_self b, le_max_right |a| |b|, ht.2]⟩⟩

variable [CompleteSpace E]

/-- Global existence for the initial value problem of an `IsLipField`. -/
theorem exists_hasDerivAt (hf : IsLipField f) (t₀ : ℝ) (x₀ : E) :
    ∃ γ : ℝ → E, γ t₀ = x₀ ∧ ∀ t, HasDerivAt γ (f t (γ t)) t := by
  have hloc : ∀ T : ℝ, ∃ γ : ℝ → E, γ t₀ = x₀ ∧ ∀ t ∈ Icc (t₀ - T) (t₀ + T),
      HasDerivWithinAt γ (f t (γ t)) (Icc (t₀ - T) (t₀ + T)) t := by
    intro T
    by_cases hT : 0 ≤ T
    · obtain ⟨K, hK⟩ := hf.exists_lipschitz_Icc (t₀ - T) (t₀ + T)
      exact exists_hasDerivWithinAt_Icc hf.continuous hK ⟨by linarith, by linarith⟩ x₀
    · refine ⟨fun _ => x₀, rfl, fun t ht => absurd (ht.1.trans ht.2) (by linarith)⟩
  choose γ hγ0 hγ using hloc
  have hagree : ∀ T T', 0 ≤ T → T ≤ T' → ∀ t ∈ Icc (t₀ - T) (t₀ + T), γ T t = γ T' t := by
    intro T T' hT hTT' t ht
    obtain ⟨K, hK⟩ := hf.exists_lipschitz_Icc (t₀ - T) (t₀ + T)
    have hsub : Icc (t₀ - T) (t₀ + T) ⊆ Icc (t₀ - T') (t₀ + T') :=
      Icc_subset_Icc (by linarith) (by linarith)
    refine eqOn_Icc_of_hasDerivWithinAt (t₀ := t₀) hK ⟨by linarith, by linarith⟩ (hγ T)
      (fun s hs => (hγ T' s (hsub hs)).mono hsub) ?_ ht
    rw [hγ0, hγ0]
  refine ⟨fun t => γ (|t - t₀| + 1) t, by simp [hγ0], fun t => ?_⟩
  set T₁ := |t - t₀| + 2 with hT₁
  have h1 := neg_abs_le (t - t₀)
  have h2 := le_abs_self (t - t₀)
  have hint : Icc (t₀ - T₁) (t₀ + T₁) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hev : (fun s => γ (|s - t₀| + 1) s) =ᶠ[𝓝 t] γ T₁ := by
    filter_upwards [Ioo_mem_nhds (show t - 1 < t by linarith) (show t < t + 1 by linarith)]
      with s hs
    have hst : |s - t| < 1 := abs_sub_lt_iff.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h3 := abs_sub_le s t t₀
    exact hagree _ _ (by positivity) (by linarith) s
      ⟨by linarith [neg_abs_le (s - t₀)], by linarith [le_abs_self (s - t₀)]⟩
  have hd : HasDerivAt (γ T₁) (f t (γ T₁ t)) t :=
    (hγ T₁ t (mem_of_mem_nhds hint)).hasDerivAt hint
  have heq : (fun s => γ (|s - t₀| + 1) s) t = γ T₁ t := hev.eq_of_nhds
  rw [heq]
  exact hd.congr_of_eventuallyEq hev

/-- The global flow: `hf.flow t₀ x₀ t` is the value at time `t` of the solution through `x₀` at
time `t₀` (Glassey's `(X, V)(t, t₀, x₀)`). -/
noncomputable def flow (hf : IsLipField f) (t₀ : ℝ) (x₀ : E) : ℝ → E :=
  (hf.exists_hasDerivAt t₀ x₀).choose

variable (hf : IsLipField f)

@[simp] theorem flow_self (t₀ : ℝ) (x₀ : E) : hf.flow t₀ x₀ t₀ = x₀ :=
  (hf.exists_hasDerivAt t₀ x₀).choose_spec.1

theorem hasDerivAt_flow (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    HasDerivAt (hf.flow t₀ x₀) (f t (hf.flow t₀ x₀ t)) t :=
  (hf.exists_hasDerivAt t₀ x₀).choose_spec.2 t

theorem continuous_flow (t₀ : ℝ) (x₀ : E) : Continuous (hf.flow t₀ x₀) :=
  continuous_iff_continuousAt.2 fun t => (hf.hasDerivAt_flow t₀ x₀ t).continuousAt

/-- Any solution on a closed interval containing the initial time is the flow there. -/
theorem eq_flow_of_Icc {t₀ : ℝ} {x₀ : E} {a b : ℝ} (ht₀ : t₀ ∈ Icc a b) {γ : ℝ → E}
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (f t (γ t)) (Icc a b) t) (h0 : γ t₀ = x₀) :
    ∀ t ∈ Icc a b, γ t = hf.flow t₀ x₀ t := by
  obtain ⟨K, hK⟩ := hf.exists_lipschitz_Icc a b
  exact fun t ht => eqOn_Icc_of_hasDerivWithinAt hK ht₀ hγ
    (fun s _ => (hf.hasDerivAt_flow t₀ x₀ s).hasDerivWithinAt) (by rw [h0, flow_self]) ht

theorem eq_flow_of_hasDerivAt {t₀ : ℝ} {x₀ : E} {γ : ℝ → E}
    (hγ : ∀ t, HasDerivAt γ (f t (γ t)) t) (h0 : γ t₀ = x₀) : γ = hf.flow t₀ x₀ :=
  funext fun t => hf.eq_flow_of_Icc (a := min t₀ t) (b := max t₀ t)
    ⟨min_le_left _ _, le_max_left _ _⟩ (fun s _ => (hγ s).hasDerivWithinAt) h0 t
    ⟨min_le_right _ _, le_max_right _ _⟩

/-- Cocycle property of the flow. -/
theorem flow_flow (t₀ : ℝ) (x₀ : E) (s t : ℝ) :
    hf.flow s (hf.flow t₀ x₀ s) t = hf.flow t₀ x₀ t :=
  (congrFun (hf.eq_flow_of_hasDerivAt (hf.hasDerivAt_flow t₀ x₀) rfl) t).symm

/-- The time-`t₀` map of the flow started at time `t` inverts the time-`t` map started at `t₀`. -/
theorem flow_flow_self (t₀ : ℝ) (x₀ : E) (t : ℝ) : hf.flow t (hf.flow t₀ x₀ t) t₀ = x₀ := by
  rw [flow_flow, flow_self]

/-- Lipschitz dependence on the initial point. -/
theorem dist_flow_le {K : ℝ≥0} {t₀ t : ℝ} (hK : ∀ s ∈ uIcc t₀ t, LipschitzWith K (f s))
    (x y : E) :
    dist (hf.flow t₀ x t) (hf.flow t₀ y t) ≤ dist x y * Real.exp (K * |t - t₀|) := by
  have ht₀ : t₀ ∈ Icc (min t₀ t) (max t₀ t) := ⟨min_le_left _ _, le_max_left _ _⟩
  have := norm_le_gronwallBound_Icc (γ := fun s => hf.flow t₀ x s - hf.flow t₀ y s)
    (γ' := fun s => f s (hf.flow t₀ x s) - f s (hf.flow t₀ y s)) (δ := dist x y) (K := K)
    (ε := 0) ht₀
    (fun s _ => ((hf.hasDerivAt_flow t₀ x s).sub (hf.hasDerivAt_flow t₀ y s)).hasDerivWithinAt)
    (by simp [dist_eq_norm])
    (fun s hs => by
      have := (hK s hs).dist_le_mul (hf.flow t₀ x s) (hf.flow t₀ y s)
      simpa [dist_eq_norm] using this) t ⟨min_le_right _ _, le_max_right _ _⟩
  rw [gronwallBound_ε0] at this
  simpa [dist_eq_norm] using this

/-- Joint continuity of `(x, t) ↦ flow t₀ x t`. -/
theorem continuous_flow_uncurry (t₀ : ℝ) :
    Continuous (fun p : E × ℝ => hf.flow t₀ p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, t⟩
  set T := |t - t₀| + 1 with hT
  obtain ⟨K, hK⟩ := hf.exists_lipschitz_Icc (t₀ - T) (t₀ + T)
  have hL : ∀ s ∈ Ioo (t₀ - T) (t₀ + T), LipschitzOnWith (Real.toNNReal (Real.exp (K * T)))
      (fun x => hf.flow t₀ x s) univ := by
    intro s hs
    refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun x y => ?_)
    have huIcc : uIcc t₀ s ⊆ Icc (t₀ - T) (t₀ + T) :=
      uIcc_subset_Icc ⟨by linarith [abs_nonneg (t - t₀)], by linarith [abs_nonneg (t - t₀)]⟩
        (Ioo_subset_Icc_self hs)
    refine (hf.dist_flow_le (fun r hr => hK r (huIcc hr)) x y).trans ?_
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]
    gcongr
    rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
  have hc := continuousOn_prod_of_continuousOn_lipschitzOnWith
    (fun p : E × ℝ => hf.flow t₀ p.1 p.2) _ (fun x _ => (hf.continuous_flow t₀ x).continuousOn) hL
  have h1 := neg_abs_le (t - t₀)
  have h2 := le_abs_self (t - t₀)
  exact hc.continuousAt (prod_mem_nhds univ_mem (Ioo_mem_nhds (by linarith) (by linarith)))

theorem continuous_flow_apply (t₀ t : ℝ) : Continuous (fun x => hf.flow t₀ x t) :=
  (hf.continuous_flow_uncurry t₀).comp (continuous_id.prodMk continuous_const)

/-- The time-`t₀ → t` map of the flow as a homeomorphism. -/
noncomputable def flowHomeomorph (t₀ t : ℝ) : E ≃ₜ E where
  toFun x := hf.flow t₀ x t
  invFun x := hf.flow t x t₀
  left_inv x := hf.flow_flow_self t₀ x t
  right_inv x := hf.flow_flow_self t x t₀
  continuous_toFun := hf.continuous_flow_apply t₀ t
  continuous_invFun := hf.continuous_flow_apply t t₀

@[simp] theorem flowHomeomorph_apply (t₀ t : ℝ) (x : E) :
    hf.flowHomeomorph t₀ t x = hf.flow t₀ x t := rfl

@[simp] theorem flowHomeomorph_symm_apply (t₀ t : ℝ) (x : E) :
    (hf.flowHomeomorph t₀ t).symm x = hf.flow t x t₀ := rfl

/-- Joint continuity in the initial time, the initial point and the time. -/
theorem continuous_flow_uncurry₃ :
    Continuous (fun p : ℝ × E × ℝ => hf.flow p.1 p.2.1 p.2.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x, t⟩
  -- `flow s y r = flow t₀ (flow s y t₀) r` and `(s, y) ↦ flow s y t₀` is continuous at `(t₀, x)`
  have key : (fun p : ℝ × E × ℝ => hf.flow p.1 p.2.1 p.2.2) =
      fun p => hf.flow t₀ (hf.flow p.1 p.2.1 t₀) p.2.2 :=
    funext fun p => (hf.flow_flow _ _ _ _).symm
  rw [key]
  refine ContinuousAt.comp (f := fun p : ℝ × E × ℝ => (hf.flow p.1 p.2.1 t₀, p.2.2))
    (g := fun q : E × ℝ => hf.flow t₀ q.1 q.2) ?_ ?_
  · exact (hf.continuous_flow_uncurry t₀).continuousAt
  refine ContinuousAt.prodMk ?_ continuous_snd.snd.continuousAt
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := hf.exists_lipschitz_Icc (t₀ - 1) (t₀ + 1)
  set C := Real.exp (K * 1) with hC
  have hCpos : 0 < C := Real.exp_pos _
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.continuousAt_iff.1 (hf.continuous_flow t₀ x).continuousAt
    (ε / (2 * C)) (by positivity)
  refine ⟨min δ₁ (min 1 (ε / (2 * C))), by positivity, fun {p} hp => ?_⟩
  rw [Prod.dist_eq, Prod.dist_eq] at hp
  have hp1 : dist p.1 t₀ < min δ₁ (min 1 (ε / (2 * C))) := (le_max_left _ _).trans_lt hp
  have hp2 : dist p.2.1 x < min δ₁ (min 1 (ε / (2 * C))) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hp
  simp only [flow_self]
  have hs1 : |p.1 - t₀| ≤ 1 := by
    rw [← Real.dist_eq]; exact hp1.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs1' := abs_le.1 hs1
  have huIcc : uIcc p.1 t₀ ⊆ Icc (t₀ - 1) (t₀ + 1) :=
    uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have h1 := hf.dist_flow_le (t₀ := p.1) (t := t₀) (fun r hr => hK r (huIcc hr)) p.2.1
    (hf.flow t₀ x p.1)
  rw [hf.flow_flow_self] at h1
  have h2 : Real.exp (K * |t₀ - p.1|) ≤ C := by
    rw [hC]; gcongr; rwa [abs_sub_comm]
  have h3 : dist (hf.flow t₀ x p.1) x < ε / (2 * C) := by
    have := hδ₁' (hp1.trans_le (min_le_left _ _)); simpa using this
  have h4 : dist p.2.1 x < ε / (2 * C) :=
    hp2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  calc dist (hf.flow p.1 p.2.1 t₀) x ≤ dist p.2.1 (hf.flow t₀ x p.1) * C :=
        h1.trans (mul_le_mul_of_nonneg_left h2 dist_nonneg)
    _ ≤ (dist p.2.1 x + dist x (hf.flow t₀ x p.1)) * C := by
        gcongr; exact dist_triangle _ _ _
    _ < (ε / (2 * C) + ε / (2 * C)) * C := by
        refine mul_lt_mul_of_pos_right (add_lt_add h4 ?_) hCpos
        rwa [dist_comm]
    _ = ε := by field_simp; ring

end IsLipField

end GlobalFlow

end TerminalFieldCoulomb.Glassey
