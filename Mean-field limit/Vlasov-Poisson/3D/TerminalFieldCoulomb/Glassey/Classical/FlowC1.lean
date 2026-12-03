import Mathlib
import TerminalFieldCoulomb.Glassey.Classical.FlowDeriv

/-!
# Joint `C¹` regularity of the flow and the linear transport solution operator

Building block for graph nodes `g_local_existence` (each iterate `f_{n+1}` of (4.35) is a
solution of a linear transport equation) and `g_class_membership` (the frozen `C¹` form).

* `IsLipField.hasDerivAt_flow_start_self`, `IsC1Field.hasDerivAt_flow_start`: differentiability of
  the flow in the initial time, `∂_{t₀} flow t₀ z s = -(jac t₀ z s) (f t₀ z)`.
* `hasFDerivAt_of_partials`: a map on `ℝ × E` with a partial time derivative and a partial
  spatial derivative continuous at the point is Fréchet differentiable there.
-/

namespace TerminalFieldCoulomb.Glassey

open Set Filter Topology Metric Function Asymptotics
open scoped NNReal

section Partials

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Partial derivatives (time derivative at the point, continuous spatial derivative) give a
Fréchet derivative on `ℝ × E`. -/
theorem hasFDerivAt_of_partials {g : ℝ × E → F} {g₁ : F} {g₂ : ℝ × E → E →L[ℝ] F} {p₀ : ℝ × E}
    (h₁ : HasDerivAt (fun t => g (t, p₀.2)) g₁ p₀.1)
    (h₂ : ∀ p, HasFDerivAt (fun x => g (p.1, x)) (g₂ p) p.2) (hc₂ : ContinuousAt g₂ p₀) :
    HasFDerivAt g ((ContinuousLinearMap.fst ℝ ℝ E).smulRight g₁ +
      (g₂ p₀).comp (ContinuousLinearMap.snd ℝ ℝ E)) p₀ := by
  obtain ⟨t₀, x₀⟩ := p₀
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  -- time part
  have ht := (hasDerivAt_iff_isLittleO_nhds_zero.1 h₁)
  rw [isLittleO_iff] at ht
  have ht' := ht hε2
  -- space part: continuity of `g₂`
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hc₂ (ε / 2) hε2
  have hball : ball (0 : ℝ × E) δ ∈ 𝓝 (0 : ℝ × E) := ball_mem_nhds _ hδ
  have ht'' : ∀ᶠ q : ℝ × E in 𝓝 0, ‖g (t₀ + q.1, x₀) - g (t₀, x₀) - q.1 • g₁‖ ≤ ε / 2 * ‖q.1‖ :=
    (continuous_fst.tendsto (0 : ℝ × E)).eventually ht'
  filter_upwards [hball, ht''] with q hq hq'
  obtain ⟨h, k⟩ := q
  simp only at hq'
  rw [mem_ball_zero_iff] at hq
  have hh : ‖h‖ ≤ ‖(h, k)‖ := norm_fst_le (h, k)
  have hk : ‖k‖ ≤ ‖(h, k)‖ := norm_snd_le (h, k)
  -- mean value for `y ↦ g (t₀ + h, y) - g₂ p₀ y` on the segment `[x₀, x₀ + k]`
  set φ : E → F := fun y => g (t₀ + h, y) - g₂ (t₀, x₀) y with hφ
  have hφd : ∀ y ∈ segment ℝ x₀ (x₀ + k), HasFDerivWithinAt φ (g₂ (t₀ + h, y) - g₂ (t₀, x₀))
      (segment ℝ x₀ (x₀ + k)) y := fun y _ =>
    ((h₂ (t₀ + h, y)).sub (g₂ (t₀, x₀)).hasFDerivAt).hasFDerivWithinAt
  have hφb : ∀ y ∈ segment ℝ x₀ (x₀ + k), ‖g₂ (t₀ + h, y) - g₂ (t₀, x₀)‖ ≤ ε / 2 := by
    intro y hy
    have hy' : ‖y - x₀‖ ≤ ‖k‖ := by
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
      have : a • x₀ + b • (x₀ + k) - x₀ = b • k := by
        rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul]; abel
      rw [this, norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    have hd : dist (t₀ + h, y) (t₀, x₀) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, add_sub_cancel_left]
      refine max_lt (lt_of_le_of_lt (by rw [Real.norm_eq_abs] at hh; exact hh) hq)
        (lt_of_le_of_lt (hy'.trans hk) hq)
    rw [← dist_eq_norm]; exact (hδ' hd).le
  have hmv := (convex_segment x₀ (x₀ + k)).norm_image_sub_le_of_norm_hasFDerivWithin_le hφd hφb
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [add_sub_cancel_left] at hmv
  have e : g ((t₀, x₀) + (h, k)) - g (t₀, x₀) -
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight g₁ + (g₂ (t₀, x₀)).comp
        (ContinuousLinearMap.snd ℝ ℝ E)) (h, k) =
      (φ (x₀ + k) - φ x₀) + (g (t₀ + h, x₀) - g (t₀, x₀) - h • g₁) := by
    simp only [hφ, Prod.mk_add_mk, add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_snd', Function.comp_apply, map_add]
    abel
  rw [e]
  calc _ ≤ ‖φ (x₀ + k) - φ x₀‖ + ‖g (t₀ + h, x₀) - g (t₀, x₀) - h • g₁‖ := norm_add_le _ _
    _ ≤ ε / 2 * ‖k‖ + ε / 2 * ‖h‖ := add_le_add hmv hq'
    _ ≤ ε / 2 * ‖(h, k)‖ + ε / 2 * ‖(h, k)‖ := by gcongr
    _ = ε * ‖(h, k)‖ := by ring

end Partials

section StartTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E → E}

/-- Derivative of the flow in its initial time, at the initial time: `∂_r flow r z t₀ |_{r=t₀}
= -f t₀ z`. -/
theorem IsLipField.hasDerivAt_flow_start_self (hf : IsLipField f) (t₀ : ℝ) (z : E) :
    HasDerivAt (fun r => hf.flow r z t₀) (-(f t₀ z)) t₀ := by
  rw [hasDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  have hc : ContinuousAt (fun p : ℝ × ℝ => f p.2 (hf.flow p.1 z p.2)) (t₀, t₀) :=
    (hf.continuous.comp (continuous_snd.prodMk (hf.continuous_flow_uncurry₃.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))))).continuousAt
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hc ε hε
  filter_upwards [ball_mem_nhds t₀ hδ] with r hr
  rw [mem_ball, Real.dist_eq] at hr
  set b := f t₀ z
  set g : ℝ → E := fun σ => hf.flow r z σ - σ • b with hg
  have hgd : ∀ σ ∈ uIcc t₀ r, HasDerivWithinAt g (f σ (hf.flow r z σ) - b) (uIcc t₀ r) σ :=
    fun σ _ => ((hf.hasDerivAt_flow r z σ).sub
      (by simpa using (hasDerivAt_id σ).smul_const b)).hasDerivWithinAt
  have hgb : ∀ σ ∈ uIcc t₀ r, ‖f σ (hf.flow r z σ) - b‖ ≤ ε := by
    intro σ hσ
    have hσ' : |σ - t₀| ≤ |r - t₀| := by
      rcases le_total t₀ r with h | h
      · rw [uIcc_of_le h] at hσ
        rw [abs_of_nonneg (by linarith [hσ.1]), abs_of_nonneg (by linarith)]; linarith [hσ.2]
      · rw [uIcc_of_ge h] at hσ
        rw [abs_of_nonpos (by linarith [hσ.2]), abs_of_nonpos (by linarith)]; linarith [hσ.1]
    have hd : dist (r, σ) (t₀, t₀) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt hr (lt_of_le_of_lt hσ' hr)
    have := hδ' hd
    simp only [hf.flow_self] at this
    rw [← dist_eq_norm]; exact this.le
  have hmv := (convex_uIcc t₀ r).norm_image_sub_le_of_norm_hasDerivWithin_le hgd hgb
    left_mem_uIcc right_mem_uIcc
  have e : hf.flow r z t₀ - hf.flow t₀ z t₀ - (r - t₀) • -f t₀ z = -(g r - g t₀) := by
    simp only [hg, hf.flow_self, sub_smul, smul_neg]
    abel
  rw [e, norm_neg]
  rwa [Real.norm_eq_abs] at hmv ⊢

end StartTime

section StartTimeC1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E → E} {Df : ℝ → E → E →L[ℝ] E}

/-- Derivative of the flow in its initial time: `∂_{t₀} flow t₀ z s = -(jac t₀ z s) (f t₀ z)`. -/
theorem IsC1Field.hasDerivAt_flow_start (hf : IsC1Field f Df) (t₀ : ℝ) (z : E) (s : ℝ) :
    HasDerivAt (fun r => hf.lip.flow r z s) (-(hf.jac t₀ z s (f t₀ z))) t₀ := by
  have h1 := hf.lip.hasDerivAt_flow_start_self t₀ z
  have h2 : HasFDerivAt (fun x => hf.lip.flow t₀ x s) (hf.jac t₀ z s)
      (hf.lip.flow t₀ z t₀) := by
    rw [hf.lip.flow_self]; exact hf.hasFDerivAt_flow t₀ z s
  have := HasFDerivAt.comp_hasDerivAt (f := fun r => hf.lip.flow r z t₀) t₀ h2 h1
  have e : ((fun x => hf.lip.flow t₀ x s) ∘ fun r => hf.lip.flow r z t₀) =
      fun r => hf.lip.flow r z s := funext fun r => hf.lip.flow_flow r z t₀ s
  rw [e, map_neg] at this
  exact this

end StartTimeC1

section JacContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E → E} {Df : ℝ → E → E →L[ℝ] E}

namespace IsC1Field

variable (hf : IsC1Field f Df)

theorem continuous_jac_time (t₀ : ℝ) (z : E) : Continuous (hf.jac t₀ z) :=
  IsLipField.continuous_flow _ _ _

include hf in
omit [CompleteSpace E] in
/-- Uniform continuity of `Df` near a compact piece of a continuous curve. -/
theorem exists_delta_deriv {γ : ℝ → E} (hγ : Continuous γ) (a b : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ r ∈ Icc a b, ∀ y, ‖y - γ r‖ < δ → ‖Df r y - Df r (γ r)‖ < η := by
  have hK : IsCompact ((fun s => (s, γ s)) '' Icc a b) :=
    isCompact_Icc.image (continuous_id.prodMk hγ)
  have hU := hK.uniformContinuousAt_of_continuousAt (uncurry Df)
    (fun p _ => hf.continuous_deriv.continuousAt) (Metric.dist_mem_uniformity hη)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_uniformity_dist.1 hU
  refine ⟨δ, hδ, fun r hr y hy => ?_⟩
  have hd : dist (r, γ r) (r, y) < δ := by
    rw [Prod.dist_eq, dist_self, dist_comm, dist_eq_norm]
    exact max_lt hδ hy
  have hmem := hδ' hd ⟨r, hr, rfl⟩
  simp only [mem_ofPred_eq, uncurry_apply_pair] at hmem
  rw [← dist_eq_norm, dist_comm]; exact hmem

/-- Continuity of the Jacobian in the base point and the final time, at a fixed initial time. -/
theorem continuousAt_jac_base (t₀ : ℝ) (z : E) (s₀ : ℝ) :
    ContinuousAt (fun q : E × ℝ => hf.jac t₀ q.1 q.2) (z, s₀) := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set T := |s₀ - t₀| + 1 with hT
  have hT0 : 0 < T := by positivity
  set a := t₀ - T
  set b := t₀ + T
  have ht₀ : t₀ ∈ Icc a b := ⟨by linarith, by linarith⟩
  have habs : ∀ r ∈ Icc a b, |r - t₀| ≤ T := fun r hr => by
    rw [abs_le]; constructor <;> linarith [hr.1, hr.2]
  set γ := hf.lip.flow t₀ z
  set Jz := hf.jac t₀ z
  obtain ⟨K, hK⟩ := hf.lip.exists_lipschitz_Icc a b
  set C := Real.exp (K * T) with hC
  have hCpos : 0 < C := Real.exp_pos _
  obtain ⟨M₀', hM₀'⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (hf.continuous_deriv_flow t₀ z).continuousOn
  set M₀ := max M₀' 0
  obtain ⟨N', hN'⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (hf.continuous_jac_time t₀ z).continuousOn
  set N := max N' 0
  set G := N * T * Real.exp ((M₀ + 1) * T) with hG
  have hG0 : 0 ≤ G := by positivity
  set η := min 1 (ε / (2 * (G + 1))) with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨δη, hδη, hδη'⟩ := hf.exists_delta_deriv (hf.lip.continuous_flow t₀ z) a b hηpos
  obtain ⟨δs, hδs, hδs'⟩ := Metric.continuousAt_iff.1 (hf.continuous_jac_time t₀ z).continuousAt
    (ε / 2) (by positivity)
  refine ⟨min (min δs 1) (δη / C), by positivity, fun {q} hq => ?_⟩
  obtain ⟨w, s⟩ := q
  rw [Prod.dist_eq, dist_eq_norm, Real.dist_eq] at hq
  have hw : ‖w - z‖ < δη / C := (le_max_left _ _).trans_lt (hq.trans_le (min_le_right _ _))
  have hs1 : |s - s₀| < δs :=
    (le_max_right _ _).trans_lt (hq.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hs2 : |s - s₀| < 1 :=
    (le_max_right _ _).trans_lt (hq.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hsI : s ∈ Icc a b := by
    have := abs_sub_abs_le_abs_sub (s - t₀) (s₀ - t₀)
    have h3 : |s - t₀| < T := by
      have : |s - t₀| ≤ |s - s₀| + |s₀ - t₀| := by
        calc |s - t₀| = |(s - s₀) + (s₀ - t₀)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      linarith
    rw [abs_lt] at h3; constructor <;> linarith [h3.1, h3.2]
  -- the two flows stay `δη`-close on `[a, b]`
  have hclose : ∀ r ∈ Icc a b, ‖hf.lip.flow t₀ w r - γ r‖ < δη := by
    intro r hr
    have huIcc : uIcc t₀ r ⊆ Icc a b := uIcc_subset_Icc ht₀ hr
    have := hf.lip.dist_flow_le (fun r' hr' => hK r' (huIcc hr')) w z (t := r)
    rw [dist_eq_norm, dist_eq_norm] at this
    calc _ ≤ ‖w - z‖ * Real.exp (K * |r - t₀|) := this
      _ ≤ ‖w - z‖ * C := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (habs r hr) K.2)) (norm_nonneg _)
      _ < δη / C * C := mul_lt_mul_of_pos_right hw hCpos
      _ = δη := div_mul_cancel₀ _ hCpos.ne'
  have hAdiff : ∀ r ∈ Icc a b, ‖Df r (hf.lip.flow t₀ w r) - Df r (γ r)‖ < η :=
    fun r hr => hδη' r hr _ (hclose r hr)
  have hAw : ∀ r ∈ Icc a b, ‖Df r (hf.lip.flow t₀ w r)‖ ≤ M₀ + 1 := by
    intro r hr
    have h1 : ‖Df r (γ r)‖ ≤ M₀ := (hM₀' r hr).trans (le_max_left _ _)
    have h2 := norm_le_insert' (Df r (hf.lip.flow t₀ w r)) (Df r (γ r))
    have h3 := hAdiff r hr
    have h4 : η ≤ 1 := min_le_left _ _
    linarith
  -- Grönwall for `W = J_w - J_z`
  have hgr := norm_le_gronwallBound_Icc (γ := fun r => hf.jac t₀ w r - Jz r)
    (γ' := fun r => (Df r (hf.lip.flow t₀ w r)).comp (hf.jac t₀ w r) -
      (Df r (γ r)).comp (Jz r))
    (δ := 0) (K := M₀ + 1) (ε := η * N) ht₀
    (fun r _ => ((hf.hasDerivAt_jac t₀ w r).sub (hf.hasDerivAt_jac t₀ z r)).hasDerivWithinAt)
    (by simp [Jz])
    (fun r hr => by
      have e : (Df r (hf.lip.flow t₀ w r)).comp (hf.jac t₀ w r) - (Df r (γ r)).comp (Jz r) =
          (Df r (hf.lip.flow t₀ w r)).comp (hf.jac t₀ w r - Jz r) +
            (Df r (hf.lip.flow t₀ w r) - Df r (γ r)).comp (Jz r) := by
        rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]; abel
      rw [e]
      have hJ : ‖Jz r‖ ≤ N := (hN' r hr).trans (le_max_left _ _)
      calc _ ≤ ‖(Df r (hf.lip.flow t₀ w r)).comp (hf.jac t₀ w r - Jz r)‖ +
            ‖(Df r (hf.lip.flow t₀ w r) - Df r (γ r)).comp (Jz r)‖ := norm_add_le _ _
        _ ≤ (M₀ + 1) * ‖hf.jac t₀ w r - Jz r‖ + η * N := by
          gcongr
          · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_right (hAw r hr) (norm_nonneg _))
          · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul (hAdiff r hr).le hJ (norm_nonneg _) hηpos.le)) s hsI
  have hb := gronwallBound_le_mul_exp (δ := 0) (x := |s - t₀|) (mul_nonneg hηpos.le
    (le_max_right _ _ : (0 : ℝ) ≤ N)) (by positivity : (0 : ℝ) ≤ M₀ + 1)
  have hW : ‖hf.jac t₀ w s - Jz s‖ ≤ η * G := by
    refine hgr.trans (hb.trans ?_)
    rw [zero_add, hG]
    have h1 := habs s hsI
    have h2 : Real.exp ((M₀ + 1) * |s - t₀|) ≤ Real.exp ((M₀ + 1) * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 (by positivity))
    have h3 : 0 ≤ η * N := mul_nonneg hηpos.le (le_max_right _ _)
    calc η * N * |s - t₀| * Real.exp ((M₀ + 1) * |s - t₀|)
        ≤ η * N * T * Real.exp ((M₀ + 1) * T) := by gcongr
      _ = η * (N * T * Real.exp ((M₀ + 1) * T)) := by ring
  have hηG : η * G < ε / 2 := by
    have h1 : η ≤ ε / (2 * (G + 1)) := min_le_right _ _
    calc η * G ≤ ε / (2 * (G + 1)) * G := mul_le_mul_of_nonneg_right h1 hG0
      _ < ε / 2 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
  have hJs : ‖Jz s - Jz s₀‖ < ε / 2 := by
    have := hδs' (show dist s s₀ < δs by rwa [Real.dist_eq])
    rwa [dist_eq_norm] at this
  rw [dist_eq_norm]
  calc ‖hf.jac t₀ w s - hf.jac t₀ z s₀‖ ≤ ‖hf.jac t₀ w s - Jz s‖ + ‖Jz s - Jz s₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (hW.trans hηG.le) hJs
    _ = ε := by ring

/-- Continuity of the Jacobian at the identity when the initial time moves. -/
theorem continuousAt_jac_start (t₀ : ℝ) (z : E) :
    ContinuousAt (fun p : ℝ × E => hf.jac p.1 p.2 t₀) (t₀, z) := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hc : ContinuousAt (fun q : (ℝ × E) × ℝ => Df q.2 (hf.lip.flow q.1.1 q.1.2 q.2))
      ((t₀, z), t₀) :=
    (hf.continuous_deriv.comp (continuous_snd.prodMk (hf.lip.continuous_flow_uncurry₃.comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))))).continuousAt
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.continuousAt_iff.1 hc 1 one_pos
  set M := ‖Df t₀ z‖ + 1 with hM
  have hM0 : 0 < M := by positivity
  set δ := min (min δ₁ 1) (ε / (2 * (M * Real.exp M + 1))) with hδ
  refine ⟨δ, by positivity, fun {p} hp => ?_⟩
  obtain ⟨t₁, w⟩ := p
  have hp1 : |t₁ - t₀| ≤ dist (t₁, w) (t₀, z) := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
  set a := min t₁ t₀
  set b := max t₁ t₀
  have ht₁ : t₁ ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht₀ : t₀ ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  have habs : ∀ r ∈ Icc a b, |r - t₁| ≤ |t₀ - t₁| := fun r hr => by
    rcases le_total t₁ t₀ with h | h
    · have ha : a = t₁ := min_eq_left h
      have hb : b = t₀ := max_eq_right h
      rw [ha, hb] at hr
      rw [abs_of_nonneg (by linarith [hr.1]), abs_of_nonneg (by linarith)]; linarith [hr.2]
    · have ha : a = t₀ := min_eq_right h
      have hb : b = t₁ := max_eq_left h
      rw [ha, hb] at hr
      rw [abs_of_nonpos (by linarith [hr.2]), abs_of_nonpos (by linarith)]; linarith [hr.1]
  have hA : ∀ r ∈ Icc a b, ‖Df r (hf.lip.flow t₁ w r)‖ ≤ M := by
    intro r hr
    have hr' : |r - t₀| ≤ |t₁ - t₀| := by
      have := habs r hr
      rcases le_total t₁ t₀ with h | h
      · have : r ∈ Icc t₁ t₀ := by
          rwa [show a = t₁ from min_eq_left h, show b = t₀ from max_eq_right h] at hr
        rw [abs_of_nonpos (by linarith [this.2]), abs_of_nonpos (by linarith)]
        linarith [this.1]
      · have : r ∈ Icc t₀ t₁ := by
          rwa [show a = t₀ from min_eq_right h, show b = t₁ from max_eq_left h] at hr
        rw [abs_of_nonneg (by linarith [this.1]), abs_of_nonneg (by linarith)]
        linarith [this.2]
    have hd : dist ((t₁, w), r) ((t₀, z), t₀) < δ₁ := by
      rw [Prod.dist_eq, Real.dist_eq]
      refine max_lt (hp.trans_le ((min_le_left _ _).trans (min_le_left _ _))) ?_
      exact lt_of_le_of_lt (hr'.trans hp1) (hp.trans_le ((min_le_left _ _).trans
        (min_le_left _ _)))
    have := hδ₁' hd
    simp only [hf.lip.flow_self] at this
    rw [dist_eq_norm] at this
    have h2 := norm_le_insert' (Df r (hf.lip.flow t₁ w r)) (Df t₀ z)
    linarith
  have hgr := norm_le_gronwallBound_Icc
    (γ := fun r => hf.jac t₁ w r - ContinuousLinearMap.id ℝ E)
    (γ' := fun r => (Df r (hf.lip.flow t₁ w r)).comp (hf.jac t₁ w r))
    (δ := 0) (K := M) (ε := M) ht₁
    (fun r _ => ((hf.hasDerivAt_jac t₁ w r).sub_const _).hasDerivWithinAt)
    (by simp)
    (fun r hr => by
      have e : (Df r (hf.lip.flow t₁ w r)).comp (hf.jac t₁ w r) =
          (Df r (hf.lip.flow t₁ w r)).comp (hf.jac t₁ w r - ContinuousLinearMap.id ℝ E) +
            Df r (hf.lip.flow t₁ w r) := by
        rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id]; abel
      rw [e]
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ M * ‖hf.jac t₁ w r - ContinuousLinearMap.id ℝ E‖ + M := by
          gcongr
          · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_right (hA r hr) (norm_nonneg _))
          · exact hA r hr) t₀ ht₀
  have hb := gronwallBound_le_mul_exp (δ := 0) (x := |t₀ - t₁|) hM0.le hM0.le
  have hdl : |t₀ - t₁| < δ := by rw [abs_sub_comm]; exact hp1.trans_lt hp
  have hd1 : |t₀ - t₁| ≤ 1 := hdl.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hd2 : |t₀ - t₁| < ε / (2 * (M * Real.exp M + 1)) := hdl.trans_le (min_le_right _ _)
  simp only [hf.jac_self]
  rw [dist_eq_norm]
  calc ‖hf.jac t₁ w t₀ - ContinuousLinearMap.id ℝ E‖
      ≤ (0 + M * |t₀ - t₁|) * Real.exp (M * |t₀ - t₁|) := hgr.trans hb
    _ ≤ M * |t₀ - t₁| * Real.exp M := by
        rw [zero_add]
        gcongr
        calc M * |t₀ - t₁| ≤ M * 1 := mul_le_mul_of_nonneg_left hd1 hM0.le
          _ = M := mul_one M
    _ = (M * Real.exp M) * |t₀ - t₁| := by ring
    _ ≤ (M * Real.exp M + 1) * (ε / (2 * (M * Real.exp M + 1))) := by
        gcongr; linarith
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-- **Joint continuity of the Jacobian** of the flow in `(t₀, z, s)`. -/
theorem continuous_jac : Continuous fun p : ℝ × E × ℝ => hf.jac p.1 p.2.1 p.2.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, z, s⟩
  have e : (fun p : ℝ × E × ℝ => hf.jac p.1 p.2.1 p.2.2) = fun p =>
      (hf.jac a (hf.lip.flow p.1 p.2.1 a) p.2.2).comp (hf.jac p.1 p.2.1 a) :=
    funext fun p => hf.jac_cocycle p.1 p.2.1 a p.2.2
  rw [e]
  refine ContinuousAt.clm_comp ?_ ?_
  · refine ContinuousAt.comp_of_eq (g := fun q : E × ℝ => hf.jac a q.1 q.2) (y := (z, s))
      (f := fun p : ℝ × E × ℝ => (hf.lip.flow p.1 p.2.1 a, p.2.2)) ?_ ?_ ?_
    · have := hf.continuousAt_jac_base a z s
      simpa [hf.lip.flow_self] using this
    · exact ((hf.lip.continuous_flow_uncurry₃.comp (continuous_fst.prodMk
        (continuous_snd.fst.prodMk continuous_const))).prodMk continuous_snd.snd).continuousAt
    · simp
  · exact ContinuousAt.comp (g := fun p : ℝ × E => hf.jac p.1 p.2 a)
      (f := fun p : ℝ × E × ℝ => (p.1, p.2.1)) (hf.continuousAt_jac_start a z)
      (continuous_fst.prodMk continuous_snd.fst).continuousAt

end IsC1Field

end JacContinuity

section Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E → E} {Df : ℝ → E → E →L[ℝ] E}

namespace IsC1Field

variable (hf : IsC1Field f Df)

/-- The Fréchet derivative of `(t, z) ↦ flow t z s`. -/
noncomputable def flowDeriv (s : ℝ) (p : ℝ × E) : ℝ × E →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ E).smulRight (-(hf.jac p.1 p.2 s (f p.1 p.2))) +
    (hf.jac p.1 p.2 s).comp (ContinuousLinearMap.snd ℝ ℝ E)

theorem hasFDerivAt_flow_joint (s : ℝ) (p : ℝ × E) :
    HasFDerivAt (fun q : ℝ × E => hf.lip.flow q.1 q.2 s) (hf.flowDeriv s p) p := by
  have hc : ContinuousAt (fun q : ℝ × E => hf.jac q.1 q.2 s) p :=
    (hf.continuous_jac.comp (continuous_fst.prodMk
      (continuous_snd.prodMk continuous_const))).continuousAt
  exact hasFDerivAt_of_partials (g := fun q : ℝ × E => hf.lip.flow q.1 q.2 s)
    (g₂ := fun q => hf.jac q.1 q.2 s) (hf.hasDerivAt_flow_start p.1 p.2 s)
    (fun q => hf.hasFDerivAt_flow q.1 q.2 s) hc

theorem continuous_flowDeriv (s : ℝ) : Continuous (hf.flowDeriv s) := by
  have hJ : Continuous fun p : ℝ × E => hf.jac p.1 p.2 s :=
    hf.continuous_jac.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hv : Continuous fun p : ℝ × E => -(hf.jac p.1 p.2 s (f p.1 p.2)) :=
    (hJ.clm_apply hf.lip.continuous).neg
  have h1 : Continuous fun p : ℝ × E =>
      (ContinuousLinearMap.fst ℝ ℝ E).smulRight (-(hf.jac p.1 p.2 s (f p.1 p.2))) :=
    ((ContinuousLinearMap.smulRightL ℝ (ℝ × E) E) (ContinuousLinearMap.fst ℝ ℝ E)).continuous.comp hv
  exact h1.add (hJ.clm_comp continuous_const)

/-- **Joint `C¹` regularity of the flow** `(t, z) ↦ flow t z s`. -/
theorem contDiff_flow_joint (s : ℝ) :
    ContDiff ℝ 1 (fun q : ℝ × E => hf.lip.flow q.1 q.2 s) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun p => (hf.hasFDerivAt_flow_joint s p).differentiableAt, ?_⟩
  have : fderiv ℝ (fun q : ℝ × E => hf.lip.flow q.1 q.2 s) = hf.flowDeriv s :=
    funext fun p => (hf.hasFDerivAt_flow_joint s p).fderiv
  rw [this]; exact hf.continuous_flowDeriv s

theorem flowDeriv_apply_field (s : ℝ) (p : ℝ × E) : hf.flowDeriv s p (1, f p.1 p.2) = 0 := by
  simp [flowDeriv]

/-- **The linear transport solution operator.** For a `C¹` datum `f₀`, `u(t, z) = f₀(flow t z 0)`
is `C¹` on `ℝ × E`, equals `f₀` at `t = 0`, and solves `∂ₜu + f·∇u = 0` everywhere. -/
theorem transport_solution {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f₀ : E → G}
    (h0 : ContDiff ℝ 1 f₀) :
    ContDiff ℝ 1 (fun q : ℝ × E => f₀ (hf.lip.flow q.1 q.2 0)) ∧
      (∀ z, f₀ (hf.lip.flow 0 z 0) = f₀ z) ∧
      ∀ p : ℝ × E, fderiv ℝ (fun q : ℝ × E => f₀ (hf.lip.flow q.1 q.2 0)) p
        (1, f p.1 p.2) = 0 := by
  refine ⟨h0.comp (hf.contDiff_flow_joint 0), fun z => by rw [hf.lip.flow_self], fun p => ?_⟩
  have hd : HasFDerivAt (fun q : ℝ × E => f₀ (hf.lip.flow q.1 q.2 0))
      ((fderiv ℝ f₀ (hf.lip.flow p.1 p.2 0)).comp (hf.flowDeriv 0 p)) p :=
    ((h0.differentiable one_ne_zero) (hf.lip.flow p.1 p.2 0)).hasFDerivAt.comp p
      (hf.hasFDerivAt_flow_joint 0 p)
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, flowDeriv_apply_field, map_zero]

end IsC1Field

end Transport

end TerminalFieldCoulomb.Glassey
