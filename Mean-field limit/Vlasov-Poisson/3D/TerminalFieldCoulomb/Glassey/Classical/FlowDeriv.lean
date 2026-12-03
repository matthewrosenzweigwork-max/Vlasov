import Mathlib
import TerminalFieldCoulomb.Glassey.Classical.Flow

/-!
# Differentiability of the flow in the initial point

Glassey §4.2.2, the variational equations (4.8)–(4.9) (supporting estimate `g_char_measure`).

For a `C¹` field (`IsC1Field f Df`: an `IsLipField` with jointly continuous spatial derivative
`Df`), the flow map `x ↦ flow t₀ x t` is Fréchet differentiable, and its derivative `jac t₀ x t`
solves the variational equation `J' = Df t (flow t₀ x t) ∘ J`, `J t₀ = id`. We also prove the
cocycle identity for `jac`.
-/

namespace TerminalFieldCoulomb.Glassey

open Set Filter Topology Metric Function Asymptotics
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear field `J ↦ A t ∘ J` on `E →L[ℝ] E`. -/
def linField (A : ℝ → E →L[ℝ] E) : ℝ → (E →L[ℝ] E) → (E →L[ℝ] E) := fun t J => (A t).comp J

theorem isLipField_linField {A : ℝ → E →L[ℝ] E} (hA : Continuous A) :
    IsLipField (linField A) := by
  refine ⟨?_, fun T => ?_⟩
  · show Continuous fun p : ℝ × (E →L[ℝ] E) => (A p.1).comp p.2
    exact (hA.comp continuous_fst).clm_comp continuous_snd
  · obtain ⟨M, hM⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
      hA.continuousOn
    refine ⟨Real.toNNReal M, fun t ht => LipschitzWith.of_dist_le_mul fun J J' => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    simp only [linField, ← ContinuousLinearMap.comp_sub]
    calc ‖(A t).comp (J - J')‖ ≤ ‖A t‖ * ‖J - J'‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ Real.toNNReal M * ‖J - J'‖ := by
          gcongr; exact (hM t ht).trans (Real.le_coe_toNNReal M)

/-- A `C¹` time-dependent vector field: an `IsLipField` whose spatial Fréchet derivative `Df`
exists everywhere and is jointly continuous. -/
structure IsC1Field (f : ℝ → E → E) (Df : ℝ → E → E →L[ℝ] E) : Prop where
  lip : IsLipField f
  hasFDerivAt : ∀ t x, HasFDerivAt (f t) (Df t x) x
  continuous_deriv : Continuous (uncurry Df)

variable [CompleteSpace E] {f : ℝ → E → E} {Df : ℝ → E → E →L[ℝ] E}

namespace IsC1Field

variable (hf : IsC1Field f Df)

theorem continuous_deriv_flow (t₀ : ℝ) (x₀ : E) :
    Continuous fun s => Df s (hf.lip.flow t₀ x₀ s) :=
  hf.continuous_deriv.comp (continuous_id.prodMk (hf.lip.continuous_flow t₀ x₀))

/-- The Jacobian of the flow, defined as the solution of the variational equation (4.9). -/
noncomputable def jac (t₀ : ℝ) (x₀ : E) : ℝ → E →L[ℝ] E :=
  (isLipField_linField (hf.continuous_deriv_flow t₀ x₀)).flow t₀ (ContinuousLinearMap.id ℝ E)

@[simp] theorem jac_self (t₀ : ℝ) (x₀ : E) : hf.jac t₀ x₀ t₀ = ContinuousLinearMap.id ℝ E :=
  IsLipField.flow_self _ _ _

/-- The variational equation (4.9). -/
theorem hasDerivAt_jac (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    HasDerivAt (hf.jac t₀ x₀) ((Df t (hf.lip.flow t₀ x₀ t)).comp (hf.jac t₀ x₀ t)) t :=
  IsLipField.hasDerivAt_flow _ _ _ t

include hf in
omit [CompleteSpace E] in
/-- Uniform first-order Taylor bound of the field along a continuous curve on a compact time
interval. -/
theorem exists_delta_taylor {γ : ℝ → E} (hγ : Continuous γ) (a b : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ s ∈ Icc a b, ∀ y, ‖y - γ s‖ < δ →
      ‖f s y - f s (γ s) - Df s (γ s) (y - γ s)‖ ≤ η * ‖y - γ s‖ := by
  have hK : IsCompact ((fun s => (s, γ s)) '' Icc a b) :=
    isCompact_Icc.image (continuous_id.prodMk hγ)
  have hU := hK.uniformContinuousAt_of_continuousAt (uncurry Df)
    (fun p _ => hf.continuous_deriv.continuousAt) (Metric.dist_mem_uniformity hη)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_uniformity_dist.1 hU
  refine ⟨δ, hδ, fun s hs y hy => ?_⟩
  set g : E → E := fun z => f s z - Df s (γ s) z with hg
  have hgd : ∀ z ∈ ball (γ s) δ,
      HasFDerivWithinAt g (Df s z - Df s (γ s)) (ball (γ s) δ) z := fun z _ =>
    ((hf.hasFDerivAt s z).sub (Df s (γ s)).hasFDerivAt).hasFDerivWithinAt
  have hbound : ∀ z ∈ ball (γ s) δ, ‖Df s z - Df s (γ s)‖ ≤ η := by
    intro z hz
    have hd : dist (s, γ s) (s, z) < δ := by
      rw [Prod.dist_eq, dist_self, dist_comm]
      simpa [mem_ball] using hz
    have hmem := hδ' hd ⟨s, hs, rfl⟩
    simp only [mem_ofPred_eq, uncurry_apply_pair] at hmem
    rw [← dist_eq_norm, dist_comm]; exact hmem.le
  have := (convex_ball (γ s) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le hgd hbound
    (mem_ball_self hδ) (mem_ball_iff_norm.2 hy)
  have e : g y - g (γ s) = f s y - f s (γ s) - Df s (γ s) (y - γ s) := by
    simp only [hg, map_sub]; abel
  rwa [e] at this

/-- **Differentiability of the flow in the initial point**, with derivative the solution of the
variational equation. -/
theorem hasFDerivAt_flow (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    HasFDerivAt (fun x => hf.lip.flow t₀ x t) (hf.jac t₀ x₀ t) x₀ := by
  set γ := hf.lip.flow t₀ x₀ with hγdef
  set J := hf.jac t₀ x₀ with hJdef
  set a := min t₀ t
  set b := max t₀ t
  have ht₀ : t₀ ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht : t ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  have habs : ∀ s ∈ Icc a b, |s - t₀| ≤ b - a := by
    intro s hs; rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht₀.1, ht₀.2]
  obtain ⟨K, hK⟩ := hf.lip.exists_lipschitz_Icc a b
  obtain ⟨M', hM'⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (hf.continuous_deriv_flow t₀ x₀).continuousOn
  set M := max M' 0
  have hM : ∀ s ∈ Icc a b, ‖Df s (γ s)‖ ≤ M := fun s hs => (hM' s hs).trans (le_max_left _ _)
  have hM0 : 0 ≤ M := le_max_right _ _
  set T := b - a
  have hT0 : 0 ≤ T := sub_nonneg.2 (ht₀.1.trans ht₀.2)
  set C := Real.exp (K * T) with hC
  have hCpos : 0 < C := Real.exp_pos _
  set G := T * C * Real.exp (M * T) with hG
  have hG0 : 0 ≤ G := by positivity
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set η := c / (G + 1) with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨δ, hδ, hδ'⟩ := hf.exists_delta_taylor (hf.lip.continuous_flow t₀ x₀) a b hηpos
  filter_upwards [ball_mem_nhds (0 : E) (show 0 < δ / C by positivity)] with h hh
  rw [mem_ball_zero_iff] at hh
  set γh := hf.lip.flow t₀ (x₀ + h) with hγh
  have hdist : ∀ s ∈ Icc a b, ‖γh s - γ s‖ ≤ ‖h‖ * C := by
    intro s hs
    have huIcc : uIcc t₀ s ⊆ Icc a b := uIcc_subset_Icc ht₀ hs
    have := hf.lip.dist_flow_le (fun r hr => hK r (huIcc hr)) (x₀ + h) x₀ (t := s)
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at this
    refine this.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left (habs s hs) K.2
  have hJh : ∀ s, HasDerivAt (fun s => J s h) ((Df s (γ s)) (J s h)) s := by
    intro s
    have := (hf.hasDerivAt_jac t₀ x₀ s).clm_apply (hasDerivAt_const s h)
    simpa using this
  have hr := norm_le_gronwallBound_Icc (γ := fun s => γh s - γ s - J s h)
    (γ' := fun s => f s (γh s) - f s (γ s) - (Df s (γ s)) (J s h))
    (δ := 0) (K := M) (ε := η * (‖h‖ * C)) ht₀
    (fun s _ => (((hf.lip.hasDerivAt_flow t₀ (x₀ + h) s).sub
      (hf.lip.hasDerivAt_flow t₀ x₀ s)).sub (hJh s)).hasDerivWithinAt)
    (by simp [γh, γ, J])
    (fun s hs => by
      have e : f s (γh s) - f s (γ s) - (Df s (γ s)) (J s h) =
          (f s (γh s) - f s (γ s) - Df s (γ s) (γh s - γ s)) +
            Df s (γ s) (γh s - γ s - J s h) := by
        simp only [map_sub]; abel
      rw [e]
      have h1 : ‖f s (γh s) - f s (γ s) - Df s (γ s) (γh s - γ s)‖ ≤ η * (‖h‖ * C) := by
        have hlt : ‖γh s - γ s‖ < δ := by
          refine (hdist s hs).trans_lt ?_
          rwa [lt_div_iff₀ hCpos] at hh
        exact (hδ' s hs (γh s) hlt).trans (mul_le_mul_of_nonneg_left (hdist s hs) hηpos.le)
      have h2 : ‖Df s (γ s) (γh s - γ s - J s h)‖ ≤ M * ‖γh s - γ s - J s h‖ :=
        ((Df s (γ s)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM s hs) (norm_nonneg _))
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ η * (‖h‖ * C) + M * ‖γh s - γ s - J s h‖ := add_le_add h1 h2
        _ = M * ‖γh s - γ s - J s h‖ + η * (‖h‖ * C) := by ring) t ht
  have hb := gronwallBound_le_mul_exp (δ := 0) (x := |t - t₀|)
    (mul_nonneg hηpos.le (mul_nonneg (norm_nonneg h) hCpos.le)) hM0
  simp only [zero_add] at hb
  have h3 : η * (‖h‖ * C) * |t - t₀| * Real.exp (M * |t - t₀|) ≤ η * G * ‖h‖ := by
    have h4 : Real.exp (M * |t - t₀|) ≤ Real.exp (M * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (habs t ht) hM0)
    calc η * (‖h‖ * C) * |t - t₀| * Real.exp (M * |t - t₀|)
        ≤ η * (‖h‖ * C) * T * Real.exp (M * T) := by
          gcongr
          · exact habs t ht
      _ = η * G * ‖h‖ := by rw [hG]; ring
  have h5 : η * G ≤ c := by
    rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc ‖γh t - γ t - J t h‖ ≤ η * G * ‖h‖ := hr.trans (hb.trans h3)
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right h5 (norm_nonneg _)

/-- Cocycle identity for the Jacobian of the flow. -/
theorem jac_cocycle (t₀ : ℝ) (x₀ : E) (s t : ℝ) :
    hf.jac t₀ x₀ t = (hf.jac s (hf.lip.flow t₀ x₀ s) t).comp (hf.jac t₀ x₀ s) := by
  set L := isLipField_linField (hf.continuous_deriv_flow t₀ x₀)
  have hc : ∀ r, HasDerivAt (fun r => (hf.jac s (hf.lip.flow t₀ x₀ s) r).comp (hf.jac t₀ x₀ s))
      (linField (fun r => Df r (hf.lip.flow t₀ x₀ r)) r
        ((hf.jac s (hf.lip.flow t₀ x₀ s) r).comp (hf.jac t₀ x₀ s))) r := by
    intro r
    have := (hf.hasDerivAt_jac s (hf.lip.flow t₀ x₀ s) r).clm_comp
      (hasDerivAt_const r (hf.jac t₀ x₀ s))
    rw [hf.lip.flow_flow] at this
    simpa [linField, ContinuousLinearMap.comp_assoc] using this
  have h := L.eq_flow_of_hasDerivAt hc (t₀ := s) (x₀ := hf.jac t₀ x₀ s) (by simp)
  have h2 : L.flow s (hf.jac t₀ x₀ s) = hf.jac t₀ x₀ :=
    funext fun r => L.flow_flow t₀ (ContinuousLinearMap.id ℝ E) s r
  rw [h2] at h
  exact (congrFun h t).symm

end IsC1Field

end TerminalFieldCoulomb.Glassey
