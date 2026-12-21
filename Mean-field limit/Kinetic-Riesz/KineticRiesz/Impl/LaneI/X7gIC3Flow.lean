module

public import KineticRiesz.Impl.LaneH.GavgPush
public import KineticRiesz.Impl.LaneD.TimeCont
public import KineticRiesz.Impl.LaneD.SpatialDecay
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# X7g IC.3b, facts about a smooth solution with its characteristic flow

Uniform support radius and sup bound of `f_t` (`0 ≤ t ≤ b`), nonnegativity of `f_t`, the push-forward formula
`∫ f_t H = ∫ f₀ (H ∘ Φ_t)`, and continuity of `f` and of the field in `(t, ·)`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC3Flow

open Set MeasureTheory KineticRiesz

variable {d : ℕ}

theorem flow_facts {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {f₀ : Phase d → ℝ}
    (hf0 : ∀ z, 0 ≤ f₀ z) (hc₀ : HasCompactSupport f₀) {b : ℝ} (hb : 0 < b)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) :
    ∃ R C : ℝ, 0 ≤ R ∧ 0 ≤ C ∧
      (∀ u ∈ Icc (0 : ℝ) b, ∀ w, 0 ≤ f u w) ∧
      (∀ u ∈ Icc (0 : ℝ) b, ∀ w, f u w ≠ 0 → ‖w‖ ≤ R) ∧
      (∀ u ∈ Icc (0 : ℝ) b, ∀ w, f u w ≤ C) ∧
      (∀ u ∈ Icc (0 : ℝ) b, ∀ H : Phase d → ℝ,
        ∫ w, f u w * H w = ∫ z, f₀ z * H (Φ u z)) := by
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  obtain ⟨Y, Yi, hYc, hYic, hinv, hconst, hΦY, hmp⟩ :=
    KineticRiesz.Impl.LaneH.charFlow_eq_flow_mp hs hb le_rfl hb.le hf hΦ
  have hf0c : Continuous f₀ := by
    have h0 := (KineticRiesz.Impl.LaneD.SpatialDecay.contDiff_slice
      (show (0 : ℝ) ∈ Icc (0 : ℝ) b from ⟨le_rfl, hb.le⟩) hf'.smooth).continuous
    rwa [hf'.initial] at h0
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, ∀ p ∈ Icc (0 : ℝ) b ×ˢ tsupport f₀, ‖Y p.1 p.2‖ ≤ R₀ :=
    (isCompact_Icc.prod hc₀).exists_bound_of_continuousOn hYc.continuousOn
  obtain ⟨C₀, hC₀⟩ := hf0c.bounded_above_of_compact_support hc₀
  have key : ∀ u ∈ Icc (0 : ℝ) b, ∀ w, f u w = f₀ (Yi u w) := fun u hu w => by
    have h := hconst u hu (Yi u w)
    rwa [(hinv u).2 w] at h
  refine ⟨max R₀ 0, max C₀ 0, le_max_right _ _, le_max_right _ _, ?_, ?_, ?_, ?_⟩
  · intro u hu w
    rw [key u hu w]
    exact hf0 _
  · intro u hu w hw
    rw [key u hu w] at hw
    have hz : Yi u w ∈ tsupport f₀ := subset_tsupport _ hw
    have := hR₀ (u, Yi u w) ⟨hu, hz⟩
    simp only [(hinv u).2 w] at this
    exact this.trans (le_max_left _ _)
  · intro u hu w
    rw [key u hu w]
    exact ((le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hC₀ _)).trans (le_max_left _ _)
  · intro u hu H
    obtain ⟨e, he⟩ : ∃ e : Phase d ≃ₜ Phase d, ∀ z, e z = Y u z :=
      ⟨{ toFun := Y u
         invFun := Yi u
         left_inv := (hinv u).1
         right_inv := (hinv u).2
         continuous_toFun := hYc.comp (continuous_const.prodMk continuous_id)
         continuous_invFun := hYic.comp (continuous_const.prodMk continuous_id) }, fun _ => rfl⟩
    have hmpe : MeasurePreserving e volume volume := by
      have : (e : Phase d → Phase d) = Y u := funext he
      rw [this]
      exact hmp u
    have h1 := hmpe.integral_comp e.measurableEmbedding (fun w => f u w * H w)
    rw [← h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [he, hconst u hu z, hΦY u hu z]

theorem continuous_ext_f {s : ℝ} {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f) :
    Continuous fun p : ℝ × Phase d => f (projIcc 0 b hb.le p.1 : ℝ) p.2 := by
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  have hm : Continuous fun p : ℝ × Phase d => (((projIcc 0 b hb.le p.1 : Icc (0 : ℝ) b) : ℝ), p.2) :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
  exact hf'.smooth.continuousOn.comp_continuous hm
    (fun p => ⟨(projIcc 0 b hb.le p.1).2, mem_univ _⟩)

theorem continuous_ext_field {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {f₀ : Phase d → ℝ}
    {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f) :
    Continuous fun p : ℝ × Pos d =>
      rieszFieldSmooth s (f (projIcc 0 b hb.le p.1 : ℝ)) p.2 := by
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  have h := KineticRiesz.Impl.LaneD.TimeCont.continuous_iteratedFDeriv_rieszFieldSmooth_projIcc
    hs hb hf'.smooth hf'.decay 0
  have h2 := (continuous_eval_const (fun _ : Fin 0 => (0 : Pos d))).comp h
  refine h2.congr fun p => ?_
  rw [Function.comp_apply, iteratedFDeriv_zero_apply]

end KineticRiesz.Impl.LaneI.X7gIC3Flow
