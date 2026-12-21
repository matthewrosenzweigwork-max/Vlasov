module

public import KineticRiesz.Pro.Global
public import KineticRiesz.Impl.LaneH.RemStab.TransportSol

/-! # Uniform finite-window support from a bound on the force

For each point of the support before taking closure, solve the characteristic
through that point, apply constancy along the characteristic, and use the
convex-interval mean value estimate twice. This also covers singleton intervals.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.Packet

open Set Metric KineticRiesz

variable {d : ℕ}

theorem support_of_field_bound {s κ a b R B h : ℝ}
    (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {g : Phase d → ℝ} {f : ℝ → Phase d → ℝ}
    (hR : tsupport g ⊆ closedBall 0 R) (hf : IsSmoothRieszSol s κ g a b f)
    (h₀ : (0 : ℝ) ∈ Icc a b) (ha : -h ≤ a) (hb : b ≤ h)
    (hB : ∀ t ∈ Icc a b, ∀ x, ‖rieszFieldSmooth s (f t) x‖ ≤ B) :
    ∀ t ∈ Icc a b, tsupport (f t) ⊆ closedBall 0
      (max (R + (R + ‖κ‖ * B * h) * h) (R + ‖κ‖ * B * h)) := by
  have hp := RemStab.perturbed_of_smooth hf
  obtain ⟨K, hK, hc⟩ := RemStab.perturbed_phaseField hs hp
    (H := fun _ _ => 0) (KH := 0) (fun _ _ => LipschitzWith.const 0)
    (fun _ => continuousOn_const)
  have hT : ∀ t ∈ Icc a b, ‖t - 0‖ ≤ h := by
    intro t ht
    rw [sub_zero, Real.norm_eq_abs]
    exact abs_le.mpr ⟨ha.trans ht.1, ht.2.trans hb⟩
  intro t ht
  refine closure_minimal (fun z hz => ?_) isClosed_closedBall
  obtain ⟨γ, htz, hγ⟩ := RemStab.exists_sol
    (f := fun u (p : Phase d) => (p.2, κ • rieszFieldSmooth s (f u) p.1 + 0)) hK hc ht z
  have he := RemStab.curve_perturbed_eq hp hγ t ht 0 h₀
  rw [htz, hp.initial] at he
  have hinit : ‖γ 0‖ ≤ R := by
    rw [← dist_zero_right, ← mem_closedBall]
    apply hR
    apply subset_tsupport
    rw [Function.mem_support, ← he]
    exact hz
  have hacc : ∀ u ∈ Icc a b, HasDerivWithinAt (fun r => (γ r).2)
      (κ • rieszFieldSmooth s (f u) (γ u).1) (Icc a b) u := by
    intro u hu
    have hd := (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivWithinAt u (hγ u hu)
    simpa [Function.comp_def] using hd
  have hvel : ∀ u ∈ Icc a b, ‖(γ u).2‖ ≤ R + ‖κ‖ * B * h := by
    intro u hu
    have hbd : ∀ r ∈ Icc a b, ‖κ • rieszFieldSmooth s (f r) (γ r).1‖ ≤ ‖κ‖ * B := by
      intro r hr
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hB r hr _) (norm_nonneg _)
    have hmv := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hacc hbd h₀ hu
    exact (norm_le_insert' _ _).trans (add_le_add ((norm_snd_le _).trans hinit)
      (hmv.trans (mul_le_mul_of_nonneg_left (hT _ hu) ((norm_nonneg _).trans (hbd _ h₀)))))
  have hpos : ∀ u ∈ Icc a b, HasDerivWithinAt (fun r => (γ r).1) (γ u).2 (Icc a b) u :=
    fun u hu => (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivWithinAt u (hγ u hu)
  have hmv := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hpos hvel h₀ ht
  rw [mem_closedBall, dist_zero_right, ← htz, Prod.norm_def]
  refine max_le_max ?_ (hvel _ ht)
  exact (norm_le_insert' _ _).trans (add_le_add ((norm_fst_le _).trans hinit)
    (hmv.trans (mul_le_mul_of_nonneg_left (hT _ ht) ((norm_nonneg _).trans (hvel _ h₀)))))

#print axioms support_of_field_bound

end KineticRiesz.Impl.LaneH.Packet
