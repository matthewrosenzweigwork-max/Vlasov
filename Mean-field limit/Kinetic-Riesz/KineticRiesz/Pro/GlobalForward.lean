module

public import KineticRiesz.Pro.Global
public import KineticRiesz.Pro.GlobalDecay
public import KineticRiesz.Impl.LaneA.LemLocal

/-! # From conformal estimates to original coordinates on forward intervals

The constants are chosen before the coupling and the time horizon. For
the singleton interval the datum is read from a local solution of positive
duration. No continuation hypothesis is used here.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.Packet

open Set Metric KineticRiesz
open KineticRiesz.Impl.LaneN.Packet (CkB)
open scoped ContDiff

variable {d : ℕ}

/-- Output needed from the conformal argument at one datum. -/
@[expose] def ConformalBounds (s : ℝ) (g : Phase d → ℝ) : Prop :=
  ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ (m : ℕ) (δ M K R : ℝ), 8 ≤ m ∧ δ ≤ s ∧
    ∀ κ ∈ Ioo 0 κ₀, ∀ T : ℝ, 0 < T → ∀ f, IsSmoothRieszSol s κ g 0 T f →
      ∀ t ∈ Icc 0 T,
        CkB m (M * (1 + t) ^ δ) (spatialDensity (scaleDatum ((1 + t)⁻¹) (f t))) ∧
        CkB (m - 2) K (spatialDensity (scaleDatum ((1 + t)⁻¹) (f t))) ∧
        tsupport (spatialDensity (scaleDatum ((1 + t)⁻¹) (f t))) ⊆ closedBall 0 R

/-- Forward rates and the six field derivatives in the continuation criterion. -/
theorem forward_estimates {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {g : Phase d → ℝ} (hg : IsProbDensity g) (hgs : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hconf : ConformalBounds s g) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ C : ℝ, ∀ κ ∈ Ioo 0 κ₀,
      ∀ T : ℝ, 0 ≤ T → ∀ f, IsSmoothRieszSol s κ g 0 T f →
        ∀ t ∈ Icc 0 T,
          (∀ x, |spatialDensity (f t) x| ≤ C * (1 + t)^(-(d : ℝ))) ∧
          (∀ x, ‖rieszFieldSmooth s (f t) x‖ ≤ C * (1 + t)^(-(1 + s))) ∧
          (∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ C) := by
  obtain ⟨κ₀, hκ₀, m, δ, M, K, R, hm, hδ, hconf'⟩ := hconf
  obtain ⟨D, hD, hfield⟩ := field_bound_after_dilation (d := d) hs (le_max_right R 0)
  let C := max (max K (D * K)) (D * |M|)
  have hc : K ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hdc : D * K ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨κ₀, hκ₀, C, ?_⟩
  intro κ hκ T hT f hf t ht
  have hp := RemStab.perturbed_of_smooth hf
  have hft := hp.smooth_space t ht
  let A := 1 + t
  have hA : 1 ≤ A := le_add_of_nonneg_right ht.1
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  let q := scaleDatum A⁻¹ (f t)
  have he : scaleDatum A q = f t := by
    simpa only [inv_inv] using scaleDatum_inv (inv_pos.mpr hA0) (f t)
  have hbounds : CkB m (M * A ^ δ) (spatialDensity q) ∧
      CkB (m - 2) K (spatialDensity q) ∧ tsupport (spatialDensity q) ⊆ closedBall 0 R := by
    rcases hT.eq_or_lt with hT0 | hT'
    · have ht0 : t = 0 := le_antisymm (ht.2.trans hT0.ge) ht.1
      obtain ⟨τ, hτ, F, hF, -⟩ :=
        ((KineticRiesz.Impl.LaneA.lem_local s hs g hg (Or.inl ⟨hgs, hgc⟩)).1 κ).1
      have hF' := G4b.IsSmoothRieszSol.restrict hF (neg_nonpos.mpr hτ.le) le_rfl
      have hx := hconf' κ hκ τ hτ F hF' 0 ⟨le_rfl, hτ.le⟩
      have hF0 := (RemStab.perturbed_of_smooth hF).initial
      dsimp only [q, A]
      rw [ht0, hp.initial]
      rwa [hF0] at hx
    · exact hconf' κ hκ T hT' f hf t ht
  obtain ⟨hhi, hlo, hsup⟩ := hbounds
  have hq : ContDiff ℝ ∞ q := contDiff_scaleDatum _ hft
  have hdec : ∀ k L : ℕ, ∃ C' : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k q z‖ ≤ C' := by
    intro k L
    obtain ⟨C', hC'⟩ := hp.decay k L
    exact ⟨_, fun z => decay_scaleDatum (inv_pos.mpr hA0) hft (k := k) (L := L) (C := C')
      (hC' t ht) z k le_rfl⟩
  have hF := hfield q hq hdec (hsup.trans (closedBall_subset_closedBall (le_max_left _ _))) A hA
  rw [← he]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hx := hlo.2 0 (Nat.zero_le _) (A⁻¹ • x)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hx
    change |spatialDensity (scaleDatum A q) x| ≤ C * A ^ (-(d : ℝ))
    rw [spatialDensity_scaleDatum, abs_mul, abs_of_pos (by positivity : 0 < (A ^ d)⁻¹),
      Real.rpow_neg hA0.le, Real.rpow_natCast, mul_comm]
    exact mul_le_mul_of_nonneg_right (hx.trans hc) (by positivity)
  · intro x
    have hx := hF 0 K (hlo.2 1 (by omega)) x
    rw [norm_iteratedFDeriv_zero] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right hdc (Real.rpow_nonneg hA0.le _))
  · intro j hj x
    have hw : A ^ δ * A ^ (-(1 + s)) ≤ 1 := by
      rw [← Real.rpow_add hA0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hA (by linarith)
    refine (hF j (M * A ^ δ) (hhi.2 _ (by omega)) x).trans ?_
    rw [← mul_assoc D M, mul_assoc (D * M)]
    refine le_trans ?_ (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) hD)
      (by positivity : 0 ≤ A ^ δ * A ^ (-(1 + s)))).trans
        (mul_le_of_le_one_right (by positivity) hw)

#print axioms forward_estimates

end KineticRiesz.Impl.LaneH.Packet
