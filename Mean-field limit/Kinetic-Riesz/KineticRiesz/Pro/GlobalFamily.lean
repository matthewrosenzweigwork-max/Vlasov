module

public import KineticRiesz.Pro.GlobalForward
public import KineticRiesz.Pro.GlobalSupport
public import KineticRiesz.Impl.LaneD.L4Neg

/-! # One global family for the packet, at a common small-coupling threshold

Apply the forward estimate to the datum and to its velocity reflection.
At negative times the reflected solution has exactly the original spatial
density at the reflected time. For each coupling we get a support radius on
each fixed time interval independently of the choice of the local solution.
The decay constant works simultaneously for all couplings below the common
threshold, as needed for passage to the free limit.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.Packet

open Set Metric KineticRiesz
open KineticRiesz.LaneA.LocalUniq
open scoped ContDiff

variable {d : ℕ}

theorem datum_vflip {g : Phase d → ℝ} (hg : IsProbDensity g)
    (hgs : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    IsProbDensity (fun z => g (vflip z)) ∧ ContDiff ℝ ∞ (fun z => g (vflip z)) ∧
      HasCompactSupport (fun z => g (vflip z)) := by
  refine ⟨⟨fun z => hg.1 _, KineticRiesz.Impl.LaneD.L4Neg.integrable_vflip hg.2.1,
    (KineticRiesz.Impl.LaneD.L4Neg.integral_vflip g).trans hg.2.2⟩,
    hgs.comp (vflip (d := d)).contDiff, ?_⟩
  refine HasCompactSupport.intro (hgc.isCompact.image (vflip (d := d)).continuous) ?_
  intro z hz
  exact image_eq_zero_of_notMem_tsupport (fun h => hz ⟨_, h, vflip_vflip z⟩)

theorem two_sided_estimates {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {g : Phase d → ℝ} (hg : IsProbDensity g) (hgs : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hp : ConformalBounds s g) (hm : ConformalBounds s (fun z => g (vflip z))) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ C : ℝ, ∀ κ ∈ Ioo 0 κ₀,
      ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → ∀ f, IsSmoothRieszSol s κ g a b f →
        ∀ t ∈ Icc a b,
          (∀ x, |spatialDensity (f t) x| ≤ C * (1 + |t|)^(-(d : ℝ))) ∧
          (∀ x, ‖rieszFieldSmooth s (f t) x‖ ≤ C * (1 + |t|)^(-(1 + s))) ∧
          (∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ C) := by
  obtain ⟨hgr, hgrs, hgrc⟩ := datum_vflip hg hgs hgc
  obtain ⟨κp, hκp, Cp, hCp⟩ := forward_estimates hs hg hgs hgc hp
  obtain ⟨κm, hκm, Cm, hCm⟩ := forward_estimates hs hgr hgrs hgrc hm
  refine ⟨min κp κm, lt_min hκp hκm, max Cp Cm, ?_⟩
  intro κ hκ a b ha hb f hf t ht
  rcases le_total 0 t with ht0 | ht0
  · obtain ⟨hp₁, hp₂, hp₃⟩ := hCp κ ⟨hκ.1, lt_of_lt_of_le hκ.2 (min_le_left _ _)⟩ b hb f
      (G4b.IsSmoothRieszSol.restrict hf ha le_rfl) t ⟨ht0, ht.2⟩
    rw [abs_of_nonneg ht0]
    exact ⟨fun x => (hp₁ x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      fun x => (hp₂ x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      fun j hj x => (hp₃ j hj x).trans (le_max_left _ _)⟩
  · have hr := isSmoothRieszSol_rev (G4b.IsSmoothRieszSol.restrict hf le_rfl hb)
    rw [neg_zero] at hr
    have hn : 0 ≤ -t := neg_nonneg.mpr ht0
    have hm' := hCm κ ⟨hκ.1, lt_of_lt_of_le hκ.2 (min_le_right _ _)⟩ (-a) (neg_nonneg.mpr ha)
      _ hr (-t) ⟨hn, neg_le_neg ht.1⟩
    simp only [neg_neg, spatialDensity_vflip, rieszFieldSmooth_vflip] at hm'
    rw [abs_of_nonpos ht0]
    exact ⟨fun x => (hm'.1 x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
      fun x => (hm'.2.1 x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
      fun j hj x => (hm'.2.2 j hj x).trans (le_max_right _ _)⟩

theorem global_family {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {g : Phase d → ℝ} (hg : IsProbDensity g) (hgs : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hp : ConformalBounds s g) (hm : ConformalBounds s (fun z => g (vflip z))) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ C : ℝ,
      ∃ (G : ℝ → ℝ → Phase d → ℝ) (Φ : ℝ → ℝ → Phase d → Phase d),
      ∀ κ ∈ Ioo 0 κ₀, G κ 0 = g ∧
        (∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsSmoothRieszSol s κ g a b (G κ) ∧
          (∀ f', IsSmoothRieszSol s κ g a b f' → ∀ t ∈ Icc a b, f' t = G κ t) ∧
          IsSmoothCharFlow s κ (G κ) a b (Φ κ)) ∧
        (∀ t x, |spatialDensity (G κ t) x| ≤ C * (1 + |t|)^(-(d : ℝ))) ∧
        (∀ t x, ‖rieszFieldSmooth s (G κ t) x‖ ≤ C * (1 + |t|)^(-(1+s))) := by
  obtain ⟨κ₀, hκ₀, C, hC⟩ := two_sided_estimates hs hg hgs hgc hp hm
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : Phase d)
  have hbd : ∀ κ ∈ Ioo 0 κ₀, ∀ h : ℝ, 0 ≤ h → ∃ R' B : ℝ,
      ∀ (a b : ℝ) (f : ℝ → Phase d → ℝ), -h ≤ a → a ≤ 0 → 0 ≤ b → b ≤ h →
        IsSmoothRieszSol s κ g a b f → ∀ t ∈ Icc a b, tsupport (f t) ⊆ closedBall 0 R' ∧
          ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B := by
    intro κ hκ h _
    refine ⟨max (R + (R + ‖κ‖ * C * h) * h) (R + ‖κ‖ * C * h), C, ?_⟩
    intro a b f ha' ha hb hb' hf t ht
    have hF := hC κ hκ a b ha hb f hf
    refine ⟨support_of_field_bound hs hR hf ⟨ha, hb⟩ ha' hb' ?_ t ht, (hF t ht).2.2⟩
    intro u hu x
    have hx := (hF u hu).2.2 0 (Nat.zero_le _) x
    rwa [norm_iteratedFDeriv_zero] at hx
  choose! G Φ hG using fun κ hκ => global_solution_of_bounds hs hg hgs hgc (hbd κ hκ)
  refine ⟨κ₀, hκ₀, C, G, Φ, ?_⟩
  intro κ hκ
  have hall := (hG κ hκ).2
  have hdec := fun (t : ℝ) => hC κ hκ (-|t|) |t| (neg_nonpos.mpr (abs_nonneg t))
    (abs_nonneg t) _ (hall _ _ (neg_nonpos.mpr (abs_nonneg t)) (abs_nonneg t)).1
    t ⟨neg_abs_le _, le_abs_self _⟩
  exact ⟨(hG κ hκ).1, hall, fun t => (hdec t).1, fun t => (hdec t).2.1⟩

#print axioms datum_vflip
#print axioms two_sided_estimates
#print axioms global_family

end KineticRiesz.Impl.LaneH.Packet
