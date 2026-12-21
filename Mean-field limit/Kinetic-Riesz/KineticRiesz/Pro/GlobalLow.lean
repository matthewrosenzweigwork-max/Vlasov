module

public import KineticRiesz.Pro.GlobalDensity

/-! # Recovery of the low-order bound on the actual density

Use the identity on every measurable set to pass from the integral formula
to the rescaled density of a solution. We record the same inverse W in the
pointwise identity and the determinant and integrability assertions.
-/

set_option autoImplicit false
public section

namespace KineticRiesz.Impl.LaneH.Packet

open Set Metric MeasureTheory KineticRiesz
open KineticRiesz.Impl.LaneN.Packet (CkB CkBOn)
open KineticRiesz.Impl.LaneO.Packet (rho_C_m_minus_2 global_inverse density_formula)
open scoped ContDiff

variable {d : ℕ}

theorem sheared_datum_bounds {g : Phase d → ℝ} (hgs : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (m : ℕ) :
    ContDiff ℝ ∞ (g ∘ packetShear) ∧ HasCompactSupport (g ∘ packetShear) ∧
    ∃ R B : ℝ, 0 ≤ R ∧ (∀ p : Phase d, R < ‖p‖ → (g ∘ packetShear) p = 0) ∧
      ∀ j ≤ m, ∀ p, ‖iteratedFDeriv ℝ j (g ∘ packetShear) p‖ ≤ B := by
  have hG : ContDiff ℝ ∞ (g ∘ packetShear) :=
    hgs.comp (contDiff_fst.prodMk (contDiff_fst.add contDiff_snd))
  have hGc : HasCompactSupport (g ∘ packetShear) := hgc.comp_homeomorph _
  obtain ⟨R, hR⟩ := hGc.isCompact.isBounded.subset_closedBall (0 : Phase d)
  have h : ∀ j : ℕ, ∃ C : ℝ, ∀ p, ‖iteratedFDeriv ℝ j (g ∘ packetShear) p‖ ≤ C :=
    fun j => (hG.continuous_iteratedFDeriv (by simp)).bounded_above_of_compact_support
      (hGc.iteratedFDeriv j)
  choose C hC using h
  refine ⟨hG, hGc, max R 0, ∑ j ∈ Finset.range (m+1), |C j|, le_max_right _ _, ?_, ?_⟩
  · intro p hp
    exact image_eq_zero_of_notMem_tsupport (fun hm =>
      hp.not_ge ((mem_closedBall_zero_iff.mp (hR hm)).trans (le_max_left _ _)))
  · intro j hj p
    exact (hC j p).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |C j|)
      (fun i _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))

theorem density_of_Ysmall {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {g : Phase d → ℝ} (hg : IsProbDensity g) (hgs : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (m : ℕ) (hm : 2 ≤ m) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ {κ T t : ℝ}, 0 < T → ∀ {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d},
        IsSmoothRieszSol s κ g 0 T f → IsSmoothCharFlow s κ f 0 T Φ → t ∈ Icc 0 T →
        ∀ τ ε : ℝ, 1 / 2 ≤ τ → τ < 1 → ε ≤ ε₀ →
        CkBOn (m - 1) ε (fun p : Phase d => packetY Φ t p - p.1 - τ • p.2) →
        CkB (m - 2) K (spatialDensity (scaleDatum ((1+t)⁻¹) (f t))) ∧
        ∃ W : Phase d → Pos d,
          (∀ ξ w : Pos d, W (ξ, packetY Φ t (ξ,w)) = w) ∧
          (∀ ξ y : Pos d, packetY Φ t (ξ, W (ξ,y)) = y) ∧
          ContDiff ℝ (m - 1 : ℕ) W ∧
          (∀ ξ w : Pos d, 0 < (fderiv ℝ (fun w' => packetY Φ t (ξ,w')) w).det) ∧
          (∀ y : Pos d, Integrable (fun ξ =>
            (g ∘ packetShear) (ξ, W (ξ,y)) / |(fderiv ℝ (fun w' => packetY Φ t (ξ,w')) (W (ξ,y))).det|)) ∧
          spatialDensity (scaleDatum ((1+t)⁻¹) (f t)) = fun y : Pos d => ∫ ξ,
            (g ∘ packetShear) (ξ, W (ξ,y)) / |(fderiv ℝ (fun w' => packetY Φ t (ξ,w')) (W (ξ,y))).det| := by
  obtain ⟨hG, hGc, R, B, -, hR, hB⟩ := sheared_datum_bounds hgs hgc (m - 2)
  obtain ⟨ε₁, h₁, _, -, hi⟩ := global_inverse (d := d) m hm
  obtain ⟨ε₂, h₂, hd⟩ := density_formula (d := d) m hm
  obtain ⟨ε₃, h₃, K, hK, hb⟩ := rho_C_m_minus_2 (d := d) m hm R B
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min h₁ (lt_min h₂ h₃), K, hK, ?_⟩
  intro κ T t hT f Φ hf hΦ ht τ ε hτ hτ' hε hY
  have hε₁ := hε.trans (min_le_left _ _)
  have hε₂ := (hε.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hε₃ := (hε.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hY' : CkBOn (m - 1) ε (fun p : Phase d => packetY Φ t p - (p.1 + τ • p.2)) := by
    simpa only [sub_add_eq_sub_sub] using hY
  obtain ⟨W, -, hWl, hWr, hWc, -, -⟩ :=
    hi τ ε hτ hτ' hε₁ _ hY'.1 hY'.2
  obtain ⟨hpos, hint, hi', hlaw⟩ :=
    hd τ ε hτ hτ' hε₂ _ hY'.1 hY'.2 W hWl hWr hWc _ hG hGc
  have hlow := hb τ ε hτ hτ' hε₃ _ hY'.1 hY'.2 W hWl hWr hWc _ hG hR hB
  have he := conformal_density_unique hs hT hg hf hΦ ht hlow.1.continuous hi' hlaw
  refine ⟨?_, W, hWl, hWr, hWc, hpos, hint, he⟩
  rw [he]
  exact hlow

#print axioms sheared_datum_bounds
#print axioms density_of_Ysmall

end KineticRiesz.Impl.LaneH.Packet
