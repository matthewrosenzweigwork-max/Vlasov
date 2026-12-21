module

public import KineticRiesz.Impl.LaneH.GavgMeanLim

/-! # Lane H checked helper: lem:gavg chain, node G5 (supports from eq:ideal)
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidate, not an anchor.
`ideal_support`: for the compact `K_η ⊆ {f° > 0}` of `gavg_K`, once `A ≥ A₀` and `L` is large, every family
`sol = (1/L) Σ comp_j` whose components satisfy the support clause of eq:ideal (l.7732) with an `ε_L → 0`
has `π`-a.s. `supp sol(-h) ⊆ K_η` and `supp sol(h) ∘ S ⊆ K_η` (l.7790-7793). The parameters `B, C₀, R₀` of
the parameter law are arbitrary here. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter Topology
open scoped ContDiff
open KineticRiesz KineticRiesz.LaneH

variable {d : ℕ} {s : ℝ}

theorem tendsto_ell (hs : 0 < s) :
    Tendsto (fun L : ℕ => (L : ℝ) ^ (-1 / s)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x ^ (-(1 / s))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by positivity)
  have e : (-1 / s) = -(1 / s) := by ring
  rw [e]
  exact h.comp tendsto_natCast_atTop_atTop

theorem ell_pos {L : ℕ} (hL : 1 ≤ L) (s : ℝ) : 0 < (L : ℝ) ^ (-1 / s) :=
  Real.rpow_pos_of_pos (by exact_mod_cast hL) _

theorem ideal_support (hd : 2 ≤ d) (hs : 0 < s ∧ s < d) {G : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} {Uplus Uminus : Phase d → Pos d}
    (hG0 : ContDiff ℝ ∞ (G 0) ∧ HasCompactSupport (G 0) ∧ IsProbDensity (G 0))
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ)
    (hM : ∃ M : ℝ, ∀ z ∈ tsupport (G 0), ∀ t, ‖(Φ t z).2‖ ≤ M)
    (hUp : TendstoUniformlyOn (fun t z => (Φ t z).2) Uplus atTop (tsupport (G 0)))
    (hUm : TendstoUniformlyOn (fun t z => (Φ t z).2) Uminus atBot (tsupport (G 0)))
    (hUpm : AEMeasurable Uplus (densMeas (G 0))) (hUmi : Integrable Uminus (densMeas (G 0)))
    (hlaw : (densMeas (G 0)).map Uminus =
      (densMeas (G 0)).map (fun z => swapFirstTwo hd (Uplus z)))
    {positiveKind : Bool} {c p : Pos d → ℝ} (hc : RadialKind positiveKind c)
    (hp : RadialKind positiveKind p) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ K : Set (Phase d), IsCompact K ∧ K ⊆ {z | 0 < fCirc c p (G 0) Uminus z} ∧
      ∃ A₀ : ℝ, 1 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∀ εL : ℕ → ℝ, Tendsto εL atTop (𝓝 0) →
        ∀ᶠ L : ℕ in atTop, ∀ (B C₀ R₀ : ℝ) (sol : (Fin L → Pos d × Pos d) → ℝ → Phase d → ℝ)
          (comp : (Fin L → Pos d × Pos d) → Fin L → ℝ → Phase d → ℝ),
          let ℓ : ℝ := (L : ℝ) ^ (-1 / s)
          let h : ℝ := A * ℓ
          let π := paramLaw L (restrictDensity (restrictRadius positiveKind η) c)
            (restrictDensity (restrictRadius positiveKind η) p) B C₀ R₀
          (∀ᵐ ϖ ∂π, ∀ t ∈ Icc (-h) h, ∀ z, sol ϖ t z = (1 / (L : ℝ)) * ∑ j, comp ϖ j t z) →
          (∀ᵐ ϖ ∂π, ∀ j, ∀ u ∈ Icc (-A) A, ∀ (y v : Pos d), comp ϖ j (u * ℓ) (ℓ • y, v) ≠ 0 →
            ∃ w ∈ tsupport (G u),
              ‖((y - ℓ⁻¹ • (ϖ j).1 - u • (ϖ j).2, v - (ϖ j).2) : Phase d) - w‖ ≤ εL L) →
          ∀ᵐ ϖ ∂π, tsupport (sol ϖ (-h)) ⊆ K ∧
            tsupport (fun z => sol ϖ h (swapPhase hd z)) ⊆ K := by
  obtain ⟨K, hK, hKpos, A₀, hA₀, hgeo⟩ :=
    gavg_K hd hs hG0 hG hM hUp hUm hUpm hUmi hlaw hc hp hη0 hη1
  refine ⟨K, hK, hKpos, A₀, hA₀, fun A hA εL hεL => ?_⟩
  obtain ⟨RA, hRA⟩ := hgeo A hA
  set r := restrictRadius positiveKind η
  have hA0 : 0 < A := by linarith
  have hη4 : 0 < η / 4 := by linarith
  have h1 : ∀ᶠ L : ℕ in atTop, εL L ≤ η / 4 :=
    hεL.eventually (gt_mem_nhds hη4) |>.mono fun _ h => h.le
  have hlim : Tendsto (fun L : ℕ => (L : ℝ) ^ (-1 / s) * (A * r + RA + η / 4)) atTop (𝓝 0) := by
    simpa using (tendsto_ell hs.1).mul_const (A * r + RA + η / 4)
  have h2 : ∀ᶠ L : ℕ in atTop, (L : ℝ) ^ (-1 / s) * (A * r + RA + η / 4) ≤ η / 4 :=
    hlim.eventually (gt_mem_nhds hη4) |>.mono fun _ h => h.le
  filter_upwards [h1, h2, eventually_ge_atTop 1] with L hL1 hL2 hL B C₀ R₀ sol comp ℓ h π hsum hsupp
  have hℓ : 0 < ℓ := ell_pos hL s
  set ε' := max (εL L) 0
  have hε'0 : 0 ≤ ε' := le_max_right _ _
  have hε'4 : ε' ≤ η / 4 := max_le hL1 hη4.le
  have hℓA : ℓ * (A * r + RA + ε') ≤ η / 4 := by
    refine le_trans ?_ hL2
    have : A * r + RA + ε' ≤ A * r + RA + η / 4 := by linarith
    exact mul_le_mul_of_nonneg_left this hℓ.le
  have hgeo' := hRA ℓ ε' hℓ.le hε'0 hε'4 hℓA
  have hS := swapFirstTwo_isometry hd
  have hSc : Continuous (swapPhase hd) :=
    (hS.2.2.2.comp continuous_fst).prodMk (hS.2.2.2.comp continuous_snd)
  have hmA : -A ∈ Icc (-A) A := ⟨le_rfl, by linarith⟩
  have hpA : A ∈ Icc (-A) A := ⟨by linarith, le_rfl⟩
  have hball := ae_paramLaw_ball (L := L) r c p B C₀ R₀
  filter_upwards [hsum, hsupp, hball] with ϖ hs1 hs2 hb
  have ht1 : -A * ℓ ∈ Icc (-h) h := ⟨by simp [h, neg_mul], by
    simp only [h, neg_mul, neg_le_self_iff]; positivity⟩
  have ht2 : A * ℓ ∈ Icc (-h) h := ⟨by simp only [h, neg_le_self_iff]; positivity, le_rfl⟩
  constructor
  · have e : -h = -A * ℓ := by simp [h, neg_mul]
    rw [e]
    refine tsupport_sol_subset hℓ.ne' (hs1 _ ht1) ϖ (Gu := G (-A)) (u := -A) (ε := ε')
      (fun j y v hne => ?_) hK.isClosed
      (fun j w hw e he => (hgeo' (ϖ j).1 (ϖ j).2 (hb j).1 (hb j).2).1 w hw e he)
    obtain ⟨w, hw, hwd⟩ := hs2 j (-A) hmA y v hne
    exact ⟨w, hw, hwd.trans (le_max_left _ _)⟩
  · refine tsupport_comp_swap_subset hd ?_
    refine tsupport_sol_subset hℓ.ne' (hs1 _ ht2) ϖ (Gu := G A) (u := A) (ε := ε')
      (fun j y v hne => ?_) (hK.isClosed.preimage hSc)
      (fun j w hw e he => (hgeo' (ϖ j).1 (ϖ j).2 (hb j).1 (hb j).2).2 w hw e he)
    obtain ⟨w, hw, hwd⟩ := hs2 j A hpA y v hne
    exact ⟨w, hw, hwd.trans (le_max_left _ _)⟩

end KineticRiesz.Impl.LaneH
