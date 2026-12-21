module

public import KineticRiesz.Impl.LaneC.LemFieldderShiftCondVel

/-!
# Conditional shifted hits, position kind (eq:pos; sec:geometry l.2046-2083)

CONDITIONAL HELPER. This is not a node, and the provider must not use it until B's S2b/S4 are
proved and staged. The hypotheses `hS2b` and `hED` are, verbatim, the conclusions of B's
`good_add_sources` and `shift_ED` (shifts interface v5, 837c8076…).

On the good event for the sources other than `j`, S2b keeps the good event along the whole
`z_j`-fiber. eq:ED then makes `E_j^{ji}(u)` `1/4`-Lipschitz in `x_j` and `(t-u)/4`-Lipschitz in
`v_j`. The B-independent cores `hit_first_posShift` and `hit_weighted_posShift` then apply.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Exponents

variable {d : ℕ}

/-- **Conditional** position-shifted first-hit and weighted bounds, integrating the label `j`
(third range `H = h`). -/
theorem hit_pos_cond (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (χ : Pos d → ℝ) (r₀ e κ K₀ : ℝ)
    (hS2b : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ,
      ShiftRegime d e κ K₀ r₀ δ N H M → ∀ t ∈ Icc (0 : ℝ) T, ∀ src extra : Finset (Fin N),
      extra.card ≤ 10 → ∀ Z Z' : Config d N, (∀ k ∈ src, Z' k = Z k) →
      GoodEvent 1 e r₀ δ H M Zf t src Z → GoodEvent 2 e r₀ δ H M Zf t (src ∪ extra) Z')
    (hED : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ h M : ℝ,
      ShiftRegime d e κ K₀ r₀ δ N h M → ∀ t ∈ Icc (0 : ℝ) T, ∀ src : Finset (Fin N),
      ∀ a ≤ (2 : ℝ), ∀ Z : Config d N, GoodEvent a e r₀ δ h M Zf t src Z → ∀ i j : Fin N,
      ∀ u ∈ Icc (max (t - h) 0) t,
      ‖Eshift K χ r₀ M δ h (alpha d e) f Zf src Z i j t u‖ ≤ C * (N : ℝ) ^ (-(δ / 4)) ∧
      ∃ (Lx Lv Lx' Lv' : Fin N → ℝ) (E' : Pos d),
        (∀ k, CalmX (fun Y => Eshift K χ r₀ M δ h (alpha d e) f Zf src Y i j t u) Z k (Lx k)) ∧
        (∀ k, CalmV (fun Y => Eshift K χ r₀ M δ h (alpha d e) f Zf src Y i j t u) Z k (Lv k)) ∧
        HasDerivWithinAt (fun u' => Eshift K χ r₀ M δ h (alpha d e) f Zf src Z i j t u') E'
          (Icc (max (t - h) 0) t) u ∧
        (∀ k, CalmX (fun Y => derivWithin (fun u' => Eshift K χ r₀ M δ h (alpha d e) f Zf src Y i j t u')
          (Icc (max (t - h) 0) t) u) Z k (Lx' k)) ∧
        (∀ k, CalmV (fun Y => derivWithin (fun u' => Eshift K χ r₀ M δ h (alpha d e) f Zf src Y i j t u')
          (Icc (max (t - h) 0) t) u) Z k (Lv' k)) ∧
        ∑ k, Lx k ≤ C * (N : ℝ) ^ (-(δ / 4)) ∧
        ∑ k, Lv k ≤ C * (t - u) * (N : ℝ) ^ (-(δ / 4)) ∧
        ∑ k, Lx' k ≤ C * h⁻¹ * (N : ℝ) ^ (-(δ / 4)) ∧
        ∑ k, Lv' k ≤ C * (N : ℝ) ^ (-(δ / 4)))
    {α' : ℝ} (hα0 : 0 ≤ α') (hαd : α' < d) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ h M : ℝ, ShiftRegime d e κ K₀ r₀ δ N h M → ∀ t ∈ Icc (0 : ℝ) T,
      ∀ (Z : Config d N) (i j : Fin N), i ≠ j →
      GoodEvent 1 e r₀ δ h M Zf t (Finset.univ.erase j) Z →
      ∀ u ∈ Icc (max (t - h) 0) t, t - u ≤ τ₀ →
      (∀ r : ℝ, ∫⁻ z, (closedBall (0 : Pos d) (2 * r)).indicator 1
          (hitDiff K χ r₀ M δ h (alpha d e) f Zf Finset.univ (Sum.inr (Sum.inr ()))
            (Function.update Z j z) i j t u) * ENNReal.ofReal (shearWeight w t z) ≤
        ENNReal.ofReal C * volume (closedBall (0 : Pos d) (2 * r))) ∧
      (∀ (y' : Pos d) (r : ℝ), 0 < r → r ≤ 1 →
        ∫⁻ z, (closedBall (0 : Pos d) (2 * r)).indicator 1
          (hitDiff K χ r₀ M δ h (alpha d e) f Zf Finset.univ (Sum.inr (Sum.inr ()))
            (Function.update Z j z) i j t u) * ENNReal.ofReal (1 + ‖z.1 - y'‖ ^ (-α')) *
            ENNReal.ofReal (shearWeight w t z) ≤
        ENNReal.ofReal (C * r ^ d * (r + (t - u)) ^ (-α'))) := by
  intro δ hδ0 hδ1
  haveI : Nontrivial (Pos d) := by
    haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    infer_instance
  obtain ⟨CE, hCE, NE, hNE⟩ := hED δ hδ0 hδ1
  obtain ⟨NS, hNS⟩ := hS2b δ hδ0 hδ1
  obtain ⟨N1, hN1⟩ := eventually_small CE (1 / 4) δ (by norm_num) hδ0
  obtain ⟨τ₁, hτ₁, C1, hC1, hfirst⟩ := hit_first_posShift hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨τ₂, hτ₂, C2, hC20, hweighted⟩ :=
    hit_weighted_posShift hd hK2 hs hKb hr hw hsol hZ hα0 hαd
  refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, max C1.toReal C2, le_max_of_le_right hC20,
    max (max NE NS) N1, fun N hN h M hreg t ht Z i j hij hgood u hu hτ => ?_⟩
  have hNE' : NE ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNS' : NS ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN1' : N1 ≤ N := (le_max_right _ _).trans hN
  have hut : u ≤ t := hu.2
  have hu0 : u ∈ Icc (0 : ℝ) T := ⟨(le_max_right _ _).trans hu.1, hut.trans ht.2⟩
  have htu0 : 0 ≤ t - u := by linarith
  set Lst : ℝ := CE * (N : ℝ) ^ (-(δ / 4)) with hLst
  have hLsth : Lst ≤ 1 / 4 := hN1 N hN1'
  have hG : ∀ z : Phase d, GoodEvent 2 e r₀ δ h M Zf t Finset.univ (Function.update Z j z) := by
    intro z
    have hh := hNS N hNS' h M hreg t ht (Finset.univ.erase j) {j} (by simp) Z
      (Function.update Z j z) (fun k hk => Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _)
      hgood
    have hu' : Finset.univ.erase j ∪ {j} = Finset.univ := by
      ext k; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, Finset.mem_singleton,
        and_true]; tauto
    rwa [hu'] at hh
  set G : Phase d → Pos d := fun z =>
    Eshift K χ r₀ M δ h (alpha d e) f Zf Finset.univ (Function.update Z j z) j i t u with hGdef
  have hGfacts : ∀ z : Phase d,
      (∀ᶠ x in 𝓝 z.1, ‖G (x, z.2) - G z‖ ≤ 1 / 4 * ‖x - z.1‖) ∧
      (∀ᶠ v in 𝓝 z.2, ‖G (z.1, v) - G z‖ ≤ (t - u) / 4 * ‖v - z.2‖) := by
    intro z
    obtain ⟨-, Lx, Lv, -, -, -, hcx, hcv, -, -, -, hsx, hsv, -, -⟩ :=
      hNE N hNE' h M hreg t ht Finset.univ 2 le_rfl (Function.update Z j z) (hG z) j i u hu
    have hYj : (Function.update Z j z) j = z := Function.update_self _ _ _
    have hcx' := hcx j
    have hcv' := hcv j
    unfold CalmX at hcx'
    unfold CalmV at hcv'
    rw [hYj] at hcx' hcv'
    simp_rw [updX_update] at hcx'
    simp_rw [updV_update] at hcv'
    have hLx0 : ∀ k, 0 ≤ Lx k := by
      intro k
      have := hcx k
      unfold CalmX at this
      exact calm_nonneg' (fun _ => norm_nonneg _) this
    have hLv0 : ∀ k, 0 ≤ Lv k := by
      intro k
      have := hcv k
      unfold CalmV at this
      exact calm_nonneg' (fun _ => norm_nonneg _) this
    have hLx : Lx j ≤ 1 / 4 :=
      ((Finset.single_le_sum (fun k _ => hLx0 k) (Finset.mem_univ j)).trans hsx).trans hLsth
    have hLv : Lv j ≤ (t - u) / 4 := by
      have h1 := (Finset.single_le_sum (fun k _ => hLv0 k) (Finset.mem_univ j)).trans hsv
      have h2 : CE * (t - u) * (N : ℝ) ^ (-(δ / 4)) = (t - u) * Lst := by rw [hLst]; ring
      rw [h2] at h1
      nlinarith
    refine ⟨?_, ?_⟩
    · filter_upwards [hcx'] with x hx
      exact hx.trans (mul_le_mul_of_nonneg_right hLx (norm_nonneg _))
    · filter_upwards [hcv'] with v hv
      exact hv.trans (mul_le_mul_of_nonneg_right hLv (norm_nonneg _))
  obtain ⟨hGv, hGx, hGc⟩ := fiber_lipschitz (F := G) (fun z => (hGfacts z).1)
    (fun z => (hGfacts z).2)
  have hGm : Measurable G := hGc.measurable
  set c : Pos d := Xhat K χ r₀ M δ h (alpha d e) f Zf Finset.univ Z i j t u with hc
  have hhit : ∀ z : Phase d, hitDiff K χ r₀ M δ h (alpha d e) f Zf Finset.univ (Sum.inr (Sum.inr ()))
      (Function.update Z j z) i j t u = c - ((flowAt Zf u t z).1 + G z) := by
    intro z
    simp only [hitDiff, hc, Xhat, hGdef]
    rw [Function.update_of_ne hij, Function.update_self,
      Eshift_update_j K χ r₀ M δ h (alpha d e) f Zf Finset.univ Z hij z t u]
  have hCle1 : C1 ≤ ENNReal.ofReal (max C1.toReal C2) := by
    calc C1 = ENNReal.ofReal C1.toReal := (ENNReal.ofReal_toReal hC1.ne).symm
      _ ≤ ENNReal.ofReal (max C1.toReal C2) := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  refine ⟨fun r => ?_, fun y' r hr0 hr1 => ?_⟩
  · simp_rw [hhit, indicator_closedBall_sub]
    exact (hfirst u hu0 t ht hut (hτ.trans (min_le_left _ _)) c r G hGm hGx).trans
      (mul_le_mul' hCle1 le_rfl)
  · simp_rw [hhit, indicator_closedBall_sub]
    refine (hweighted u hu0 t ht hut (hτ.trans (min_le_right _ _)) c y' r hr0 hr1 G hGm hGx
      hGv).trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ r ^ d * (r + (t - u)) ^ (-α') := by positivity
    have hh := mul_le_mul_of_nonneg_right (le_max_right C1.toReal C2) this
    calc C2 * r ^ d * (r + (t - u)) ^ (-α') = C2 * (r ^ d * (r + (t - u)) ^ (-α')) := by ring
      _ ≤ max C1.toReal C2 * (r ^ d * (r + (t - u)) ^ (-α')) := hh
      _ = _ := by ring

end KineticRiesz.Impl.LaneC.LemFieldderAux
