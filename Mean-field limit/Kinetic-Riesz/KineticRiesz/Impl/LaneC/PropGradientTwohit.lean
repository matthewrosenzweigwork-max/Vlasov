module

public import KineticRiesz.Impl.LaneC.PropGradientTwohitCases
public import KineticRiesz.Impl.LaneC.PropGradientTwohitFlow
public import KineticRiesz.Impl.LaneC.PropGradientTwohitOne

/-!
# eq:twohit (sec:geometry#hits, second display, source l.2033-2035; proof l.2039-2075)

`two_hit` has exactly the type of the accepted interface `Workers/B/shared/Twohit_interface.lean.txt`
(8d9d6233; proposition body byte-identical). Consumer: prop:gradient G5.
- First conjunct: `one_hit` (S6 `tree_estimate` with one edge) after dropping the second indicator.
- Second conjunct: `ω² ≤ sup w` (`weight_bounded`), then `twohit_vel_case` (scale `σ = τ₀`) or `twohit_pos_case`
  (scale `σ = H`). Reused (staged, lane C): `row_lip`, `flowAt_inv_lip_drift`, `shift_UD`, `shift_ED`,
  `good_add_sources`, `eventually_small`, `regime_basic`; (lane B): `weight_bounded`, `goodEvent_mono`, `row_conv`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal

variable {d : ℕ}

theorem tau_small {Cr Cv σ : ℝ} (hCr : 0 ≤ Cr) (hCv : 0 ≤ Cv) (hσ0 : 0 ≤ σ)
    (hσ : σ ≤ 1 / (16 * (Cr + Cv + 1))) : Cr * σ ≤ 1 / 16 ∧ Cv * σ ≤ 1 / 16 ∧ σ ≤ 1 / 16 := by
  have hpos : 0 < 16 * (Cr + Cv + 1) := by positivity
  rw [le_div_iff₀ hpos] at hσ
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem final_const {Mw K C q : ℝ} (hMw : 0 ≤ Mw) (hq : 0 ≤ q) (hK : Mw * K ≤ C) :
    ENNReal.ofReal Mw * ENNReal.ofReal (K * q) ≤ ENNReal.ofReal (C * q) := by
  rw [← ENNReal.ofReal_mul hMw]
  exact ENNReal.ofReal_le_ofReal (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hK hq)

/-- **eq:twohit** (l.2033-2035). -/
theorem two_hit :
  ∀ (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (χ : Pos d → ℝ) (hχ : IsRadialCutoff χ) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) (e κ K₀ : ℝ) (hκ : 0 < κ)
    (hαs : 1 + s ≤ alpha d e),
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M → ∀ t ∈ Icc (0 : ℝ) T,
    ∀ (ext : Finset (Fin N)) (Z : Config d N), GoodEvent 1 e r₀ δ H M Zf t ext Z →
    ∀ (i j : Fin N), i ≠ j → j ∉ ext →
    ∀ (src : Finset (Fin N)), (src \ ext).card ≤ 10 →
    ∀ (kind : HitKind) (u u' rad : ℝ), 0 < rad → rad ≤ 3 →
    -- shifted kinds only: velocity shift (lags ≤ τ₀, ζ ∈ [0,1]) or position shift (lags ≤ H)
    kind ≠ Sum.inl () →
    (∀ ζ, kind = Sum.inr (Sum.inl ζ) → ζ ∈ Icc (0 : ℝ) 1 ∧
      u ∈ Icc (0 : ℝ) t ∧ u' ∈ Icc (0 : ℝ) t ∧ t - u ≤ τ₀ ∧ t - u' ≤ τ₀) →
    (kind = Sum.inr (Sum.inr ()) → u ∈ Icc (max (t - H) 0) t ∧ u' ∈ Icc (max (t - H) 0) t) →
    let I : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (shearWeight w t z) *
        (closedBall (0 : Pos d) rad).indicator 1
          (hitDiff K χ r₀ M δ H (alpha d e) f Zf src kind (Function.update Z j z) j i t u) *
        (closedBall (0 : Pos d) rad).indicator 1
          (hitDiff K χ r₀ M δ H (alpha d e) f Zf src kind (Function.update Z j z) j i t u')
    I ≤ ENNReal.ofReal (C * rad ^ d) ∧
      (u ≠ u' → I ≤ ENNReal.ofReal (C * rad ^ (2 * d) / |u - u'| ^ d))
:= by
  intro hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT f Φ hf Zf hZ χ hχ r₀ hr₀ hr₀d e κ K₀ hκ hαs
    δ hδ0 hδ1
  have hd : 2 ≤ d := by omega
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨τ₁, hτ₁, C₁, hC₁, N₁, hone⟩ := one_hit hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT
    f Φ hf Zf hZ χ hχ r₀ hr₀ hr₀d e κ K₀ hκ hαs δ hδ0 hδ1
  obtain ⟨Cr, hCr, hrowL⟩ := LemFieldderAux.row_lip hd hKreg hs0 hK hrange hw hf hZ
  obtain ⟨Cv, hCv, hdq⟩ := dq_row hd hKreg hs0 hK hrange hw hf hZ
  obtain ⟨-, ⟨Lf, hLf⟩, -⟩ := LemFieldderAux.flowAt_inv_lip_drift hd hKreg hs0 hK hrange hw hf hZ
  obtain ⟨CU, hCU, NU, hU⟩ := shift_UD hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT f Φ hf Zf hZ
    χ hχ r₀ hr₀ hr₀d e κ K₀ hκ hαs δ hδ0 hδ1
  obtain ⟨CE, hCE, NE, hE⟩ := shift_ED hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT f Φ hf Zf hZ
    χ hχ r₀ hr₀ hr₀d e κ K₀ hκ hαs δ hδ0 hδ1
  obtain ⟨NG, hG2⟩ := good_add_sources hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT f Φ hf Zf hZ
    r₀ hr₀ hr₀d e κ K₀ hκ hαs δ hδ0 hδ1
  obtain ⟨Mw, hMw0, hMw⟩ := KineticRiesz.Impl.LaneB.Vacuum.weight_bounded hw
  obtain ⟨Kv, hKv, hvel2⟩ := twohit_vel_case d
  obtain ⟨Kp, hKp, hpos2⟩ := twohit_pos_case d
  obtain ⟨Na, hNa⟩ := LemFieldderAux.eventually_small CU (1 / 2) δ (by norm_num) hδ0
  obtain ⟨Nb, hNb⟩ := LemFieldderAux.eventually_small CE (1 / 32) δ (by norm_num) hδ0
  set τ₂ : ℝ := 1 / (16 * (Cr + Cv + 1)) with hτ₂
  have hτ₂0 : 0 < τ₂ := by positivity
  obtain ⟨Nc, hNc⟩ := LemFieldderAux.eventually_small 1 τ₂ (4 * κ) hτ₂0 (by positivity)
  refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂0, C₁ + Mw * (Kv + Kp), by positivity,
    max (max (max N₁ NU) (max NE NG)) (max (max Na Nb) (max Nc 2)), ?_⟩
  intro N hN H M hR t ht ext Z hGZ i j hij hj src hsrc kind u u' rad hrad0 hrad3 hk hvel hpos
  obtain ⟨⟨⟨hN1, hNU⟩, hNE, hNG⟩, ⟨hNa', hNb'⟩, hNc', hNn⟩ := by simpa only [max_le_iff] using hN
  obtain ⟨-, hM0, hH0, -, hH1, -, -, -⟩ := regime_basic hκ hR
  have hHk : H ≤ (N : ℝ) ^ (-κ) := by
    have hR' := hR
    obtain ⟨-, -, -, -, -, -, -, hHk, -⟩ := hR'
    exact hHk
  set η : ℝ := (N : ℝ) ^ (-(δ / 4)) with hηdef
  have hη0 : 0 ≤ η := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hCUη : CU * η ≤ 1 / 2 := hNa N hNa'
  have hCEη : CE * η ≤ 1 / 32 := hNb N hNb'
  have hHs : H ≤ τ₂ := by
    have := hNc N hNc'
    rw [show -(4 * κ / 4) = -κ by ring, one_mul] at this
    exact hHk.trans this
  have hGY : ∀ p : Phase d, GoodEvent 2 e r₀ δ H M Zf t src (Function.update Z j p) := by
    intro p
    have hagree : ∀ k ∈ ext, Function.update Z j p k = Z k := fun k hk =>
      Function.update_of_ne (fun h : k = j => hj (h ▸ hk)) _ _
    have hG := hG2 N hNG H M hR t ht ext (src \ ext) hsrc Z (Function.update Z j p) hagree hGZ
    refine goodEvent_mono hNn hH0.le hM0 ht.1 (fun k hk => ?_) hG
    by_cases hke : k ∈ ext
    · exact Finset.mem_union_left _ hke
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hk, hke⟩)
  have hsm := tau_small hCr hCv hτ₂0.le le_rfl
  have hC1le : C₁ ≤ C₁ + Mw * (Kv + Kp) := le_add_of_nonneg_right (by positivity)
  dsimp only
  refine ⟨?_, fun huu => ?_⟩
  · -- first conjunct
    refine (twohit_le_one_hit (fun z => ENNReal.ofReal (shearWeight w t z)) _ _ rad).trans ?_
    refine (hone N hN1 H M hR t ht ext Z hGZ i j hij hj src hsrc kind u rad hrad0 hrad3 hk
      (fun ζ hkζ => ?_) (fun hkp => (hpos hkp).1)).trans ?_
    · obtain ⟨hζ, hu, -, htu, -⟩ := hvel ζ hkζ
      exact ⟨hζ, hu, htu.trans (min_le_left _ _)⟩
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC1le (by positivity))
  · -- second conjunct
    have hq : 0 ≤ rad ^ (2 * d) / |u - u'| ^ d := by positivity
    refine (weight_out (ω := shearWeight w t) (fun z => hMw _) _ _).trans ?_
    rcases kind with ⟨⟩ | ζ | ⟨⟩
    · exact absurd rfl hk
    · obtain ⟨hζ, hu, hu', htu, htu'⟩ := hvel ζ rfl
      set σ := min τ₁ τ₂ with hσ
      have hσ0 : 0 < σ := lt_min hτ₁ hτ₂0
      have hστ : σ ≤ τ₂ := min_le_right _ _
      have hsσ := tau_small hCr hCv hσ0.le hστ
      have hw1 : u ∈ Icc (max (t - σ) 0) t := ⟨max_le (by linarith) hu.1, hu.2⟩
      have hw2 : u' ∈ Icc (max (t - σ) 0) t := ⟨max_le (by linarith) hu'.1, hu'.2⟩
      have hu'T : u' ∈ Icc (0 : ℝ) T := ⟨hu'.1, hu'.2.trans ht.2⟩
      have key := hvel2 K χ r₀ M δ H (alpha d e) f Zf src Z i j hij (B := CU * η) hLf hH0 hσ0
        (by linarith [hsσ.2.2]) huu hw1 hw2 hζ hCr hCv (by linarith [hsσ.1]) (by linarith [hsσ.2.1]) hCUη
        (fun p p' => row_conv (X := fun q => (flowAt Zf u' t q).1) (hrowL u' hu'T t ht) p p')
        (hdq t ht σ u u' hw1 hw2)
        (fun p => (hU N hNU H M hR t ht src 2 le_rfl _ (hGY p) j i).2) rad hrad0.le
      refine (mul_le_mul' le_rfl key).trans ?_
      rw [mul_div_assoc, mul_div_assoc]
      exact final_const hMw0 hq (by nlinarith)
    · obtain ⟨hu, hu'⟩ := hpos rfl
      have hsH := tau_small hCr hCv hH0.le hHs
      have key := hpos2 K χ r₀ M δ H (alpha d e) f Zf src Z i j hij (Cr := Cr) (Cv := Cv) (CE := CE)
        (η := η) hH0 hH1 huu hu hu' hCr hCv hCE.le hη0 (by linarith [hsH.1]) (by linarith [hsH.2.1])
        (fun p p' => row_conv (X := fun q => (flowAt Zf u' t q).1)
          (hrowL u' ⟨(le_max_right _ _).trans hu'.1, hu'.2.trans ht.2⟩ t ht) p p')
        (hdq t ht H u u' hu hu')
        (fun p r hr => (hE N hNE H M hR t ht src 2 le_rfl _ (hGY p) j i r hr).2) rad hrad0.le
      refine (mul_le_mul' le_rfl key).trans ?_
      rw [mul_div_assoc, mul_div_assoc]
      exact final_const hMw0 hq (by nlinarith)

end KineticRiesz.Impl.LaneC.PropGradientAux
