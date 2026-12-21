module
public import KineticRiesz.Pro.CorEqualCompareDeriv
public import KineticRiesz.Impl.LaneA.LemEstPicExp

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.EqualGrid
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA
open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneA.LemEstPicInv
open KineticRiesz.Impl.LaneA.LemEstPicGlob KineticRiesz.Impl.LaneA.LemEstPicExp
variable {d : ℕ} {β : ℝ}

theorem exact_picSelf {s : ℝ} (hs0 : 0 ≤ s) {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ} {Tst : ℝ}
    {ζ : Pos d → ℝ} (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1) :
    ∃ σS : ℕ → ℝ, Tendsto σS atTop (𝓝 0) ∧ (∀ N, 0 ≤ σS N) ∧ ∃ σ₂ σ₃ : ℝ, ∀ᶠ N in atTop,
      PicSelf ζ (fun i : Fin N => selfForce s q hq (count β q N) (side β N q i)) (σS N) σ₂ σ₃ := by
  obtain ⟨e, he, he0, hev0⟩ := cutoff_self_equal hq0 hs0 hβ hrate hζ
  obtain ⟨a, ha, ha0, hev1⟩ := cutoff_self_lip_equal hs0 hζ hq0 hβ hrate
  obtain ⟨C₂, hC₂, hev2⟩ :=
    cutoff_self_iter_equal hs0 hζ hq0 hβ hrate 2
  obtain ⟨C₃, hC₃, hev3⟩ :=
    cutoff_self_iter_equal hs0 hζ hq0 hβ hrate 3
  refine ⟨fun N => max (e N) (a N), by simpa using he.max ha, fun N => le_max_of_le_left (he0 N), C₂, C₃, ?_⟩
  filter_upwards [hev0, hev1, hev2, hev3] with N h0 h1 h2 h3
  have hc : ∀ i : Fin N, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x => ζ x • selfForce s q hq (count β q N) (side β N q i) x) :=
    fun i => LemEstForce.contDiff_cutoffSelf s q hq hζ (count β q N) (side β N q i)
  refine ⟨fun i => (hc i).of_le (by simp), le_max_of_le_left (he0 N), hC₂, hC₃,
    fun i x => (h0 i x).trans (le_max_left _ _), fun i x => ?_, fun i x => ?_, fun i x x' => ?_⟩
  · refine norm_fderiv_le_of_lip' (𝕜 := ℝ) (le_max_of_le_left (he0 N)) (Eventually.of_forall fun y => ?_)
    exact (h1 i y x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · rw [norm_d2_eq]
    exact h2 i x
  · refine LemEstPicOrder2.lip_of_d2 ((hc i).fderiv_right (m := 2) (by simp)) (fun z => ?_) x x'
    rw [norm_d3_eq]
    exact h3 i z

theorem exists_exact_compFlow {q : ℕ} {s : ℝ} (hd : 2 ≤ d) (hs0 : 0 ≤ s)
    (hs : s < (d : ℝ) - 1) {hq : 2*q ≤ d} (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1)
    {f₀ : Phase d → ℝ} {cb : ℝ} {h : Phase d → ℝ}
    (hbump : BumpWith q hq cb h f₀) {Tst : ℝ} (hTst : ENNReal.ofReal Tst < rieszTMax s f₀) (hT0 : 0 ≤ Tst)
    {ζ : Pos d → ℝ} (hζ : IsCompCutoff s q hq f₀ Tst ζ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ Ψ : Fin N → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ := by
  have hd1 : 1 ≤ d := by omega
  have hsd : s + 1 < (d : ℝ) := by linarith
  obtain ⟨-, -, -, -, Φ, hΦ, -⟩ := id hζ
  -- (1) reference constants (2b)
  obtain ⟨ft, AE, Af, Rf, hAE, hAf, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩ :=
    LemEstPicRef.pic_ref_pack hd hs0 hs hbump hTst hT0 hΦ
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = Real.exp ((1 + AE) * Tst) := ⟨_, rfl⟩
  rw [← hℓ] at r15 r16
  have hℓ0 : 0 ≤ ℓ := hℓ ▸ (Real.exp_pos _).le
  have hR : PicRef s f₀ Tst Φ (fun t => rieszField s ((pushDensity f₀ Φ t).map Prod.fst)) ft AE AE Af Af Af Rf
      ℓ ℓ :=
    ⟨hAE, hAf, hℓ0, hℓ0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩
  -- (2) the 2j output
  obtain ⟨A₂, A₃, hA₂0, hA₃0, hEc2, hEd2, hEd3, hEcont⟩ :=
    KineticRiesz.Impl.LaneAH.LemEstRefC2.ref_field_U hd hs0 hs hbump hTst hT0 hΦ
  -- (3) data of `f₀`
  obtain ⟨hf₀2, H₁, H₂, hH₁, hH₂, hf1, hf2⟩ := LemEstC2Field.bump_C2_bounds hbump
  obtain ⟨H₃, hH₃, hf3⟩ := LemEstPicOrder2.bump_C3_lip hbump
  have hf₀0 : ∀ z, 0 ≤ f₀ z := LaneA.bumpWith_nonneg hbump
  obtain ⟨Af0, hAf0⟩ := (LaneA.bumpWith_hasCompactSupport hbump).exists_bound_of_continuous hf₀2.continuous
  have hAf0' : ∀ z, |f₀ z| ≤ Af0 := fun z => by rw [← Real.norm_eq_abs]; exact hAf0 z
  have hΛ : LipschitzWith (Real.toNNReal H₁) f₀ :=
    lipschitzWith_of_nnnorm_fderiv_le (hf₀2.differentiable (by norm_num)) fun z => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hH₁]; exact hf1 z
  -- (4) self-forces
  obtain ⟨σS, hσS, hσS0, σ₂, σ₃, hSev⟩ := exact_picSelf hs0 hζ hq0 hβ hrate
  -- (5) weights
  have hWev : ∀ᶠ N : ℕ in atTop, ∑ j, gridWeight (count β q N) (side β N q) j = 1 :=
    (eventually_gt_atTop (0:ℕ)).mono fun _ hN => sum_gridWeight hN
  -- (6) constants, in the order of C-2
  obtain ⟨C, hC0, hglob⟩ := pic_global hd1 hs0 hsd hT0 hAE
  obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ' : ℝ, ℓ' = Real.exp (max 1 (1 + AE + 1) * Tst) := ⟨_, rfl⟩
  obtain ⟨fc0, hfc0⟩ : ∃ x : ℝ, x = fieldConst d s (Rf + 1) := ⟨_, rfl⟩
  obtain ⟨fc1, hfc1⟩ : ∃ x : ℝ, x = fieldConst d s (Rf + 1 + 1) := ⟨_, rfl⟩
  obtain ⟨eG, heG⟩ : ∃ x : ℝ, x = Real.exp ((1 + (1 + AE + 1)) * Tst) := ⟨_, rfl⟩
  have hℓ'0 : 0 ≤ ℓ' := hℓ' ▸ (Real.exp_pos _).le
  have hfc00 : 0 ≤ fc0 := hfc0 ▸ fieldConst_nonneg hsd _
  have hfc10 : 0 ≤ fc1 := hfc1 ▸ fieldConst_nonneg hsd _
  obtain ⟨Kc, hKc⟩ : ∃ x : ℝ, x = (2 * ℓ * (1 + AE) * ℓ * Af + 2 * Af) * fc1 + 2 * Af * fc0 := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ x : ℝ, x = A₂ + H₂ * ℓ' * ℓ' * fc0 + 1 := ⟨_, rfl⟩
  obtain ⟨a₃, ha₃⟩ : ∃ x : ℝ, x = A₃ + H₃ * ℓ' ^ 3 * fc1 + 2 * (H₂ * ℓ' * ℓ') * fc0 + 3 := ⟨_, rfl⟩
  have hP2 : 0 ≤ H₂ * ℓ' * ℓ' * fc0 := mul_nonneg (mul_nonneg (mul_nonneg hH₂ hℓ'0) hℓ'0) hfc00
  have hP3 : 0 ≤ H₃ * ℓ' ^ 3 * fc1 := mul_nonneg (mul_nonneg hH₃ (pow_nonneg hℓ'0 3)) hfc10
  have hA₂a : A₂ ≤ a₂ := by rw [ha₂]; linarith
  have hA₃a : A₃ ≤ a₃ := by rw [ha₃]; linarith
  have ha₂0 : 0 ≤ a₂ := hA₂0.trans hA₂a
  have ha₃0 : 0 ≤ a₃ := hA₃0.trans hA₃a
  obtain ⟨X1, hX1⟩ : ∃ x : ℝ, x = H₁ * C * (σ₂ + a₂) * fc0 := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ x : ℝ, x = 3 * H₂ * ℓ' * C * (σ₂ + a₂) * fc1 := ⟨_, rfl⟩
  obtain ⟨X3, hX3⟩ : ∃ x : ℝ, x = H₁ * C * ((σ₃ + a₃) + (σ₂ + a₂) ^ 2) * fc1 := ⟨_, rfl⟩
  obtain ⟨X5, hX5⟩ : ∃ x : ℝ, x = H₁ * fc0 * eG := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ x : ℝ, x = 3 + 2 * AE + 2 * |Kc| + 2 * |X1| + |X2| + |X3| + |X5| + 1 := ⟨_, rfl⟩
  have hKa := abs_nonneg Kc
  have h1a := abs_nonneg X1
  have h2a := abs_nonneg X2
  have h3a := abs_nonneg X3
  have h5a := abs_nonneg X5
  have hb0 : 0 < b := by rw [hb]; linarith
  have hb3 : 3 + AE + AE ≤ b := by rw [hb]; linarith
  have hbK : 2 * Kc ≤ b - (2 + AE + AE) := by rw [hb]; linarith [le_abs_self Kc]
  have hb1 : 2 * X1 / b ≤ 1 := (div_le_one hb0).2 (by rw [hb]; linarith [le_abs_self X1])
  have hb1' : X1 / b ≤ 1 := (div_le_one hb0).2 (by rw [hb]; linarith [le_abs_self X1])
  have hb2 : X2 / b ≤ 1 := (div_le_one hb0).2 (by rw [hb]; linarith [le_abs_self X2])
  have hbX3 : X3 / b ≤ 1 := (div_le_one hb0).2 (by rw [hb]; linarith [le_abs_self X3])
  have hb5 : X5 < b := by rw [hb]; linarith [le_abs_self X5]
  -- the order-2 and order-(2,1) conditions of 2i, with `∑ |ω| = 1`
  have hcond2 : 1 * ((H₂ * Real.exp (max 1 (1 + AE + 1) * Tst) * Real.exp (max 1 (1 + AE + 1) * Tst) +
      H₁ * (C * (σ₂ + a₂) / b)) * fieldConst d s (Rf + 1)) ≤ a₂ := by
    rw [← hℓ', ← hfc0]
    have e : 1 * ((H₂ * ℓ' * ℓ' + H₁ * (C * (σ₂ + a₂) / b)) * fc0) = H₂ * ℓ' * ℓ' * fc0 + X1 / b := by
      rw [hX1]; ring
    rw [e, ha₂]
    linarith
  have hcond3 : 1 * ((H₃ * Real.exp (max 1 (1 + AE + 1) * Tst) ^ 3 +
          3 * H₂ * Real.exp (max 1 (1 + AE + 1) * Tst) * (C * (σ₂ + a₂) / b) +
          H₁ * (C * ((σ₃ + a₃) + (σ₂ + a₂) ^ 2) / b)) * fieldConst d s (Rf + 1 + 1) +
        2 * (H₂ * Real.exp (max 1 (1 + AE + 1) * Tst) * Real.exp (max 1 (1 + AE + 1) * Tst) +
          H₁ * (C * (σ₂ + a₂) / b)) * fieldConst d s (Rf + 1)) ≤ a₃ := by
    rw [← hℓ', ← hfc1, ← hfc0]
    have e : 1 * ((H₃ * ℓ' ^ 3 + 3 * H₂ * ℓ' * (C * (σ₂ + a₂) / b) +
          H₁ * (C * ((σ₃ + a₃) + (σ₂ + a₂) ^ 2) / b)) * fc1 +
        2 * (H₂ * ℓ' * ℓ' + H₁ * (C * (σ₂ + a₂) / b)) * fc0) =
        H₃ * ℓ' ^ 3 * fc1 + 2 * (H₂ * ℓ' * ℓ') * fc0 + X2 / b + X3 / b + 2 * X1 / b := by
      rw [hX1, hX2, hX3]; ring
    rw [e, ha₃]
    linarith
  have hcondΛ : 1 * (((Real.toNNReal H₁ : ℝ≥0) : ℝ) * fieldConst d s (Rf + 1)) *
      Real.exp ((1 + (1 + AE + 1)) * Tst) < b := by
    rw [← hfc0, ← heG, Real.coe_toNNReal _ hH₁, one_mul, ← hX5]
    exact hb5
  -- smallness of `σS N` (the last choice, `N₀`)
  have hl1 : Tendsto (fun N => (σS N + σS N) * Real.exp (b * Tst)) atTop
      (𝓝 ((0 + 0) * Real.exp (b * Tst))) := (hσS.add hσS).mul_const _
  rw [show ((0 : ℝ) + 0) * Real.exp (b * Tst) = 0 by ring] at hl1
  have hl2 : Tendsto (fun N => ℓ * ((1 + AE) * ℓ * (σS N + σS N) * Real.exp (b * Tst))) atTop
      (𝓝 (ℓ * ((1 + AE) * ℓ * (0 + 0) * Real.exp (b * Tst)))) :=
    (((hσS.add hσS).const_mul ((1 + AE) * ℓ)).mul_const _).const_mul ℓ
  rw [show ℓ * ((1 + AE) * ℓ * ((0 : ℝ) + 0) * Real.exp (b * Tst)) = 0 by ring] at hl2
  have hev : ∀ᶠ N in atTop,
      PicSelf ζ (fun i : Fin N => selfForce s q hq (count β q N) (side β N q i)) (σS N) σ₂ σ₃ ∧
      (∑ j, gridWeight (count β q N) (side β N q) j = 1) ∧ σS N < 1 ∧
      (σS N + σS N) * Real.exp (b * Tst) < 1 ∧
      ℓ * ((1 + AE) * ℓ * (σS N + σS N) * Real.exp (b * Tst)) < 1 / 2 :=
    hSev.and (hWev.and ((hσS.eventually (gt_mem_nhds zero_lt_one)).and
      ((hl1.eventually (gt_mem_nhds zero_lt_one)).and (hl2.eventually (gt_mem_nhds one_half_pos)))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hSf, hW, hσ1, hsm1, hsm2⟩ := hN₀ N hN
  have hWa : (∑ j, |gridWeight (count β q N) (side β N q) j|) = 1 := (sum_abs_gridWeight (count β q N) (side β N q)).trans hW
  have hσ0 := hσS0 N
  have hF0 := F0_mem (σ := σS N) (a₂ := a₂) (a₃ := a₃) (b := b) hT0 hσ0 hb0.le hA₂0 hA₃0 hA₂a hA₃a hEc2 hEd2
    hEd3 hEcont
  have hclose : (∑ j, |gridWeight (count β q N) (side β N q) j|) * ((2 * ℓ * (1 + AE) * ℓ * Af + 2 * Af) *
      fieldConst d s (Rf + 1 + 1) + 2 * Af * fieldConst d s (Rf + 1)) * (σS N + σS N) ≤
      σS N * (b - (2 + AE + AE)) := by
    rw [hWa, ← hfc1, ← hfc0, ← hKc]
    calc 1 * Kc * (σS N + σS N) = σS N * (2 * Kc) := by ring
      _ ≤ σS N * (b - (2 + AE + AE)) := mul_le_mul_of_nonneg_left hbK hσ0
  obtain ⟨Ψ, hid, hcomp, hcont, hode, hreg⟩ := hglob (gridWeight (count β q N) (side β N q)) hR hSf hf₀2 hf₀0 hf1 hf2 hH₃ hf3
    hΛ hAf0' hW hσ0 ha₂0 ha₃0 hσ1.le hb3 hsm1.le hsm2.le hclose (by rw [hWa]; exact hcond2)
    (by rw [hWa]; exact hcond3) (by rw [hWa]; exact hcondΛ) hF0
  exact ⟨Ψ, ⟨hid, hcomp, hcont, hode, hreg⟩⟩

end KineticRiesz.Pro.EqualGrid
