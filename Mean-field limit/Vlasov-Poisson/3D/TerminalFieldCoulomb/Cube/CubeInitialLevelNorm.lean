import Mathlib
import TerminalFieldCoulomb.Cube.CubeInitialExpMass
import TerminalFieldCoulomb.Hierarchy.JLimitUnif
import TerminalFieldCoulomb.Cube.CubeLqFamily

namespace TerminalFieldCoulomb.Cube

open Set MeasureTheory Filter
open scoped NNReal
open TerminalFieldCoulomb.Prep TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Prescribed
universe u
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence

/-- Pull a constant out of the omitted-label weight: `H_k[c w] = c^m H_k[w]`. -/
theorem markedMarginal_const_mul_weight (k m : ℕ) (G : PS (k + m) → ℝ) (w : Phase1 → ℝ) (c : ℝ)
    (Zk : Fin k → Phase1) :
    markedMarginal k m G (fun z => c * w z) Zk = c ^ m * markedMarginal k m G w Zk := by
  unfold markedMarginal
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun Z' => ?_)
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- Homogeneity of the level norm in the weight. -/
theorem levelNormQ_const_mul_weight_rpow {N : ℕ} (Gp : Space → ℝ) {q : ℝ} (hq : 0 < q)
    (G : PS N → ℝ) (w : Phase1 → ℝ) {c : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : k ≤ N) :
    levelNormQ N Gp q G (fun z => c * w z) k ^ (1 / q) =
      c ^ (N - k) * levelNormQ N Gp q G w k ^ (1 / q) := by
  unfold levelNormQ
  simp only [hk, ↓reduceDIte]
  have e : ∀ Z : Fin k → Phase1, ‖retWeight N Gp Z *
      markedMarginalCast k (N - k) (Nat.add_sub_cancel' hk) G (fun z => c * w z) Z‖ ^ q =
      (c ^ (N - k)) ^ q * ‖retWeight N Gp Z *
      markedMarginalCast k (N - k) (Nat.add_sub_cancel' hk) G w Z‖ ^ q := fun Z => by
    unfold markedMarginalCast
    rw [markedMarginal_const_mul_weight]
    rw [show retWeight N Gp Z * (c ^ (N - k) * markedMarginal k (N - k)
        (fun z => G (castPS (Nat.add_sub_cancel' hk) z)) w Z) =
        c ^ (N - k) * (retWeight N Gp Z * markedMarginal k (N - k)
        (fun z => G (castPS (Nat.add_sub_cancel' hk) z)) w Z) by ring, norm_mul,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _), Real.norm_of_nonneg (pow_nonneg hc _)]
  simp_rw [e]
  rw [integral_const_mul, Real.mul_rpow (by positivity) (integral_nonneg fun _ => by positivity),
    ← Real.rpow_mul (pow_nonneg hc _), mul_one_div_cancel hq.ne', Real.rpow_one]

/-- Change of variables `Phase1 → Phase` (the identity map `toPhaseL`). -/
theorem integral_comp_toPhaseL (g : Phase → ℝ) :
    ∫ z : Phase1, g (toPhaseL z) = ∫ z : Phase, g z :=
  (WithLp.volume_preserving_toLp Space Space).integral_comp
    (MeasurableEquiv.toLp 2 (Space × Space)).measurableEmbedding g

theorem integrable_comp_toPhaseL_iff (g : Phase → ℝ) :
    Integrable (fun z : Phase1 => g (toPhaseL z)) ↔ Integrable g :=
  (WithLp.volume_preserving_toLp Space Space).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Space × Space)).measurableEmbedding

/-- **Initial level norms with the exponential weight** (the corresponding source passage): for the prepared density and the
level-zero weight `w(0) = e^{d(u - m)}`, `m = ∫ f₀ u`, with `u` continuous, `|u| ≤ B`,
`2 |d| B ≤ 1`, and `Z = ∫ f₀ w(0)` (so `Z ≥ 1`):
`M_k(0) = ‖P_k H_k(0)‖_q ≤ 2 Z^N C₀^k e^{16 R}`, `C₀ = initConstBd Lx r Mf`
(the excess-cut level `Lx` of `η`; `levelNormQ_prepared_init_le_GL_of_bounds`). -/
theorem levelNormQ_prepared_init_exp_weight_le {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    {Lx : ℝ} (hLx : 0 ≤ Lx) {r Mf : ℝ} (hr : ∀ z, f₀ z ≠ 0 → ‖z‖ ≤ r) (hMf : ∀ z, f₀ z ≤ Mf)
    {u : Phase → ℝ} (hu : Continuous u) {B : ℝ} (hB : ∀ z, |u z| ≤ B) {S : ℝ}
    (hS : ∫ z, |u z| ^ 2 * f₀ z ≤ S) {d : ℝ} (hd : 2 * |d| * B ≤ 1)
    {q : ℝ} (hq : 1 ≤ q) (ψ : Space → ℝ) (ζ a : ℝ) (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ)
    (hζa : ζ < a) (η χ : ℝ → ℝ) (R p : ℝ) (N : ℕ) (hη : IsExcessCut η Lx) (hχ : IsAcceptCut χ)
    (hR : 0 < R) (hN : 1 ≤ N) (hp : 1 / 2 ≤ p) {k : ℕ} (hk : k ≤ N) :
    levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
        (preparedDensityPS χ η R p f₀)
        (fun z : Phase1 => Real.exp (d * (u (toPhaseL z) - ∫ y, f₀ y * u y))) k ^ (1 / q) ≤
      2 * (∫ z, f₀ z * Real.exp (d * (u z - ∫ y, f₀ y * u y))) ^ N *
        initConstBd Lx r Mf ^ k * Real.exp (16 * R) := by
  obtain ⟨hint, hZ1, -⟩ := centered_exp_mean_bounds hf₀ hu hB hS hd
  set Z := ∫ z, f₀ z * Real.exp (d * (u z - ∫ y, f₀ y * u y)) with hZ
  have hZ0 : 0 < Z := by linarith
  set w : Phase1 → ℝ := fun z => Real.exp (d * (u (toPhaseL z) - ∫ y, f₀ y * u y)) with hw
  have hwc : Continuous w := by
    simp only [hw]; fun_prop
  have hint1 : Integrable (fun z : Phase1 => f₀ (toPhaseL z) * w z) :=
    (integrable_comp_toPhaseL_iff (fun z => f₀ z * Real.exp (d * (u z - ∫ y, f₀ y * u y)))).2 hint
  have hZ1' : ∫ z : Phase1, f₀ (toPhaseL z) * w z = Z :=
    integral_comp_toPhaseL (fun z => f₀ z * Real.exp (d * (u z - ∫ y, f₀ y * u y)))
  set w' : Phase1 → ℝ := fun z => Z⁻¹ * w z with hw'
  have hw'c : Measurable w' := (continuous_const.mul hwc).measurable
  have hw'0 : ∀ z, 0 ≤ w' z := fun z => mul_nonneg (inv_nonneg.2 hZ0.le) (Real.exp_pos _).le
  have hint' : Integrable (fun z : Phase1 => f₀ (toPhaseL z) * w' z) := by
    have := hint1.const_mul Z⁻¹
    refine this.congr (Eventually.of_forall fun z => ?_)
    simp only [hw']; ring
  have hnorm : ∫ z : Phase1, f₀ (toPhaseL z) * w' z = 1 := by
    have : (fun z : Phase1 => f₀ (toPhaseL z) * w' z) = fun z => Z⁻¹ * (f₀ (toPhaseL z) * w z) := by
      funext z; simp only [hw']; ring
    rw [this, integral_const_mul, hZ1', inv_mul_cancel₀ hZ0.ne']
  have hmain := levelNormQ_prepared_init_le_GL_of_bounds hf₀ hLx hr hMf q hq ψ ζ a hψ hζ hζa η χ R p
    N w' hη hχ hR hN hp hw'c hw'0 hint' hnorm k hk
  have hhom := levelNormQ_const_mul_weight_rpow (N := N)
    (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) (by linarith : 0 < q)
    (preparedDensityPS χ η R p f₀) w' (c := Z) hZ0.le hk
  have hw'' : (fun z => Z * w' z) = w := by
    funext z; simp only [hw']; field_simp
  rw [hw''] at hhom
  rw [hhom]
  have hZN : Z ^ (N - k) ≤ Z ^ N := pow_le_pow_right₀ hZ1 (Nat.sub_le N k)
  have h1 := hmain.1
  calc Z ^ (N - k) * levelNormQ N _ q (preparedDensityPS χ η R p f₀) w' k ^ (1 / q)
      ≤ Z ^ (N - k) * (2 * initConstBd Lx r Mf ^ k * Real.exp (16 * R)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ Z ^ N * (2 * initConstBd Lx r Mf ^ k * Real.exp (16 * R)) :=
        mul_le_mul_of_nonneg_right hZN (by have := initConstBd_nonneg Lx r Mf hLx; positivity)
    _ = _ := by ring

/-- **`M_k(0) ≤ C e^{16R} C₀^k` for the cube mark** (the corresponding source passage).  At the cube scales (`a = aC N ν`,
`d = ± dC N ν`, `2 C_h e^{-7L/8} ≤ 1`, `L = Lc N ν ≥ 0`) and the level-zero mark
`w(0) = cubeExpMark d m (cubeGp ..) 0` with `m = ∫ f₀ u(0)`,
`‖P_k H_k(0)‖_q ≤ 2 e^{C} C₀^k e^{16 R}` with `C₀ = initConstBd Lx r Mf` (excess-cut level `Lx`
of `η`, fixed and independent of `R`, `N`, the cube `L`), for every `k ≤ N`, `q ≥ 1`.
`C, C_h` depend only on `T`, `f₀`, `ψ`, `M`, `B`. -/
theorem cube_initial_level_norm_le {T : ℝ} {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    {Lx : ℝ} (hLx : 0 ≤ Lx) {r Mf : ℝ} (hr : ∀ z, f₀ z ≠ 0 → ‖z‖ ≤ r) (hMf : ∀ z, f₀ z ≤ Mf)
    {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) (M B : ℝ) (hB : 0 ≤ B) :
    ∃ C Ch : ℝ, 0 ≤ C ∧ 0 ≤ Ch ∧ ∀ {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂)
      [IsProbabilityMeasure P₂] (Bm : ℝ≥0 → Ω₂ → Space), IsBrownian3 P₂ Bm →
      ∀ (ρ : Space → ℝ) (E : ℝ → Space → Space) (DE' : ℝ → Space → Space →L[ℝ] Space),
      IsC1SpaceField (spaceMollify ρ E) DE' →
      (∀ r x, ‖spaceMollify ρ E r x‖ ≤ M) → (∀ r x, ‖DE' r x‖ ≤ B) →
      ∀ (N : ℕ) (ν : ℝ), 1 ≤ N → 0 < ν → ν ≤ 1 → aC N ν < 1 → 0 ≤ Lc N ν →
      ∀ t ∈ Icc 0 T, ∀ (x : Space) (ℓ : Fin 3) (d : ℝ), (d = dC N ν ∨ d = -dC N ν) →
        2 * Ch * Real.exp (-(7 * Lc N ν / 8)) ≤ 1 →
      ∀ m0 : ℝ, m0 = ∫ y, f₀ y * presTransition P₂ Bm ν (spaceMollify ρ E) 0 t
          (testH ψ (aC N ν) x ℓ) y →
      ∀ {q : ℝ}, 1 ≤ q → ∀ (ζ : ℝ), 0 < ζ → ζ < aC N ν →
      ∀ (η χ : ℝ → ℝ) (R p : ℝ), IsExcessCut η Lx → IsAcceptCut χ → 0 < R → 1 / 2 ≤ p →
      ∀ k ≤ N,
        levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ (aC N ν) x) q
            (preparedDensityPS χ η R p f₀)
            (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ (aC N ν) x ℓ t) 0) k ^ (1 / q) ≤
          2 * Real.exp C * initConstBd Lx r Mf ^ k * Real.exp (16 * R) := by
  obtain ⟨C, Ch, hC0, hCh0, H⟩ := cube_initial_exp_mass_le_param.{u} (T := T) hf₀ hψ M B hB
  refine ⟨C, Ch, hC0, hCh0, ?_⟩
  intro Ω₂ _ P₂ _ Bm hBm ρ E DE' hE hM hDE N ν hN hν hν1 ha1 hL t ht x ℓ d hd hsm m0 hm0 q hq ζ
    hζ hζa η χ R p hη hχ hR hp k hk
  obtain ⟨hc, hb, hS, H'⟩ := H P₂ Bm hBm (spaceMollify ρ E) DE' hE hM hDE N ν hN hν hν1 ha1 t ht x ℓ
    d hd
  obtain ⟨-, hZN⟩ := H' hsm
  have hsm' : 2 * |d| * (Ch * (aC N ν ^ 2)⁻¹) ≤ 1 := by
    have hdd := abs_d_mul_inv_sq (N := N) (ν := ν) hN hd
    have : 2 * |d| * (Ch * (aC N ν ^ 2)⁻¹) = 2 * Ch * (|d| * (aC N ν ^ 2)⁻¹) := by ring
    rw [this, hdd]; exact hsm
  have hmain := levelNormQ_prepared_init_exp_weight_le hf₀ hLx hr hMf hc hb hS
    (S := C / aC N ν) hsm' hq ψ ζ (aC N ν) hψ hζ hζa η χ R p N hη hχ hR hN hp hk
  have hw : cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ (aC N ν) x ℓ t) 0 = fun z : Phase1 =>
      Real.exp (d * (presTransition P₂ Bm ν (spaceMollify ρ E) 0 t (testH ψ (aC N ν) x ℓ)
        (toPhaseL z) - ∫ y, f₀ y * presTransition P₂ Bm ν (spaceMollify ρ E) 0 t
          (testH ψ (aC N ν) x ℓ) y)) := by
    funext z; simp only [cubeExpMark, cubeGp, hm0]
  rw [hw]
  refine hmain.trans ?_
  have hexp : Real.exp (C * Real.exp (-Lc N ν)) ≤ Real.exp C := Real.exp_le_exp.2 (by
    have : Real.exp (-Lc N ν) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith)
  have hZ : (∫ z, f₀ z * Real.exp (d * (presTransition P₂ Bm ν (spaceMollify ρ E) 0 t
      (testH ψ (aC N ν) x ℓ) z - ∫ y, f₀ y * presTransition P₂ Bm ν (spaceMollify ρ E) 0 t
        (testH ψ (aC N ν) x ℓ) y))) ^ N ≤ Real.exp C := hZN.trans hexp
  have h0 := initConstBd_nonneg Lx r Mf hLx
  calc _ ≤ 2 * Real.exp C * initConstBd Lx r Mf ^ k * Real.exp (16 * R) := by
        gcongr
    _ = _ := rfl

end TerminalFieldCoulomb.Cube
