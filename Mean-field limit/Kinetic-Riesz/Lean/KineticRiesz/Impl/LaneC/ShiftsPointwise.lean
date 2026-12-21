module

public import KineticRiesz.Impl.LaneC.ShiftsDefs
public import KineticRiesz.Impl.LaneC.LemPairAux
public import KineticRiesz.Impl.LaneC.LemPairVar
public import KineticRiesz.Frozen.Shared.KernelBounds
public import KineticRiesz.Frozen.LaneC.Sec2.Kr
public import KineticRiesz.Impl.LaneC.LemFieldderKsharp
public import KineticRiesz.Impl.LaneC.LemFieldderKbound

/-!
# S1b (eq:J, l.1880): quantitative bounds for the dyadic pieces `K_L`, uniform in `L ≤ r₀`

`|K_L| ≤ A L^{-α}`, `|∇K_L| ≤ A L^{-α-1}`, and both vanish off `L/2 ≤ |y| ≤ 2L`; here `1 + s ≤ α`
(the source's increased exponent, l.1137).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.ShiftsAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2

variable {d : ℕ}

/-- `L^{-p} ≤ r₀^{q-p} L^{-q}` for `0 < L ≤ r₀`, `p ≤ q`. -/
theorem rpow_neg_le_of_le {L r₀ p q : ℝ} (hL : 0 < L) (hLr : L ≤ r₀) (hpq : p ≤ q) :
    L ^ (-p) ≤ r₀ ^ (q - p) * L ^ (-q) := by
  have h1 : L ^ (-p) = L ^ (q - p) * L ^ (-q) := by
    rw [← Real.rpow_add hL]; ring_nf
  rw [h1]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hL.le hLr (by linarith))
    (Real.rpow_nonneg hL.le _)

/-- Kernel derivative bounds on `|y| ≥ L/2`, converted to `L^{-(α+j)}`. -/
theorem kernel_deriv_le_alpha {K : Pos d → Pos d} {s CK : ℝ} (hd : 2 ≤ d) (hs : 0 ≤ s)
    (hK : KernelBounds s CK K) {α r₀ : ℝ} (hαs : 1 + s ≤ α) (hr₀ : 0 < r₀) (j : ℕ) (hj : j ≤ 2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ L : ℝ, 0 < L → L ≤ r₀ → ∀ y : Pos d, L / 2 ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ j K y‖ ≤ A * L ^ (-(α + j)) := by
  have hCK : 0 ≤ CK := by
    let e : Pos d := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he : ‖e‖ = 1 := by simp [e]
    exact (norm_nonneg _).trans ((hK 0 (Nat.zero_le _)).2 e he.ge)
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  refine ⟨CK * (2 ^ (1 + s + j) * r₀ ^ (α - 1 - s) + r₀ ^ (α + j)), by positivity,
    fun L hL hLr y hy => ?_⟩
  have hyp : 0 < ‖y‖ := lt_of_lt_of_le (by positivity) hy
  have hp1 : L ^ (-(1 + s + j)) ≤ r₀ ^ (α - 1 - s) * L ^ (-(α + j)) := by
    have := rpow_neg_le_of_le hL hLr (show 1 + s + j ≤ α + j by linarith)
    rwa [show α + j - (1 + s + j) = α - 1 - s by ring] at this
  have hp0 : 1 ≤ r₀ ^ (α + j) * L ^ (-(α + j)) := by
    have := rpow_neg_le_of_le hL hLr (show (0 : ℝ) ≤ α + j by linarith)
    simpa using this
  have hL2 : (L / 2) ^ (-(1 + s + j)) = 2 ^ (1 + s + j) * L ^ (-(1 + s + j)) := by
    rw [Real.div_rpow hL.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      div_eq_mul_inv, inv_inv]; ring
  by_cases hy1 : ‖y‖ ≤ 1
  · have h := (hK j hj).1 y hyp hy1
    have hmono : ‖y‖ ^ (-(1 + s + j)) ≤ (L / 2) ^ (-(1 + s + j)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hy (by linarith)
    calc ‖iteratedFDeriv ℝ j K y‖ ≤ CK * ‖y‖ ^ (-(1 + s + j)) := h
      _ ≤ CK * (2 ^ (1 + s + j) * (r₀ ^ (α - 1 - s) * L ^ (-(α + j)))) := by
          rw [hL2] at hmono
          gcongr
          exact hmono.trans (mul_le_mul_of_nonneg_left hp1 (by positivity))
      _ ≤ _ := by
          have : 0 ≤ r₀ ^ (α + j) * L ^ (-(α + j)) := by positivity
          nlinarith [mul_nonneg hCK this, Real.rpow_nonneg hL.le (-(α + j))]
  · push Not at hy1
    calc ‖iteratedFDeriv ℝ j K y‖ ≤ CK := (hK j hj).2 y hy1.le
      _ ≤ CK * (r₀ ^ (α + j) * L ^ (-(α + j))) := le_mul_of_one_le_right hCK hp0
      _ ≤ _ := by
          have : 0 ≤ 2 ^ (1 + s + j) * r₀ ^ (α - 1 - s) * L ^ (-(α + j)) := by positivity
          nlinarith [mul_nonneg hCK this]

/-- `K_L` vanishes near `y` when `|y| < L/2`. -/
theorem Kr_eventually_zero_near {K : Pos d → Pos d} {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {L : ℝ}
    (hL : 0 < L) {y : Pos d} (hy : ‖y‖ < L / 2) : Kr K χ L =ᶠ[𝓝 y] fun _ => 0 := by
  have hopen : IsOpen {y' : Pos d | ‖y'‖ < L / 2} := isOpen_lt continuous_norm continuous_const
  filter_upwards [hopen.mem_nhds hy] with y' hy'
  unfold Kr
  split_ifs with h
  · rfl
  · have h1 : ‖L⁻¹ • y'‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hL, inv_mul_lt_iff₀ hL]
      have hy'' : ‖y'‖ < L / 2 := hy'; linarith
    have h2 : ‖(2 / L) • y'‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_eq_mul_div,
        div_lt_one hL]
      have hy'' : ‖y'‖ < L / 2 := hy'; linarith
    rw [hχ.2.2.2.1 _ h1, hχ.2.2.2.1 _ h2, sub_self, zero_smul]

/-- `K_L` vanishes near `y` when `|y| > 2L`. -/
theorem Kr_eventually_zero_far {K : Pos d → Pos d} {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {L : ℝ}
    (hL : 0 < L) {y : Pos d} (hy : 2 * L < ‖y‖) : Kr K χ L =ᶠ[𝓝 y] fun _ => 0 := by
  have hopen : IsOpen {y' : Pos d | 2 * L < ‖y'‖} := isOpen_lt continuous_const continuous_norm
  filter_upwards [hopen.mem_nhds hy] with y' hy'
  exact LemPairAux.Kr_eq_zero_of_far hχ hL y' hy'

/-- Derivative of `y ↦ χ(c • y)`, with norm `≤ M |c|`. -/
theorem chi_comp_smul_hasFDerivAt {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {M : ℝ}
    (hM : ∀ x, ‖fderiv ℝ χ x‖ ≤ M) (c : ℝ) (y : Pos d) :
    ∃ D : Pos d →L[ℝ] ℝ, HasFDerivAt (fun y' => χ (c • y')) D y ∧ ‖D‖ ≤ M * |c| := by
  have hχd : ContDiff ℝ 1 χ := hχ.1.of_le (by exact_mod_cast le_top)
  have h := ((hχd.differentiable one_ne_zero) (c • y)).hasFDerivAt.comp y
    ((hasFDerivAt_id y).const_smul c)
  refine ⟨_, h, ?_⟩
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hn : ‖c • ContinuousLinearMap.id ℝ (Pos d)‖ ≤ |c| := by
    refine (norm_smul_le c (ContinuousLinearMap.id ℝ (Pos d))).trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  exact mul_le_mul (hM _) hn (norm_nonneg _) ((norm_nonneg _).trans (hM 0))

/-- **Quantitative `K_L` bounds** (uniform in `0 < L ≤ r₀`): `|K_L| ≤ A L^{-α}`,
`|∇K_L| ≤ A L^{-α-1}`, and both vanish off `L/2 ≤ |y| ≤ 2L`. -/
theorem Kr_quant {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ} (hd : 2 ≤ d) (hs : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (hK : KernelBounds s CK K) (hχ : IsRadialCutoff χ)
    {α r₀ : ℝ} (hαs : 1 + s ≤ α) (hr₀ : 0 < r₀) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ L : ℝ, 0 < L → L ≤ r₀ → ∀ y : Pos d,
      ‖Kr K χ L y‖ ≤ A * L ^ (-α) ∧ ‖fderiv ℝ (Kr K χ L) y‖ ≤ A * L ^ (-(α + 1)) ∧
      ((‖y‖ < L / 2 ∨ 2 * L < ‖y‖) → Kr K χ L y = 0 ∧ fderiv ℝ (Kr K χ L) y = 0) := by
  obtain ⟨A0, hA0, h0⟩ := kernel_deriv_le_alpha hd hs hK hαs hr₀ 0 (by norm_num)
  obtain ⟨A1, hA1, h1⟩ := kernel_deriv_le_alpha hd hs hK hαs hr₀ 1 (by norm_num)
  obtain ⟨Mχ, hMχ0, -, hMχ, -⟩ := LemPairAux.chi_data hχ
  refine ⟨A0 + A1 + 3 * Mχ * A0, by positivity, fun L hL hLr y => ?_⟩
  have hvan : (‖y‖ < L / 2 ∨ 2 * L < ‖y‖) → Kr K χ L y = 0 ∧ fderiv ℝ (Kr K χ L) y = 0 := by
    intro hy
    have hev : Kr K χ L =ᶠ[𝓝 y] fun _ => 0 := by
      rcases hy with hy | hy
      · exact Kr_eventually_zero_near hχ hL hy
      · exact Kr_eventually_zero_far hχ hL hy
    exact ⟨hev.eq_of_nhds, by rw [hev.fderiv_eq]; exact fderiv_const_apply _⟩
  have hLα : 0 ≤ L ^ (-α) := Real.rpow_nonneg hL.le _
  have hLα1 : 0 ≤ L ^ (-(α + 1)) := Real.rpow_nonneg hL.le _
  by_cases hy : L / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * L
  · obtain ⟨hyl, hyu⟩ := hy
    have hy0 : y ≠ 0 := by
      intro h; rw [h, norm_zero] at hyl; linarith
    have hK0 : ‖K y‖ ≤ A0 * L ^ (-α) := by
      have := h0 L hL hLr y hyl
      simpa [norm_iteratedFDeriv_zero] using this
    have hK1 : ‖fderiv ℝ K y‖ ≤ A1 * L ^ (-(α + 1)) := by
      have := h1 L hL hLr y hyl
      simpa [norm_iteratedFDeriv_one] using this
    set c : Pos d → ℝ := fun y' => χ (L⁻¹ • y') - χ ((2 / L) • y')
    have hc1 : |c y| ≤ 1 := LemPairAux.chi_sub_le_one hχ _ _
    obtain ⟨D1, hD1, hD1n⟩ := chi_comp_smul_hasFDerivAt hχ hMχ L⁻¹ y
    obtain ⟨D2, hD2, hD2n⟩ := chi_comp_smul_hasFDerivAt hχ hMχ (2 / L) y
    have hKd : HasFDerivAt K (fderiv ℝ K y) y :=
      ((hKreg.differentiableOn (by norm_num)).differentiableAt
        (isOpen_compl_singleton.mem_nhds hy0)).hasFDerivAt
    have hprod := (hD1.sub hD2).smul hKd
    have hev : Kr K χ L =ᶠ[𝓝 y] fun y' => c y' • K y' := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hy0] with y' hy'
      simp [Kr, c, show y' ≠ 0 from hy']
    have hder : fderiv ℝ (Kr K χ L) y =
        c y • fderiv ℝ K y + (D1 - D2).smulRight (K y) := by
      rw [hev.fderiv_eq]; exact hprod.fderiv
    have hval : Kr K χ L y = c y • K y := hev.eq_of_nhds
    have hDn : ‖D1 - D2‖ ≤ 3 * Mχ * L⁻¹ := by
      refine (norm_sub_le _ _).trans ?_
      rw [abs_of_pos (inv_pos.2 hL), abs_of_pos (by positivity : (0 : ℝ) < 2 / L)] at *
      have : Mχ * (2 / L) = 2 * Mχ * L⁻¹ := by ring
      linarith
    have hLinv : L⁻¹ * L ^ (-α) = L ^ (-(α + 1)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hL]; ring_nf
    refine ⟨?_, ?_, hvan⟩
    · rw [hval, norm_smul, Real.norm_eq_abs]
      calc |c y| * ‖K y‖ ≤ 1 * (A0 * L ^ (-α)) :=
            mul_le_mul hc1 hK0 (norm_nonneg _) zero_le_one
        _ ≤ (A0 + A1 + 3 * Mχ * A0) * L ^ (-α) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_right (by nlinarith) hLα
    · rw [hder]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply]
      have e1 : |c y| * ‖fderiv ℝ K y‖ ≤ A1 * L ^ (-(α + 1)) := by
        calc |c y| * ‖fderiv ℝ K y‖ ≤ 1 * (A1 * L ^ (-(α + 1))) :=
              mul_le_mul hc1 hK1 (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
      have e2 : ‖D1 - D2‖ * ‖K y‖ ≤ 3 * Mχ * A0 * L ^ (-(α + 1)) := by
        calc ‖D1 - D2‖ * ‖K y‖ ≤ (3 * Mχ * L⁻¹) * (A0 * L ^ (-α)) :=
              mul_le_mul hDn hK0 (norm_nonneg _) (by positivity)
          _ = 3 * Mχ * A0 * (L⁻¹ * L ^ (-α)) := by ring
          _ = _ := by rw [hLinv]
      nlinarith
  · have hy' : ‖y‖ < L / 2 ∨ 2 * L < ‖y‖ := by
      by_contra h; push Not at h; exact hy ⟨h.1, h.2⟩
    obtain ⟨h1, h2⟩ := hvan hy'
    refine ⟨?_, ?_, hvan⟩
    · rw [h1, norm_zero]; positivity
    · rw [h2, norm_zero]; positivity

/-- `χ` is locally constant on the open unit ball, so its derivative vanishes there. -/
theorem chi_fderiv_eq_zero_of_lt_one {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {x : Pos d}
    (hx : ‖x‖ < 1) : fderiv ℝ χ x = 0 := by
  have hopen : IsOpen {y : Pos d | ‖y‖ < 1} := isOpen_lt continuous_norm continuous_const
  have hev : χ =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact hχ.2.2.2.1 y hy
  rw [hev.fderiv_eq]; exact fderiv_const_apply _

theorem chi_fderiv_eq_zero_of_gt_two {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {x : Pos d}
    (hx : 2 < ‖x‖) : fderiv ℝ χ x = 0 := by
  have hopen : IsOpen {y : Pos d | 2 < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hev : χ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact hχ.2.2.2.2 y hy
  rw [hev.fderiv_eq]; exact fderiv_const_apply _

/-- Velocity factor `v ↦ (1 - χ(c(v - v'))) • w`: its derivative has norm `≤ ‖Dχ(c(v-v'))‖ |c| ‖w‖`. -/
theorem velFactor_hasFDerivAt {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) (c : ℝ) (v' w : Pos d)
    (v : Pos d) :
    ∃ D : Pos d →L[ℝ] Pos d, HasFDerivAt (fun u => (1 - χ (c • (u - v'))) • w) D v ∧
      ‖D‖ ≤ ‖fderiv ℝ χ (c • (v - v'))‖ * |c| * ‖w‖ := by
  have hχd : ContDiff ℝ 1 χ := hχ.1.of_le (by exact_mod_cast le_top)
  have hin : HasFDerivAt (fun u : Pos d => c • (u - v')) (c • ContinuousLinearMap.id ℝ (Pos d)) v :=
    ((hasFDerivAt_id v).sub_const v').const_smul c
  have h1 := ((hχd.differentiable one_ne_zero) (c • (v - v'))).hasFDerivAt.comp v hin
  have h2 := (h1.const_sub 1).smul_const w
  refine ⟨_, h2, ?_⟩
  rw [ContinuousLinearMap.norm_smulRight_apply, norm_neg]
  gcongr
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  gcongr
  refine (norm_smul_le c (ContinuousLinearMap.id ℝ (Pos d))).trans ?_
  rw [Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le

/-- One dyadic term of eq:g (l.1880): `H|a||K_L| + H|a||∇K_L| + |Dχ| δ⁻¹ |K_L| ≤ C' posMaj (…)`. -/
theorem term_le_gterm {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {Mχ A α r₀ : ℝ} (hMχ0 : 0 ≤ Mχ)
    (hMχ : ∀ x, ‖fderiv ℝ χ x‖ ≤ Mχ) (hA : 0 ≤ A) {L δL H : ℝ} (hL : 0 < L) (hLr : L ≤ r₀)
    (hδ : 0 < δL) (hH : 0 ≤ H) (y p : Pos d) {kr dkr : ℝ} (hkr0 : 0 ≤ kr) (hdkr0 : 0 ≤ dkr)
    (hkr : kr ≤ A * L ^ (-α)) (hdkr : dkr ≤ A * L ^ (-(α + 1)))
    (hvan : (‖y‖ < L / 2 ∨ 2 * L < ‖y‖) → kr = 0 ∧ dkr = 0) :
    H * |1 - χ (δL⁻¹ • p)| * kr + H * |1 - χ (δL⁻¹ • p)| * dkr +
        ‖fderiv ℝ χ (δL⁻¹ • p)‖ * |δL⁻¹| * kr ≤
      (A * (r₀ + 1) + Mχ * A) * (posMaj L y * (H * L ^ (-α - 1) * fastMaj δL p +
        L ^ (-α) * δL⁻¹ * bandMaj δL p)) := by
  have hLα : 0 ≤ L ^ (-α) := Real.rpow_nonneg hL.le _
  have hLα1 : 0 ≤ L ^ (-α - 1) := Real.rpow_nonneg hL.le _
  have hR0 : 0 ≤ (A * (r₀ + 1) + Mχ * A) * (posMaj L y * (H * L ^ (-α - 1) * fastMaj δL p +
      L ^ (-α) * δL⁻¹ * bandMaj δL p)) := by
    have := posMaj_nonneg L y; have := fastMaj_nonneg δL p; have := bandMaj_nonneg δL p
    have : 0 ≤ r₀ := hL.le.trans hLr
    positivity
  by_cases hy : ‖y‖ < L / 2 ∨ 2 * L < ‖y‖
  · obtain ⟨h1, h2⟩ := hvan hy
    rw [h1, h2]; simpa using hR0
  push Not at hy
  have hpos : posMaj L y = 1 := posMaj_eq_one hL hy.2
  have hδi : |δL⁻¹| = δL⁻¹ := abs_of_pos (inv_pos.2 hδ)
  have hnp : ‖δL⁻¹ • p‖ = δL⁻¹ * ‖p‖ := by rw [norm_smul, Real.norm_eq_abs, hδi]
  by_cases hp : ‖p‖ < δL
  · have hlt : ‖δL⁻¹ • p‖ < 1 := by
      rw [hnp, inv_mul_lt_iff₀ hδ]; linarith
    rw [hχ.2.2.2.1 _ hlt, chi_fderiv_eq_zero_of_lt_one hχ hlt]; simpa using hR0
  push Not at hp
  have hfast : fastMaj δL p = 1 := fastMaj_eq_one hδ hp
  have ha := PairFlow.radialCutoff_mem_Icc hχ (δL⁻¹ • p)
  have ha1 : |1 - χ (δL⁻¹ • p)| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ha.1, ha.2]
  have hLL : L ^ (-α) ≤ r₀ * L ^ (-α - 1) := by
    have : L ^ (-α) = L * L ^ (-α - 1) := by
      rw [show -α = 1 + (-α - 1) by ring, Real.rpow_add hL, Real.rpow_one]; ring_nf
    rw [this]; exact mul_le_mul_of_nonneg_right hLr hLα1
  have hα1 : L ^ (-(α + 1)) = L ^ (-α - 1) := by ring_nf
  have e12 : H * |1 - χ (δL⁻¹ • p)| * kr + H * |1 - χ (δL⁻¹ • p)| * dkr ≤
      A * (r₀ + 1) * (H * L ^ (-α - 1)) := by
    have h1 : H * |1 - χ (δL⁻¹ • p)| * kr ≤ H * (A * (r₀ * L ^ (-α - 1))) := by
      calc H * |1 - χ (δL⁻¹ • p)| * kr ≤ H * 1 * (A * L ^ (-α)) := by gcongr
        _ ≤ H * (A * (r₀ * L ^ (-α - 1))) := by rw [mul_one]; gcongr
    have h2 : H * |1 - χ (δL⁻¹ • p)| * dkr ≤ H * (A * L ^ (-α - 1)) := by
      calc H * |1 - χ (δL⁻¹ • p)| * dkr ≤ H * 1 * (A * L ^ (-(α + 1))) := by gcongr
        _ = _ := by rw [mul_one, hα1]
    nlinarith
  have e3 : ‖fderiv ℝ χ (δL⁻¹ • p)‖ * |δL⁻¹| * kr ≤ Mχ * A * (L ^ (-α) * δL⁻¹ * bandMaj δL p) := by
    by_cases hp2 : ‖p‖ ≤ 2 * δL
    · rw [bandMaj_eq_one hδ hp hp2, hδi]
      calc ‖fderiv ℝ χ (δL⁻¹ • p)‖ * δL⁻¹ * kr ≤ Mχ * δL⁻¹ * (A * L ^ (-α)) := by
            gcongr; exact hMχ _
        _ = _ := by ring
    · push Not at hp2
      have hgt : 2 < ‖δL⁻¹ • p‖ := by
        rw [hnp, lt_inv_mul_iff₀ hδ]; linarith
      rw [chi_fderiv_eq_zero_of_gt_two hχ hgt, norm_zero, zero_mul, zero_mul]
      have := bandMaj_nonneg δL p
      have : 0 ≤ δL⁻¹ := (inv_pos.2 hδ).le
      positivity
  rw [hpos, hfast, one_mul, mul_one]
  have : 0 ≤ L ^ (-α) * δL⁻¹ * bandMaj δL p := by
    have := bandMaj_nonneg δL p; have : 0 ≤ δL⁻¹ := (inv_pos.2 hδ).le; positivity
  have hX : 0 ≤ H * L ^ (-α - 1) := by positivity
  have hr0 : 0 ≤ r₀ := hL.le.trans hLr
  have hY := this
  have k1 : 0 ≤ A * (r₀ + 1) * (L ^ (-α) * δL⁻¹ * bandMaj δL p) := by positivity
  have k2 : 0 ≤ Mχ * A * (H * L ^ (-α - 1)) := by positivity
  nlinarith

/-- **Pointwise majorant (l.1880)**: `H|K♮| + H|∇ₓK♮| + |∇ᵥK♮| ≤ C g`, with `g = gMaj`
(eq:g with constant one), `C` depending only on the data `K, χ, s, CK, α, r₀`. -/
theorem Ksharp_pointwise_le (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (hK : KernelBounds s CK K)
    (hχ : IsRadialCutoff χ) {α r₀ : ℝ} (hαs : 1 + s ≤ α) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ N δ H M : ℝ, 0 < N → 0 < H → 0 < M → ∀ z z' : Phase d,
      H * ‖Ksharp K χ r₀ M N δ H α z z'‖ +
          H * ‖fderiv ℝ (fun x => Ksharp K χ r₀ M N δ H α (x, z.2) z') z.1‖ +
          ‖fderiv ℝ (fun v => Ksharp K χ r₀ M N δ H α (z.1, v) z') z.2‖ ≤
        C * gMaj N δ H α M r₀ z z' := by
  obtain ⟨B, hB0, hB⟩ := LemFieldderAux.Kfar_bdd_lip hd hs hKreg hK hχ hr₀
  obtain ⟨A, hA0, hA⟩ := Kr_quant hd hs hKreg hK hχ hαs hr₀
  obtain ⟨Mχ, hMχ0, -, hMχ, -⟩ := LemPairAux.chi_data hχ
  have hC'0 : 0 ≤ A * (r₀ + 1) + Mχ * A := by positivity
  refine ⟨2 * B + (A * (r₀ + 1) + Mχ * A) + 1, by positivity, fun N δ H M hN hH hM z z' => ?_⟩
  obtain ⟨n, hn⟩ := LemFieldderAux.exists_dyadic_bound hM
  set S := (Finset.range n).filter
    (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀) with hS
  set y := z.1 - z'.1 with hy
  set p := z.2 - z'.2 with hp
  have hLm : ∀ m : ℕ, 0 < (2 : ℝ) ^ (-(m : ℝ)) := fun m => by positivity
  have hδm : ∀ m : ℕ, 0 < deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))) := fun m => by
    unfold deltaL; have := hLm m; positivity
  have hrep : ∀ x v, Ksharp K χ r₀ M N δ H α (x, v) z' = Kfar K χ r₀ (x - z'.1) +
      ∑ m ∈ S, (1 - χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • (v - z'.2))) •
        Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) (x - z'.1) := by
    intro x v
    rw [LemFieldderAux.Ksharp_eq_sum K χ r₀ N δ H α hn, hS, Finset.sum_filter]
  have hgrep : gMaj N δ H α M r₀ z z' = H + ∑ m ∈ S, posMaj ((2 : ℝ) ^ (-(m : ℝ))) y *
      (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) *
          fastMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) p +
        ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ *
          bandMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) p) := by
    unfold gMaj
    rw [hS, Finset.sum_filter]
    congr 1
    refine tsum_eq_sum fun m hm => ?_
    have hmn : n ≤ m := by simpa using hm
    rw [if_neg]
    exact fun h => absurd h.1 (not_le.2 (hn m hmn))
  have hKrd : ∀ m : ℕ, HasFDerivAt (Kr K χ ((2 : ℝ) ^ (-(m : ℝ))))
      (fderiv ℝ (Kr K χ ((2 : ℝ) ^ (-(m : ℝ)))) y) y := fun m =>
    (((LemFieldderAux.Kr_contDiff hχ hKreg (hLm m)).differentiable (by norm_num)) y).hasFDerivAt
  have hKfd : HasFDerivAt (Kfar K χ r₀) (fderiv ℝ (Kfar K χ r₀) y) y :=
    (((LemFieldderAux.Kfar_contDiff hχ hKreg hr₀).differentiable (by norm_num)) y).hasFDerivAt
  have hKfn : ‖fderiv ℝ (Kfar K χ r₀) y‖ ≤ B :=
    hKfd.le_of_lip' hB0 (Filter.Eventually.of_forall fun x => (hB x y).2)
  -- value
  have h1 : ‖Ksharp K χ r₀ M N δ H α z z'‖ ≤ B + ∑ m ∈ S,
      |1 - χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • p)| *
        ‖Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) y‖ := by
    have := hrep z.1 z.2
    simp only [Prod.mk.eta] at this
    rw [this]
    refine (norm_add_le _ _).trans (add_le_add (hB y y).1 ?_)
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
  -- position derivative
  have h2 : ‖fderiv ℝ (fun x => Ksharp K χ r₀ M N δ H α (x, z.2) z') z.1‖ ≤ B + ∑ m ∈ S,
      |1 - χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • p)| *
        ‖fderiv ℝ (Kr K χ ((2 : ℝ) ^ (-(m : ℝ)))) y‖ := by
    have hfun : (fun x => Ksharp K χ r₀ M N δ H α (x, z.2) z') = fun x =>
        Kfar K χ r₀ (x - z'.1) +
        ∑ m ∈ S, (1 - χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • p)) •
          Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) (x - z'.1) := funext fun x => hrep x z.2
    have hsub : HasFDerivAt (fun x : Pos d => x - z'.1) (ContinuousLinearMap.id ℝ (Pos d)) z.1 :=
      hasFDerivAt_sub_const _
    have hd1 := hKfd.comp z.1 hsub
    have hd2 := HasFDerivAt.fun_sum (u := S) fun m _ =>
      ((hKrd m).comp z.1 hsub).const_smul
        (1 - χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • p))
    have hd : HasFDerivAt (fun x => Kfar K χ r₀ (x - z'.1) +
        ∑ m ∈ S, (1 - χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • p)) •
          Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) (x - z'.1))
        ((fderiv ℝ (Kfar K χ r₀) y).comp (ContinuousLinearMap.id ℝ (Pos d)) +
          ∑ m ∈ S, (1 - χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • p)) •
            (fderiv ℝ (Kr K χ ((2 : ℝ) ^ (-(m : ℝ)))) y).comp
              (ContinuousLinearMap.id ℝ (Pos d))) z.1 := hd1.add hd2
    rw [hfun, hd.fderiv]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [ContinuousLinearMap.comp_id]; exact hKfn
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      rw [ContinuousLinearMap.comp_id, norm_smul, Real.norm_eq_abs]
  -- velocity derivative
  have h3 : ‖fderiv ℝ (fun v => Ksharp K χ r₀ M N δ H α (z.1, v) z') z.2‖ ≤ ∑ m ∈ S,
      ‖fderiv ℝ χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • p)‖ *
        |(deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹| * ‖Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) y‖ := by
    choose Dv hDv hDvn using fun m : ℕ => velFactor_hasFDerivAt hχ
      (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ z'.2 (Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) y) z.2
    have hfun : (fun v => Ksharp K χ r₀ M N δ H α (z.1, v) z') = fun v =>
        Kfar K χ r₀ y + ∑ m ∈ S, (1 - χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ •
          (v - z'.2))) • Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) y := funext fun v => hrep z.1 v
    have hd : HasFDerivAt (fun v => Kfar K χ r₀ y + ∑ m ∈ S, (1 - χ ((deltaL N δ H α
        ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • (v - z'.2))) • Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) y)
        (0 + ∑ m ∈ S, Dv m) z.2 :=
      (hasFDerivAt_const (Kfar K χ r₀ y) z.2).add
        (HasFDerivAt.fun_sum (u := S) fun m _ => hDv m)
    rw [hfun, hd.fderiv, zero_add]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => hDvn m)
  -- termwise comparison
  have hterm : ∀ m ∈ S,
      H * |1 - χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • p)| *
          ‖Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) y‖ +
        H * |1 - χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • p)| *
          ‖fderiv ℝ (Kr K χ ((2 : ℝ) ^ (-(m : ℝ)))) y‖ +
        ‖fderiv ℝ χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • p)‖ *
          |(deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹| * ‖Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) y‖ ≤
      (A * (r₀ + 1) + Mχ * A) * (posMaj ((2 : ℝ) ^ (-(m : ℝ))) y *
        (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) *
            fastMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) p +
          ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ *
            bandMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) p)) := by
    intro m hm
    have hmr : (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀ := (Finset.mem_filter.1 hm).2.2
    obtain ⟨q1, q2, q3⟩ := hA _ (hLm m) hmr y
    refine term_le_gterm hχ hMχ0 hMχ hA0 (hLm m) hmr (hδm m) hH.le y p (norm_nonneg _)
      (norm_nonneg _) q1 q2 fun hv => ?_
    obtain ⟨e1, e2⟩ := q3 hv
    rw [e1, e2, norm_zero, norm_zero]; exact ⟨rfl, rfl⟩
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hG0 : 0 ≤ ∑ m ∈ S, posMaj ((2 : ℝ) ^ (-(m : ℝ))) y *
      (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) *
          fastMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) p +
        ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ *
          bandMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) p) := by
    refine Finset.sum_nonneg fun m _ => ?_
    have := posMaj_nonneg ((2 : ℝ) ^ (-(m : ℝ))) y
    have := fastMaj_nonneg (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) p
    have := bandMaj_nonneg (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) p
    have := hLm m; have := inv_pos.2 (hδm m)
    positivity
  rw [hgrep]
  have e1 := mul_le_mul_of_nonneg_left h1 hH.le
  have e2 := mul_le_mul_of_nonneg_left h2 hH.le
  rw [mul_add, Finset.mul_sum] at e1 e2
  simp only [← mul_assoc] at e1 e2
  have k1 : 0 ≤ (A * (r₀ + 1) + Mχ * A) * H := by positivity
  have k2 : 0 ≤ 2 * B * ∑ m ∈ S, posMaj ((2 : ℝ) ^ (-(m : ℝ))) y *
      (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) *
          fastMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) p +
        ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ *
          bandMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) p) := by positivity
  nlinarith

end KineticRiesz.Impl.LaneC.ShiftsAux
