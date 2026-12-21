module

public import KineticRiesz.Impl.LaneC.ShiftsDefs
public import KineticRiesz.Impl.LaneA.KernelGradBound
public import KineticRiesz.Impl.LaneB.Vacuum
public import KineticRiesz.Impl.LaneC.LemFieldderKsharp
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# S1c (eq:J, l.1893-1903): `∫ g ω² ≤ C H`, with either point fixed and against `f_u`

Weighted volume bounds for the smooth majorants, dyadic sums, and the assembly `gMaj_clauses`.

Against `ω_a² = shearWeight w a`, uniformly in the shear parameter `a`:
position restriction to a ball of radius `R` costs `C R^d`; a further velocity restriction to a ball
of radius `ρ` costs `C R^d ρ^d`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.ShiftsAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents Metric
open scoped ENNReal NNReal

variable {d : ℕ}

theorem measurable_shearWeight {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) (a : ℝ) :
    Measurable fun z : Phase d => ENNReal.ofReal (shearWeight w a z) := by
  unfold shearWeight
  exact ENNReal.measurable_ofReal.comp
    (hw.2.1.continuous.measurable.comp (by fun_prop))

/-- Position restriction: `∫⁻ F(x) ω_a²(x,v) ≤ Msh ∫⁻ F`, uniformly in `a`. -/
theorem lintegral_pos_shearWeight_le (hd : 2 ≤ d) {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) :
    ∃ Msh : ℝ≥0∞, Msh ≠ ∞ ∧ ∀ (a : ℝ) (F : Pos d → ℝ≥0∞), Measurable F →
      ∫⁻ z : Phase d, F z.1 * ENNReal.ofReal (shearWeight w a z) ≤ Msh * ∫⁻ x, F x := by
  obtain ⟨M, hM, hb⟩ := LaneA.lintegral_shear_le hd hw
  refine ⟨M, hM, fun a F hF => ?_⟩
  have hwm := measurable_shearWeight hw a
  have hm : AEMeasurable (fun z : Pos d × Pos d => F z.1 * ENNReal.ofReal (shearWeight w a z))
      ((volume : Measure (Pos d)).prod volume) := ((hF.comp measurable_fst).mul hwm).aemeasurable
  rw [Measure.volume_eq_prod, lintegral_prod _ hm]
  calc ∫⁻ x, ∫⁻ v, F (x, v).1 * ENNReal.ofReal (shearWeight w a (x, v))
        = ∫⁻ x, F x * ∫⁻ v, ENNReal.ofReal (w (x - a • v, v)) := by
          refine lintegral_congr fun x => ?_
          rw [← lintegral_const_mul (F x) (f := fun v => ENNReal.ofReal (w (x - a • v, v)))
            (ENNReal.measurable_ofReal.comp (hw.2.1.continuous.measurable.comp (by fun_prop)))]
          rfl
    _ ≤ ∫⁻ x, F x * M := lintegral_mono fun x => mul_le_mul' le_rfl (hb a x)
    _ = M * ∫⁻ x, F x := by rw [lintegral_mul_const _ hF, mul_comm]

/-- Position and velocity restriction: `∫⁻ F(x) G(v) ω_a² ≤ Bw ∫⁻F ∫⁻G`, uniformly in `a`. -/
theorem lintegral_posvel_shearWeight_le {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) :
    ∃ Bw : ℝ≥0∞, Bw ≠ ∞ ∧ ∀ (a : ℝ) (F G : Pos d → ℝ≥0∞), Measurable F → Measurable G →
      ∫⁻ z : Phase d, F z.1 * G z.2 * ENNReal.ofReal (shearWeight w a z) ≤
        Bw * ((∫⁻ x, F x) * ∫⁻ v, G v) := by
  obtain ⟨B, -, hB⟩ := LaneB.Vacuum.weight_bounded hw
  refine ⟨ENNReal.ofReal B, ENNReal.ofReal_ne_top, fun a F G hF hG => ?_⟩
  calc ∫⁻ z : Phase d, F z.1 * G z.2 * ENNReal.ofReal (shearWeight w a z)
        ≤ ∫⁻ z : Phase d, ENNReal.ofReal B * (F z.1 * G z.2) := by
          refine lintegral_mono fun z => ?_
          rw [mul_comm]; exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hB _)) le_rfl
    _ = ENNReal.ofReal B * ((∫⁻ x, F x) * ∫⁻ v, G v) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.volume_eq_prod,
            lintegral_prod_mul hF.aemeasurable hG.aemeasurable]

/-- A `[0,1]`-valued function supported in `closedBall c R` has integral `≤ R^d |B_1|`. -/
theorem lintegral_le_ball {F : Pos d → ℝ} {c : Pos d} {R : ℝ} (hR : 0 ≤ R) (hF1 : ∀ x, F x ≤ 1)
    (hF0 : ∀ x, R < ‖x - c‖ → F x ≤ 0) :
    ∫⁻ x, ENNReal.ofReal (F x) ≤
      ENNReal.ofReal (R ^ d) * volume (ball (0 : Pos d) 1) := by
  calc ∫⁻ x, ENNReal.ofReal (F x) ≤ ∫⁻ x, (closedBall c R).indicator 1 x := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ closedBall c R
        · rw [indicator_of_mem hx, Pi.one_apply, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (hF1 x)
        · rw [indicator_of_notMem hx, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
          simp only [mem_closedBall, dist_eq_norm, not_le] at hx
          exact hF0 x hx
    _ = volume (closedBall c R) := lintegral_indicator_one measurableSet_closedBall
    _ = _ := by
          rw [Measure.addHaar_closedBall _ _ hR, finrank_euclideanSpace_fin]

theorem continuous_posMaj (L : ℝ) : Continuous (posMaj (d := d) L) :=
  (contDiff_posMaj (n := 0)).continuous
theorem continuous_fastMaj (δL : ℝ) : Continuous (fastMaj (d := d) δL) :=
  (contDiff_fastMaj (n := 0)).continuous
theorem continuous_bandMaj (δL : ℝ) : Continuous (bandMaj (d := d) δL) :=
  (contDiff_bandMaj (n := 0)).continuous

/-- The shear preserves Lebesgue measure on phase space. -/
theorem lintegral_shear_eq (a : ℝ) {F : Phase d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z : Phase d, F (z.1 - a • z.2, z.2) = ∫⁻ z, F z := by
  have hF' : Measurable fun z : Phase d => F (z.1 - a • z.2, z.2) :=
    hF.comp ((measurable_fst.sub (measurable_snd.const_smul a)).prodMk measurable_snd)
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hF'.aemeasurable,
    lintegral_prod_symm _ hF.aemeasurable]
  exact lintegral_congr fun v => lintegral_sub_right_eq_self (fun x => F (x, v)) (a • v)

/-- Total mass of `ω_a²` is that of `w`. -/
theorem lintegral_shearWeight_eq {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) (a : ℝ) :
    ∫⁻ z : Phase d, ENNReal.ofReal (shearWeight w a z) = ∫⁻ z, ENNReal.ofReal (w z) :=
  lintegral_shear_eq a (F := fun z => ENNReal.ofReal (w z))
    (ENNReal.measurable_ofReal.comp hw.2.1.continuous.measurable)

/-- Position-localized term: `∫⁻ c·posMaj_L(x₀ - x') ω_a² ≤ c·A·(3L)^d`, uniformly in `a`, `x₀`. -/
theorem lintegral_posMaj_le (hd : 2 ≤ d) {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (a c L : ℝ) (x₀ : Pos d), 0 ≤ c → 0 < L →
      ∫⁻ z' : Phase d, ENNReal.ofReal (c * posMaj L (x₀ - z'.1)) *
          ENNReal.ofReal (shearWeight w a z') ≤ ENNReal.ofReal (c * A * (3 * L) ^ d) := by
  obtain ⟨Msh, hMsh, hb⟩ := lintegral_pos_shearWeight_le hd hw
  set V := volume (ball (0 : Pos d) 1)
  have hV : V ≠ ∞ := measure_ball_lt_top.ne
  refine ⟨Msh.toReal * V.toReal, by positivity, fun a c L x₀ hc hL => ?_⟩
  have hFm : Measurable fun x : Pos d => ENNReal.ofReal (posMaj L (x₀ - x)) :=
    ENNReal.measurable_ofReal.comp ((continuous_posMaj L).measurable.comp (by fun_prop))
  have hball : ∫⁻ x, ENNReal.ofReal (posMaj L (x₀ - x)) ≤ ENNReal.ofReal ((3 * L) ^ d) * V :=
    lintegral_le_ball (c := x₀) (by positivity) (fun x => posMaj_le_one L _) fun x hx =>
      (posMaj_eq_zero hL (by rw [norm_sub_rev]; exact hx.le)).le
  calc ∫⁻ z' : Phase d, ENNReal.ofReal (c * posMaj L (x₀ - z'.1)) *
          ENNReal.ofReal (shearWeight w a z')
        = ENNReal.ofReal c * ∫⁻ z' : Phase d, ENNReal.ofReal (posMaj L (x₀ - z'.1)) *
            ENNReal.ofReal (shearWeight w a z') := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun z' => ?_
          rw [ENNReal.ofReal_mul hc, mul_assoc]
    _ ≤ ENNReal.ofReal c * (Msh * (ENNReal.ofReal ((3 * L) ^ d) * V)) :=
          mul_le_mul' le_rfl ((hb a _ hFm).trans (mul_le_mul' le_rfl hball))
    _ = ENNReal.ofReal (c * (Msh.toReal * V.toReal) * (3 * L) ^ d) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hMsh,
            ENNReal.ofReal_toReal hV]
          ring

/-- Position- and velocity-localized term: `∫⁻ c·posMaj_L·bandMaj_δ ω_a² ≤ c·A·(3L)^d(3δ)^d`. -/
theorem lintegral_posBand_le {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (a c L δL : ℝ) (x₀ v₀ : Pos d), 0 ≤ c → 0 < L → 0 < δL →
      ∫⁻ z' : Phase d, ENNReal.ofReal (c * posMaj L (x₀ - z'.1) * bandMaj δL (v₀ - z'.2)) *
          ENNReal.ofReal (shearWeight w a z') ≤
        ENNReal.ofReal (c * A * (3 * L) ^ d * (3 * δL) ^ d) := by
  obtain ⟨Bw, hBw, hb⟩ := lintegral_posvel_shearWeight_le hw
  set V := volume (ball (0 : Pos d) 1)
  have hV : V ≠ ∞ := measure_ball_lt_top.ne
  refine ⟨Bw.toReal * V.toReal * V.toReal, by positivity, fun a c L δL x₀ v₀ hc hL hδ => ?_⟩
  have hFm : Measurable fun x : Pos d => ENNReal.ofReal (posMaj L (x₀ - x)) :=
    ENNReal.measurable_ofReal.comp ((continuous_posMaj L).measurable.comp (by fun_prop))
  have hGm : Measurable fun v : Pos d => ENNReal.ofReal (bandMaj δL (v₀ - v)) :=
    ENNReal.measurable_ofReal.comp ((continuous_bandMaj δL).measurable.comp (by fun_prop))
  have hball : ∫⁻ x, ENNReal.ofReal (posMaj L (x₀ - x)) ≤ ENNReal.ofReal ((3 * L) ^ d) * V :=
    lintegral_le_ball (c := x₀) (by positivity) (fun x => posMaj_le_one L _) fun x hx =>
      (posMaj_eq_zero hL (by rw [norm_sub_rev]; exact hx.le)).le
  have hballv : ∫⁻ v, ENNReal.ofReal (bandMaj δL (v₀ - v)) ≤ ENNReal.ofReal ((3 * δL) ^ d) * V :=
    lintegral_le_ball (c := v₀) (by positivity) (fun v => bandMaj_le_one δL _) fun v hv =>
      (bandMaj_eq_zero_of_ge hδ (by rw [norm_sub_rev]; exact hv.le)).le
  calc ∫⁻ z' : Phase d, ENNReal.ofReal (c * posMaj L (x₀ - z'.1) * bandMaj δL (v₀ - z'.2)) *
          ENNReal.ofReal (shearWeight w a z')
        = ENNReal.ofReal c * ∫⁻ z' : Phase d, ENNReal.ofReal (posMaj L (x₀ - z'.1)) *
            ENNReal.ofReal (bandMaj δL (v₀ - z'.2)) * ENNReal.ofReal (shearWeight w a z') := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun z' => ?_
          rw [ENNReal.ofReal_mul (by have := posMaj_nonneg L (x₀ - z'.1); positivity),
            ENNReal.ofReal_mul hc]
          ring
    _ ≤ ENNReal.ofReal c * (Bw * ((ENNReal.ofReal ((3 * L) ^ d) * V) *
            (ENNReal.ofReal ((3 * δL) ^ d) * V))) :=
          mul_le_mul' le_rfl ((hb a _ _ hFm hGm).trans
            (mul_le_mul' le_rfl (mul_le_mul' hball hballv)))
    _ = ENNReal.ofReal (c * (Bw.toReal * V.toReal * V.toReal) * (3 * L) ^ d * (3 * δL) ^ d) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hBw,
            ENNReal.ofReal_toReal hV]
          ring

/-- Upward dyadic sums with positive exponent: `∑_{m∈S} (2^{-m})^q ≤ 1/(1-2^{-q})`. -/
theorem dyadic_sum_pos {q : ℝ} (hq : 0 < q) (S : Finset ℕ) :
    ∑ m ∈ S, ((2 : ℝ) ^ (-(m : ℝ))) ^ q ≤ 1 / (1 - (2 : ℝ) ^ (-q)) := by
  set x : ℝ := (2 : ℝ) ^ (-q) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hterm : ∀ m : ℕ, ((2 : ℝ) ^ (-(m : ℝ))) ^ q = x ^ m := fun m => by
    rw [hx, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul_natCast (by norm_num)]; ring_nf
  simp_rw [hterm]
  set n := S.sup id + 1
  have hsub : S ⊆ Finset.range n := fun m hm =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
  calc ∑ m ∈ S, x ^ m ≤ ∑ m ∈ Finset.range n, x ^ m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => pow_nonneg hx0 i
    _ ≤ x ^ 0 / (1 - x) := by
        rw [Finset.range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one hx0 hx1
    _ = 1 / (1 - x) := by rw [pow_zero]

/-- Dyadic sums over `L ≥ M` with negative exponent: `∑ (2^{-m})^q ≤ M^q/(1-2^q)`. -/
theorem dyadic_sum_neg {q : ℝ} (hq : q < 0) {M : ℝ} (hM : 0 < M) (S : Finset ℕ)
    (hS : ∀ m ∈ S, M ≤ (2 : ℝ) ^ (-(m : ℝ))) :
    ∑ m ∈ S, ((2 : ℝ) ^ (-(m : ℝ))) ^ q ≤ M ^ q / (1 - (2 : ℝ) ^ q) := by
  set x : ℝ := (2 : ℝ) ^ q with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hq
  have hMq : 0 ≤ M ^ q := Real.rpow_nonneg hM.le _
  rcases S.eq_empty_or_nonempty with hS0 | hne
  · rw [hS0, Finset.sum_empty]; exact div_nonneg hMq (by linarith)
  set K := S.max' hne
  have hK : M ≤ (2 : ℝ) ^ (-(K : ℝ)) := hS K (S.max'_mem hne)
  have hterm : ∀ m ∈ S, ((2 : ℝ) ^ (-(m : ℝ))) ^ q ≤ M ^ q * x ^ (K - m) := fun m hm => by
    have hmK : m ≤ K := S.le_max' m hm
    have h1 : ((2 : ℝ) ^ (-(m : ℝ))) ^ q = ((2 : ℝ) ^ (-(K : ℝ))) ^ q * x ^ (K - m) := by
      rw [hx, ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num), Nat.cast_sub hmK]
      ring_nf
    rw [h1]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hM hK hq.le) (pow_nonneg hx0 _)
  have hsub : S ⊆ Finset.range (K + 1) := fun m hm =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (S.le_max' m hm))
  calc ∑ m ∈ S, ((2 : ℝ) ^ (-(m : ℝ))) ^ q ≤ ∑ m ∈ S, M ^ q * x ^ (K - m) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ m ∈ Finset.range (K + 1), M ^ q * x ^ (K - m) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => mul_nonneg hMq (pow_nonneg hx0 _)
    _ = M ^ q * ∑ j ∈ Finset.range (K + 1), x ^ j := by
        rw [← Finset.mul_sum]
        congr 1
        have := Finset.sum_range_reflect (fun j => x ^ j) (K + 1)
        simpa using this
    _ ≤ M ^ q * (x ^ 0 / (1 - x)) := by
        gcongr
        rw [Finset.range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one hx0 hx1
    _ = M ^ q / (1 - x) := by rw [pow_zero, mul_one_div]


/-- The dyadic sum in `gMaj` is the finite sum over `S = {m < n : M ≤ 2^{-m} ≤ r₀}`. -/
theorem gMaj_eq_sum (N δ H α r₀ : ℝ) {M : ℝ} {n : ℕ}
    (hn : ∀ m : ℕ, n ≤ m → (2 : ℝ) ^ (-(m : ℝ)) < M) (z z' : Phase d) :
    gMaj N δ H α M r₀ z z' = H + ∑ m ∈ (Finset.range n).filter
        (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀),
      posMaj ((2 : ℝ) ^ (-(m : ℝ))) (z.1 - z'.1) *
        (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) *
            fastMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (z.2 - z'.2) +
          ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ *
            bandMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (z.2 - z'.2)) := by
  unfold gMaj
  rw [Finset.sum_filter]
  congr 1
  refine tsum_eq_sum fun m hm => ?_
  have hmn : n ≤ m := by simpa using hm
  rw [if_neg]
  exact fun h => absurd h.1 (not_le.2 (hn m hmn))

/-- Nonnegative, measurable, with `∫⁻ ≤ B`: integrable with Bochner integral `≤ B`. -/
theorem integrable_integral_le {f : Phase d → ℝ} (hf0 : ∀ z, 0 ≤ f z)
    (hfm : AEStronglyMeasurable f) {B : ℝ} (hB : 0 ≤ B)
    (h : ∫⁻ z, ENNReal.ofReal (f z) ≤ ENNReal.ofReal B) : Integrable f ∧ ∫ z, f z ≤ B := by
  refine ⟨⟨hfm, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hfm]
    exact ENNReal.toReal_le_of_le_ofReal hB h

/-- Scale identity for the fast term: `H L^{-α-1}(3L)^d = 3^d H L^{(d-α)-1}`. -/
theorem fast_scale_eq {L : ℝ} (hL : 0 < L) (H α A : ℝ) :
    H * L ^ (-α - 1) * A * (3 * L) ^ d = A * 3 ^ d * H * L ^ ((d : ℝ) - α - 1) := by
  rw [mul_pow, ← Real.rpow_natCast L d]
  have : L ^ (-α - 1) * L ^ (d : ℝ) = L ^ ((d : ℝ) - α - 1) := by
    rw [← Real.rpow_add hL]; ring_nf
  linear_combination (H * A * 3 ^ d) * this

/-- Scale identity for the band term, `δ_L = c L^{-α}`:
`L^{-α} δ_L⁻¹ (3L)^d (3δ_L)^d = 9^d c^{d-1} L^{(d-α) - α(d-1)}`. -/
theorem band_scale_eq (hd : 1 ≤ d) {L c : ℝ} (hL : 0 < L) (hc : 0 < c) (α A : ℝ) :
    L ^ (-α) * (c * L ^ (-α))⁻¹ * A * (3 * L) ^ d * (3 * (c * L ^ (-α))) ^ d =
      A * 9 ^ d * c ^ (d - 1) * L ^ ((d : ℝ) - α - α * ((d : ℝ) - 1)) := by
  have hLa : 0 < L ^ (-α) := Real.rpow_pos_of_pos hL _
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set u := L ^ (-α) with hu
  have h1 : u ^ k = L ^ (-α * k) := by rw [hu, ← Real.rpow_mul_natCast hL.le]
  have h2 : L ^ (k + 1) = L ^ ((k : ℝ) + 1) := by rw [← Real.rpow_natCast]; push_cast; ring_nf
  have h3 : u * L ^ (k + 1) * u ^ k =
      L ^ (((k + 1 : ℕ) : ℝ) - α - α * (((k + 1 : ℕ) : ℝ) - 1)) := by
    rw [h1, h2, hu, ← Real.rpow_add hL, ← Real.rpow_add hL]; push_cast; ring_nf
  have h4 : u * (c * u)⁻¹ * A * (3 * L) ^ (k + 1) * (3 * (c * u)) ^ (k + 1) =
      A * 9 ^ (k + 1) * c ^ k * (u * L ^ (k + 1) * u ^ k) := by
    rw [show (9 : ℝ) ^ (k + 1) = 3 ^ (k + 1) * 3 ^ (k + 1) by rw [← mul_pow]; norm_num]
    field_simp
    ring
  rw [h4, h3]

theorem term_split {P F B ω h1 h2 : ℝ} (hP0 : 0 ≤ P) (hF1 : F ≤ 1) (hB0 : 0 ≤ B) (hh1 : 0 ≤ h1)
    (hh2 : 0 ≤ h2) :
    ENNReal.ofReal (P * (h1 * F + h2 * B)) * ENNReal.ofReal ω ≤
      ENNReal.ofReal (h1 * P) * ENNReal.ofReal ω + ENNReal.ofReal (h2 * P * B) * ENNReal.ofReal ω := by
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  gcongr
  nlinarith [mul_nonneg hP0 hh1]

theorem ofReal_add_sum_mul {ι : Type*} (S : Finset ι) {H : ℝ} (hH : 0 ≤ H) {t : ι → ℝ}
    (ht : ∀ i ∈ S, 0 ≤ t i) (ω : ℝ≥0∞) :
    ENNReal.ofReal (H + ∑ i ∈ S, t i) * ω =
      ENNReal.ofReal H * ω + ∑ i ∈ S, ENNReal.ofReal (t i) * ω := by
  rw [ENNReal.ofReal_add hH (Finset.sum_nonneg ht), ENNReal.ofReal_sum_of_nonneg ht, add_mul,
    Finset.sum_mul]

theorem lintegral_add_sum {α : Type*} [MeasurableSpace α] {μ : Measure α} (S : Finset ℕ)
    {a : α → ℝ≥0∞} {X Y : ℕ → α → ℝ≥0∞} (ha : Measurable a) (hX : ∀ m, Measurable (X m))
    (hY : ∀ m, Measurable (Y m)) :
    ∫⁻ z, (a z + ∑ m ∈ S, (X m z + Y m z)) ∂μ =
      ∫⁻ z, a z ∂μ + ∑ m ∈ S, (∫⁻ z, X m z ∂μ + ∫⁻ z, Y m z ∂μ) := by
  have hs := lintegral_finset_sum (μ := μ) S (f := fun m z => X m z + Y m z)
    fun m _ => (hX m).add (hY m)
  rw [lintegral_add_left ha, hs]
  congr 1
  exact Finset.sum_congr rfl fun m _ => lintegral_add_left (hX m) _

/-- **eq:J, first bound (l.1894, l.1898-1903)**: `∫⁻ g(z,·) ω_a² ≤ C H` in the regime, uniformly in
the shear parameter `a` and the fixed point `z`. -/
theorem lintegral_gMaj_le (hd : 2 ≤ d) {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) (e : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a κ K₀ r₀ δ N H M : ℝ), ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ z : Phase d, ∫⁻ z', ENNReal.ofReal (gMaj N δ H (alpha d e) M r₀ z z') *
        ENNReal.ofReal (shearWeight w a z') ≤ ENNReal.ofReal (C * H) := by
  obtain ⟨A₁, hA₁, h₁⟩ := lintegral_posMaj_le hd hw
  obtain ⟨A₂, hA₂, h₂⟩ := lintegral_posBand_le hw
  have hWt : ∫⁻ z, ENNReal.ofReal (w z) ≠ ∞ := by
    refine (lt_of_le_of_lt (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_)
      hw.2.2.2.lintegral_lt_top).ne
    have := (hw.1 z).le
    nlinarith [sq_nonneg ‖z.2‖]
  set W := (∫⁻ z, ENNReal.ofReal (w z)).toReal with hW
  set α := alpha d e with hα
  set q₁ : ℝ := (d : ℝ) - α - 1 with hq₁d
  set q₂ : ℝ := (d : ℝ) - α - α * ((d : ℝ) - 1) with hq₂d
  refine ⟨W + A₁ * 3 ^ d * |1 / (1 - (2 : ℝ) ^ (-q₁))| + A₂ * 9 ^ d * |1 / (1 - (2 : ℝ) ^ q₂)|,
    by positivity, ?_⟩
  intro a κ K₀ r₀ δ N H M hR z
  obtain ⟨hN1, hρ1, hρα, hδ0, hδ1, hMK, hMH, hHκ, hMr, hδM, hreg, hH2⟩ := hR
  have hq₁ : 0 < q₁ := by
    have : 1 < (d : ℝ) - α := hρ1
    linarith
  have hq₂ : q₂ < 0 := by
    have : (d : ℝ) - α < α * ((d : ℝ) - 1) := hρα
    linarith
  have hreg' : (N ^ (-1 + δ) * H) ^ (d - 1) * M ^ q₂ ≤ H := hreg
  have hN : 0 < N := by linarith
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN _) hMK
  have hH : 0 < H := hM.trans_le hMH
  have hc : 0 < N ^ (-1 + δ) * H := by positivity
  obtain ⟨n, hn⟩ := LemFieldderAux.exists_dyadic_bound hM
  set S := (Finset.range n).filter
    (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀) with hS
  have hLm : ∀ m : ℕ, 0 < (2 : ℝ) ^ (-(m : ℝ)) := fun m => by positivity
  have hδm : ∀ m : ℕ, deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))) =
      (N ^ (-1 + δ) * H) * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) := fun m => rfl
  have hδpos : ∀ m : ℕ, 0 < deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))) := fun m => by
    rw [hδm]; have := hLm m; positivity
  have hωc : Continuous fun z' : Phase d => shearWeight w a z' := by
    unfold shearWeight; exact hw.2.1.continuous.comp (by fun_prop)
  have hωm : Measurable fun z' : Phase d => ENNReal.ofReal (shearWeight w a z') :=
    ENNReal.measurable_ofReal.comp hωc.measurable
  -- pointwise split
  have hpt : ∀ z' : Phase d, ENNReal.ofReal (gMaj N δ H α M r₀ z z') *
      ENNReal.ofReal (shearWeight w a z') ≤
      ENNReal.ofReal H * ENNReal.ofReal (shearWeight w a z') + ∑ m ∈ S,
        (ENNReal.ofReal (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) *
            posMaj ((2 : ℝ) ^ (-(m : ℝ))) (z.1 - z'.1)) * ENNReal.ofReal (shearWeight w a z') +
          ENNReal.ofReal (((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) *
            (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ *
            posMaj ((2 : ℝ) ^ (-(m : ℝ))) (z.1 - z'.1) *
            bandMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (z.2 - z'.2)) *
            ENNReal.ofReal (shearWeight w a z')) := by
    intro z'
    rw [gMaj_eq_sum N δ H α r₀ hn z z', ← hS, ofReal_add_sum_mul S hH.le ?_]
    · gcongr with m hm
      have := hLm m; have := hδpos m
      exact term_split (posMaj_nonneg _ _) (fastMaj_le_one _ _) (bandMaj_nonneg _ _)
        (by positivity) (by positivity)
    · intro m _
      have := hLm m; have := hδpos m
      have := posMaj_nonneg ((2 : ℝ) ^ (-(m : ℝ))) (z.1 - z'.1)
      have := fastMaj_nonneg (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (z.2 - z'.2)
      have := bandMaj_nonneg (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (z.2 - z'.2)
      positivity
  have hXm : ∀ m : ℕ, Measurable fun z' : Phase d =>
      ENNReal.ofReal (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) *
        posMaj ((2 : ℝ) ^ (-(m : ℝ))) (z.1 - z'.1)) * ENNReal.ofReal (shearWeight w a z') :=
    fun m => (ENNReal.measurable_ofReal.comp (Continuous.measurable (by
      exact continuous_const.mul ((continuous_posMaj _).comp (by fun_prop))))).mul hωm
  have hYm : ∀ m : ℕ, Measurable fun z' : Phase d =>
      ENNReal.ofReal (((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ *
        posMaj ((2 : ℝ) ^ (-(m : ℝ))) (z.1 - z'.1) *
        bandMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (z.2 - z'.2)) *
        ENNReal.ofReal (shearWeight w a z') :=
    fun m => (ENNReal.measurable_ofReal.comp (Continuous.measurable (by
      exact (continuous_const.mul ((continuous_posMaj _).comp (by fun_prop))).mul
        ((continuous_bandMaj _).comp (by fun_prop))))).mul hωm
  -- integrate
  have hint := lintegral_mono (μ := (volume : Measure (Phase d))) hpt
  have hsplit := lintegral_add_sum (μ := (volume : Measure (Phase d))) S
    (a := fun z' => ENNReal.ofReal H * ENNReal.ofReal (shearWeight w a z'))
    (measurable_const.mul hωm) hXm hYm
  rw [hsplit, lintegral_const_mul _ hωm] at hint
  rw [lintegral_shearWeight_eq hw a, ← ENNReal.ofReal_toReal hWt, ← hW] at hint
  -- termwise bounds
  have hsum : ∑ m ∈ S, ((∫⁻ z', ENNReal.ofReal (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) *
        posMaj ((2 : ℝ) ^ (-(m : ℝ))) (z.1 - z'.1)) * ENNReal.ofReal (shearWeight w a z')) +
      ∫⁻ z', ENNReal.ofReal (((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) *
        (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ * posMaj ((2 : ℝ) ^ (-(m : ℝ))) (z.1 - z'.1) *
        bandMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (z.2 - z'.2)) *
        ENNReal.ofReal (shearWeight w a z')) ≤
      ENNReal.ofReal (∑ m ∈ S, (A₁ * 3 ^ d * H * ((2 : ℝ) ^ (-(m : ℝ))) ^ q₁ +
        A₂ * 9 ^ d * (N ^ (-1 + δ) * H) ^ (d - 1) * ((2 : ℝ) ^ (-(m : ℝ))) ^ q₂)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun m _ => by have := hLm m; positivity]
    refine Finset.sum_le_sum fun m _ => ?_
    have := hLm m; have := hδpos m
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ((h₁ a _ _ z.1 (by positivity) (hLm m)).trans (le_of_eq ?_))
      ((h₂ a _ _ _ z.1 z.2 (by positivity) (hLm m) (hδpos m)).trans (le_of_eq ?_))
    · rw [fast_scale_eq (hLm m)]
    · rw [hδm, band_scale_eq (by omega) (hLm m) hc]
  -- real bound
  have hr1 : ∑ m ∈ S, ((2 : ℝ) ^ (-(m : ℝ))) ^ q₁ ≤ |1 / (1 - (2 : ℝ) ^ (-q₁))| :=
    (dyadic_sum_pos hq₁ S).trans (le_abs_self _)
  have hr2 : ∑ m ∈ S, ((2 : ℝ) ^ (-(m : ℝ))) ^ q₂ ≤ M ^ q₂ * |1 / (1 - (2 : ℝ) ^ q₂)| := by
    refine (dyadic_sum_neg hq₂ hM S fun m hm => (Finset.mem_filter.1 hm).2.1).trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg hM.le _)
  have hreal : H * W + ∑ m ∈ S, (A₁ * 3 ^ d * H * ((2 : ℝ) ^ (-(m : ℝ))) ^ q₁ +
        A₂ * 9 ^ d * (N ^ (-1 + δ) * H) ^ (d - 1) * ((2 : ℝ) ^ (-(m : ℝ))) ^ q₂) ≤
      (W + A₁ * 3 ^ d * |1 / (1 - (2 : ℝ) ^ (-q₁))| + A₂ * 9 ^ d * |1 / (1 - (2 : ℝ) ^ q₂)|) * H := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have k1 : A₁ * 3 ^ d * H * ∑ m ∈ S, ((2 : ℝ) ^ (-(m : ℝ))) ^ q₁ ≤
        A₁ * 3 ^ d * H * |1 / (1 - (2 : ℝ) ^ (-q₁))| :=
      mul_le_mul_of_nonneg_left hr1 (by positivity)
    have k2 : A₂ * 9 ^ d * (N ^ (-1 + δ) * H) ^ (d - 1) * ∑ m ∈ S, ((2 : ℝ) ^ (-(m : ℝ))) ^ q₂ ≤
        A₂ * 9 ^ d * |1 / (1 - (2 : ℝ) ^ q₂)| * H := by
      calc _ ≤ A₂ * 9 ^ d * (N ^ (-1 + δ) * H) ^ (d - 1) * (M ^ q₂ * |1 / (1 - (2 : ℝ) ^ q₂)|) :=
            mul_le_mul_of_nonneg_left hr2 (by positivity)
        _ = A₂ * 9 ^ d * |1 / (1 - (2 : ℝ) ^ q₂)| * ((N ^ (-1 + δ) * H) ^ (d - 1) * M ^ q₂) := by
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hreg' (by positivity)
    nlinarith
  calc _ ≤ ENNReal.ofReal H * ENNReal.ofReal W + ENNReal.ofReal (∑ m ∈ S,
        (A₁ * 3 ^ d * H * ((2 : ℝ) ^ (-(m : ℝ))) ^ q₁ +
          A₂ * 9 ^ d * (N ^ (-1 + δ) * H) ^ (d - 1) * ((2 : ℝ) ^ (-(m : ℝ))) ^ q₂)) :=
        hint.trans (add_le_add le_rfl hsum)
    _ = ENNReal.ofReal (H * W + ∑ m ∈ S, (A₁ * 3 ^ d * H * ((2 : ℝ) ^ (-(m : ℝ))) ^ q₁ +
          A₂ * 9 ^ d * (N ^ (-1 + δ) * H) ^ (d - 1) * ((2 : ℝ) ^ (-(m : ℝ))) ^ q₂)) := by
        rw [← ENNReal.ofReal_mul hH.le, ← ENNReal.ofReal_add (by positivity)
          (Finset.sum_nonneg fun m _ => by have := hLm m; positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

theorem posMaj_neg (L : ℝ) (y : Pos d) : posMaj L (-y) = posMaj L y := by
  unfold posMaj; rw [norm_neg]
theorem fastMaj_neg (δL : ℝ) (p : Pos d) : fastMaj δL (-p) = fastMaj δL p := by
  unfold fastMaj; rw [norm_neg]
theorem bandMaj_neg (δL : ℝ) (p : Pos d) : bandMaj δL (-p) = bandMaj δL p := by
  unfold bandMaj; rw [fastMaj_neg, norm_neg]

/-- `g` is symmetric in its two points. -/
theorem gMaj_symm (N δ H α M r₀ : ℝ) (z z' : Phase d) :
    gMaj N δ H α M r₀ z z' = gMaj N δ H α M r₀ z' z := by
  unfold gMaj
  congr 1
  refine tsum_congr fun m => ?_
  rw [← neg_sub z'.1 z.1, ← neg_sub z'.2 z.2, posMaj_neg, fastMaj_neg, bandMaj_neg]

theorem gMaj_nonneg {N δ H α M r₀ : ℝ} (hN : 0 < N) (hH : 0 ≤ H) (hM : 0 < M) (z z' : Phase d) :
    0 ≤ gMaj N δ H α M r₀ z z' := by
  obtain ⟨n, hn⟩ := LemFieldderAux.exists_dyadic_bound hM
  rw [gMaj_eq_sum N δ H α r₀ hn z z']
  refine add_nonneg hH (Finset.sum_nonneg fun m _ => ?_)
  have hL : 0 < (2 : ℝ) ^ (-(m : ℝ)) := by positivity
  have hδ : 0 ≤ deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))) := by unfold deltaL; positivity
  have := posMaj_nonneg ((2 : ℝ) ^ (-(m : ℝ))) (z.1 - z'.1)
  have := fastMaj_nonneg (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (z.2 - z'.2)
  have := bandMaj_nonneg (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (z.2 - z'.2)
  positivity

theorem continuous_gMaj {N δ H α M r₀ : ℝ} (hM : 0 < M) (z : Phase d) :
    Continuous fun z' => gMaj N δ H α M r₀ z z' := by
  obtain ⟨n, hn⟩ := LemFieldderAux.exists_dyadic_bound hM
  simp_rw [gMaj_eq_sum N δ H α r₀ hn z]
  refine continuous_const.add (continuous_finset_sum _ fun m _ => ?_)
  refine ((continuous_posMaj _).comp (continuous_const.sub continuous_fst)).mul
    ((continuous_const.mul ((continuous_fastMaj _).comp (continuous_const.sub continuous_snd))).add
      (continuous_const.mul ((continuous_bandMaj _).comp (continuous_const.sub continuous_snd))))

/-- **eq:J, `∫ g ω² ≤ C H` (l.1894)** in the three forms used: either point fixed against `ω_t²`,
and against `f_u`; with integrability. -/
theorem gMaj_clauses (hd : 2 ≤ d) {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) (e : ℝ)
    {K : Pos d → Pos d} {f₀ : Phase d → ℝ} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} (hf : IsWeightedCharSol K w f₀ T f Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ K₀ r₀ δ N H M : ℝ), ShiftRegime d e κ K₀ r₀ δ N H M → ∀ t : ℝ,
      (∀ z, Integrable (fun z' => gMaj N δ H (alpha d e) M r₀ z z' * shearWeight w t z')) ∧
      (∀ z', Integrable (fun z => gMaj N δ H (alpha d e) M r₀ z z' * shearWeight w t z)) ∧
      (∀ u ∈ Icc (0 : ℝ) T, ∀ z, Integrable (fun z' => gMaj N δ H (alpha d e) M r₀ z z' * f u z')) ∧
      (∀ z, ∫ z', gMaj N δ H (alpha d e) M r₀ z z' * shearWeight w t z' ≤ C * H) ∧
      (∀ z', ∫ z, gMaj N δ H (alpha d e) M r₀ z z' * shearWeight w t z ≤ C * H) ∧
      (∀ u ∈ Icc (0 : ℝ) T, ∀ z, ∫ z', gMaj N δ H (alpha d e) M r₀ z z' * f u z' ≤ C * H) := by
  obtain ⟨C0, hC0, hg⟩ := lintegral_gMaj_le hd hw e
  obtain ⟨Cf, hCf⟩ := hf.weighted
  set Cf' := max Cf 0
  refine ⟨(C0 + 1) * (Cf' + 1), by positivity, fun κ K₀ r₀ δ N H M hR t => ?_⟩
  have hN : 0 < N := by linarith [hR.1]
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN _) hR.2.2.2.2.2.1
  have hH : 0 < H := hM.trans_le hR.2.2.2.2.2.2.1
  have hCle : C0 * H ≤ (C0 + 1) * (Cf' + 1) * H := by
    have : C0 ≤ (C0 + 1) * (Cf' + 1) := by nlinarith [le_max_right Cf 0]
    exact mul_le_mul_of_nonneg_right this hH.le
  have hω : ∀ a : ℝ, Continuous fun z' : Phase d => shearWeight w a z' := fun a => by
    unfold shearWeight; exact hw.2.1.continuous.comp (by fun_prop)
  -- core: z fixed, against ω_a²
  have core : ∀ (a : ℝ) (z : Phase d),
      Integrable (fun z' => gMaj N δ H (alpha d e) M r₀ z z' * shearWeight w a z') ∧
      ∫ z', gMaj N δ H (alpha d e) M r₀ z z' * shearWeight w a z' ≤ C0 * H := by
    intro a z
    refine integrable_integral_le
      (fun z' => mul_nonneg (gMaj_nonneg hN hH.le hM z z') (hw.1 _).le)
      ((continuous_gMaj hM z).mul (hω a)).aestronglyMeasurable (by positivity) ?_
    refine le_trans (le_of_eq (lintegral_congr fun z' => ?_)) (hg a κ K₀ r₀ δ N H M hR z)
    exact ENNReal.ofReal_mul (gMaj_nonneg hN hH.le hM z z')
  refine ⟨fun z => (core t z).1, fun z' => ?_, fun u hu z => ?_, fun z => (core t z).2.trans hCle,
    fun z' => ?_, fun u hu z => ?_⟩
  · simpa only [gMaj_symm _ _ _ _ _ _ _ z'] using (core t z').1
  · -- against f_u
    obtain ⟨hfw, -, -⟩ := hCf u hu
    have hfc : Continuous (f u) := (hf.regular u hu).1.continuous
    have hfle : ∀ z', gMaj N δ H (alpha d e) M r₀ z z' * f u z' ≤
        Cf' * (gMaj N δ H (alpha d e) M r₀ z z' * shearWeight w u z') := fun z' => by
      have h1 := hfw z'
      have h2 : Cf * shearWeight w u z' ≤ Cf' * shearWeight w u z' :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (hw.1 _).le
      have := gMaj_nonneg (α := alpha d e) (δ := δ) (r₀ := r₀) hN hH.le hM z z'
      nlinarith
    refine ((core u z).1.const_mul Cf').mono' ((continuous_gMaj hM z).mul hfc).aestronglyMeasurable
      (ae_of_all _ fun z' => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (gMaj_nonneg hN hH.le hM z z') (hf.nonneg u hu z'))]
    exact hfle z'
  · simpa only [gMaj_symm _ _ _ _ _ _ _ z'] using (core t z').2.trans hCle
  · obtain ⟨hfw, -, -⟩ := hCf u hu
    have hfle : ∀ z', gMaj N δ H (alpha d e) M r₀ z z' * f u z' ≤
        Cf' * (gMaj N δ H (alpha d e) M r₀ z z' * shearWeight w u z') := fun z' => by
      have h1 := hfw z'
      have h2 : Cf * shearWeight w u z' ≤ Cf' * shearWeight w u z' :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (hw.1 _).le
      have := gMaj_nonneg (α := alpha d e) (δ := δ) (r₀ := r₀) hN hH.le hM z z'
      nlinarith
    have hfc : Continuous (f u) := (hf.regular u hu).1.continuous
    have hint2 := (core u z).1.const_mul Cf'
    have hint1 : Integrable (fun z' => gMaj N δ H (alpha d e) M r₀ z z' * f u z') :=
      hint2.mono' ((continuous_gMaj hM z).mul hfc).aestronglyMeasurable (ae_of_all _ fun z' => by
        rw [Real.norm_of_nonneg (mul_nonneg (gMaj_nonneg hN hH.le hM z z') (hf.nonneg u hu z'))]
        exact hfle z')
    calc ∫ z', gMaj N δ H (alpha d e) M r₀ z z' * f u z'
        ≤ ∫ z', Cf' * (gMaj N δ H (alpha d e) M r₀ z z' * shearWeight w u z') :=
          integral_mono hint1 hint2 hfle
      _ = Cf' * ∫ z', gMaj N δ H (alpha d e) M r₀ z z' * shearWeight w u z' := integral_const_mul _ _
      _ ≤ Cf' * (C0 * H) := mul_le_mul_of_nonneg_left (core u z).2 (le_max_right _ _)
      _ ≤ (C0 + 1) * (Cf' + 1) * H := by
          have := le_max_right Cf 0
          nlinarith [mul_nonneg hC0 hH.le, mul_nonneg this hH.le, mul_nonneg (mul_nonneg this hC0) hH.le]

end KineticRiesz.Impl.LaneC.ShiftsAux
