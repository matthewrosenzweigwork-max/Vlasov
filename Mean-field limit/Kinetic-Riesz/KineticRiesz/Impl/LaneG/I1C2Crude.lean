module

public import KineticRiesz.Impl.LaneG.I1C2Bounds
public import KineticRiesz.Impl.LaneG.I1C2Plane

/-!
# I1-C2, node C2-5: conjunct (c), eq:logcrude (lane F)

Source l.5966-5974: "These same formulas give, through order two in the indicated parameters, the
crude bounds `|∂^j y(t)| ≤ C N² |y(t)|`, `|∂^j y'(t)| ≤ C N²`, `0 ≤ j ≤ 2`. Rotation derivatives are
immediate; for `p`, use `|u-u₀||Y'| ≤ CR` and `|u-u₀|²|Y''| ≤ CR` in the position derivatives."

With `a = p/κ ≤ C N`, `1/κ ≤ C N` (`κ = λ/(2N)`), the `p`-derivative formulas of C2-4 and the
uniform profile bounds (`profile_bounds`) give the scalar bounds; the planar reduction
`norm_iteratedFDeriv_planeMap_le` gives the frame derivatives. For the velocity,
`κ log(2+|u|) ≤ C` on `|t| ≤ 1` (since `log(1/r₀) = p²/(2κ)`), so `√κ |Y'(u)| ≤ C`.

Author F; reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.I1C2

open Set Filter Topology KineticRiesz KineticRiesz.LaneG

/-- Bounds of the parameters over a compact subset of the domain. -/
theorem compact_param_bounds {d : ℕ} {K : Set (PairParam d)} (hK : IsCompact K)
    (hdom : ∀ k ∈ K, IsPairParamDomain 0 k) :
    ∃ p₂ b₁ b₂ U : ℝ, 0 ≤ p₂ ∧ 0 < b₁ ∧ 0 ≤ U ∧
      ∀ k ∈ K, k.1 ≤ p₂ ∧ k.2.1 ∈ Icc b₁ b₂ ∧ |k.2.2.2.2| ≤ U := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, 1, 1, 0, le_rfl, one_pos, le_rfl, fun k hk => hk.elim⟩
  obtain ⟨k₁, hk₁, hmin⟩ := hK.exists_isMinOn hne
    (continuous_fst.comp continuous_snd : Continuous fun k : PairParam d => k.2.1).continuousOn
  obtain ⟨P, hP⟩ := hK.exists_bound_of_continuousOn
    (continuous_fst : Continuous fun k : PairParam d => k.1).continuousOn
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (continuous_fst.comp continuous_snd : Continuous fun k : PairParam d => k.2.1).continuousOn
  obtain ⟨U, hU⟩ := hK.exists_bound_of_continuousOn
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)) :
      Continuous fun k : PairParam d => k.2.2.2.2).continuousOn
  refine ⟨max P 0, k₁.2.1, B, max U 0, le_max_right _ _, (hdom k₁ hk₁).2.2.1 rfl,
    le_max_right _ _, fun k hk => ⟨?_, ⟨hmin hk, ?_⟩, ?_⟩⟩
  · exact (le_abs_self _).trans ((hP k hk).trans (le_max_left _ _))
  · exact (le_abs_self _).trans (hB k hk)
  · exact (hU k hk).trans (le_max_left _ _)

theorem norm_logField_one {w : ℂ} (hw : w ≠ 0) : ‖logField 1 w‖ = ‖w‖⁻¹ := by
  have hR : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [logField, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  field_simp

theorem norm_logY3_le {Y Y' : ℝ → ℂ} {u : ℝ} (hY : Y u ≠ 0) :
    ‖logY3 Y Y' u‖ ≤ 3 * ‖Y' u‖ / ‖Y u‖ ^ 2 := by
  have hR : 0 < ‖Y u‖ := norm_pos_iff.2 hY
  have hi := abs_real_inner_le_norm (Y u) (Y' u)
  set R := ‖Y u‖ with hRdef
  set i := inner ℝ (Y u) (Y' u) with hidef
  rw [logY3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < (R ^ 2)⁻¹), ← hRdef, abs_div, abs_neg, abs_mul,
    abs_two, abs_of_pos (by positivity : (0 : ℝ) < (R ^ 2) ^ 2)]
  have key : 2 * |i| / (R ^ 2) ^ 2 * R ≤ 2 * ‖Y' u‖ / R ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 0 ≤ R ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hi h3]
  have e : 3 * ‖Y' u‖ / R ^ 2 = (R ^ 2)⁻¹ * ‖Y' u‖ + 2 * ‖Y' u‖ / R ^ 2 := by
    field_simp
    ring
  rw [e]
  linarith

section scalar

variable {Y Y' : ℝ → ℂ} {κ u₀ t p M : ℝ}

theorem norm_lpos (Y : ℝ → ℂ) (κ u₀ t p : ℝ) :
    ‖lpos Y κ u₀ t p‖ = lr κ p * ‖Y (lu κ u₀ t p)‖ := by
  rw [lpos, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lr_pos κ p)]

theorem norm_lvel (Y' : ℝ → ℂ) (κ u₀ t p : ℝ) :
    ‖lvel Y' κ u₀ t p‖ = Real.sqrt κ * ‖Y' (lu κ u₀ t p)‖ := by
  rw [lvel, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Position: `|∂_p y| ≤ a(M+1)|y|`, `|∂_p² y| ≤ ((1/κ + a²)(M+1) + a²M)|y|`. -/
theorem lpos_deriv_bounds (hκ : 0 < κ) (hp : 0 ≤ p) (hY : Y (lu κ u₀ t p) ≠ 0)
    (h4 : |lu κ u₀ t p - u₀| * ‖Y' (lu κ u₀ t p)‖ ≤ M * ‖Y (lu κ u₀ t p)‖)
    (h5 : |lu κ u₀ t p - u₀| ^ 2 ≤ M * ‖Y (lu κ u₀ t p)‖ ^ 2) :
    ‖lposD1 Y Y' κ u₀ t p‖ ≤ p / κ * (M + 1) * ‖lpos Y κ u₀ t p‖ ∧
    ‖lposD2 Y Y' κ u₀ t p‖ ≤
      ((1 / κ + (p / κ) ^ 2) * (M + 1) + (p / κ) ^ 2 * M) * ‖lpos Y κ u₀ t p‖ := by
  rw [norm_lpos]
  set u := lu κ u₀ t p with hu
  set r := lr κ p with hr
  set R := ‖Y u‖ with hRdef
  have hr0 : 0 < r := lr_pos κ p
  have hR0 : 0 < R := norm_pos_iff.2 hY
  have ha : 0 ≤ p / κ := div_nonneg hp hκ.le
  have hW : ‖((u - u₀ : ℝ) : ℂ) * Y' u - Y u‖ ≤ (M + 1) * R := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    linarith
  constructor
  · rw [lposD1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc p / κ * r * ‖((u - u₀ : ℝ) : ℂ) * Y' u - Y u‖ ≤ p / κ * r * ((M + 1) * R) :=
          mul_le_mul_of_nonneg_left hW (by positivity)
      _ = _ := by ring
  · rw [lposD2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, norm_logField_one hY, ← hRdef,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p / κ) ^ 2 * r * (u - u₀) ^ 2)]
    have hc1 : |1 / κ * r - (p / κ) ^ 2 * r| ≤ (1 / κ + (p / κ) ^ 2) * r := by
      rw [abs_le]
      have : 0 ≤ 1 / κ * r := by positivity
      have : 0 ≤ (p / κ) ^ 2 * r := by positivity
      constructor <;> nlinarith
    have t1 : |1 / κ * r - (p / κ) ^ 2 * r| * ‖((u - u₀ : ℝ) : ℂ) * Y' u - Y u‖ ≤
        (1 / κ + (p / κ) ^ 2) * r * ((M + 1) * R) :=
      mul_le_mul hc1 hW (norm_nonneg _) (by positivity)
    have hsq : (u - u₀) ^ 2 = |u - u₀| ^ 2 := (sq_abs _).symm
    have t2 : (p / κ) ^ 2 * r * (u - u₀) ^ 2 * R⁻¹ ≤ (p / κ) ^ 2 * r * (M * R) := by
      rw [hsq, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← div_eq_mul_inv, div_le_iff₀ hR0]
      nlinarith
    nlinarith

/-- Velocity: `|∂_p y'| ≤ √κ a M`, `|∂_p² y'| ≤ √κ (1/κ + a²) M + 3 M a² (√κ |Y'|)`. -/
theorem lvel_deriv_bounds (hκ : 0 < κ) (hp : 0 ≤ p) (hY : Y (lu κ u₀ t p) ≠ 0)
    (h3 : |lu κ u₀ t p - u₀| ≤ M * ‖Y (lu κ u₀ t p)‖)
    (h5 : |lu κ u₀ t p - u₀| ^ 2 ≤ M * ‖Y (lu κ u₀ t p)‖ ^ 2) :
    ‖lvelD1 Y κ u₀ t p‖ ≤ Real.sqrt κ * (p / κ) * M ∧
    ‖lvelD2 Y Y' κ u₀ t p‖ ≤ Real.sqrt κ * (1 / κ + (p / κ) ^ 2) * M +
      3 * M * (p / κ) ^ 2 * (Real.sqrt κ * ‖Y' (lu κ u₀ t p)‖) := by
  set u := lu κ u₀ t p with hu
  set R := ‖Y u‖ with hRdef
  set s := Real.sqrt κ with hs
  have hR0 : 0 < R := norm_pos_iff.2 hY
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ha : 0 ≤ p / κ := div_nonneg hp hκ.le
  have hM : 0 ≤ M := by
    have := (abs_nonneg (u - u₀)).trans h3
    exact nonneg_of_mul_nonneg_left this hR0
  have hq : |u - u₀| * R⁻¹ ≤ M := by
    rw [← div_eq_mul_inv, div_le_iff₀ hR0]; exact h3
  constructor
  · rw [lvelD1, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_logField_one hY, ← hRdef,
      abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_nonneg ha]
    calc s * (p / κ) * |u - u₀| * R⁻¹ = s * (p / κ) * (|u - u₀| * R⁻¹) := by ring
      _ ≤ s * (p / κ) * M := mul_le_mul_of_nonneg_left hq (by positivity)
  · rw [lvelD2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, norm_logField_one hY, ← hRdef, abs_mul, abs_mul, abs_of_nonneg hs0,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / κ + (p / κ) ^ 2), abs_mul, abs_mul,
      abs_of_nonneg hs0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p / κ) ^ 2), abs_pow]
    have hY3 := norm_logY3_le (Y' := Y') hY
    rw [← hRdef] at hY3
    have t1 : s * (1 / κ + (p / κ) ^ 2) * |u - u₀| * R⁻¹ ≤ s * (1 / κ + (p / κ) ^ 2) * M := by
      calc s * (1 / κ + (p / κ) ^ 2) * |u - u₀| * R⁻¹ =
            s * (1 / κ + (p / κ) ^ 2) * (|u - u₀| * R⁻¹) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hq (by positivity)
    have hY'0 : 0 ≤ ‖Y' u‖ := norm_nonneg _
    have t2 : |u - u₀| ^ 2 * ‖logY3 Y Y' u‖ ≤ 3 * M * ‖Y' u‖ := by
      calc |u - u₀| ^ 2 * ‖logY3 Y Y' u‖ ≤ (M * R ^ 2) * (3 * ‖Y' u‖ / R ^ 2) :=
            mul_le_mul h5 hY3 (norm_nonneg _) (by positivity)
        _ = 3 * M * ‖Y' u‖ := by field_simp
    have t2' : s * (p / κ) ^ 2 * |u - u₀| ^ 2 * ‖logY3 Y Y' u‖ ≤
        3 * M * (p / κ) ^ 2 * (s * ‖Y' u‖) := by
      calc s * (p / κ) ^ 2 * |u - u₀| ^ 2 * ‖logY3 Y Y' u‖ =
            s * (p / κ) ^ 2 * (|u - u₀| ^ 2 * ‖logY3 Y Y' u‖) := by ring
        _ ≤ s * (p / κ) ^ 2 * (3 * M * ‖Y' u‖) := mul_le_mul_of_nonneg_left t2 (by positivity)
        _ = _ := by ring
    linarith

/-- `κ log(2 + |u|) ≤ κ (2 + |u₀| + |t|√κ) + p²/2`. -/
theorem kappa_log_le (hκ : 0 < κ) :
    κ * Real.log (2 + |lu κ u₀ t p|) ≤ κ * (2 + |u₀| + |t| * Real.sqrt κ) + p ^ 2 / 2 := by
  have hr0 : 0 < lr κ p := lr_pos κ p
  have hr1 : lr κ p ≤ 1 := by
    rw [lr, Real.exp_le_one_iff]
    have : 0 ≤ p ^ 2 / (2 * κ) := by positivity
    rw [neg_div]; linarith
  have hs0 : 0 ≤ Real.sqrt κ := Real.sqrt_nonneg _
  set X := 2 + |u₀| + |t| * Real.sqrt κ with hX
  have hX0 : 0 < X := by positivity
  have hu : 2 + |lu κ u₀ t p| ≤ X / lr κ p := by
    rw [le_div_iff₀ hr0]
    have h1 : |lu κ u₀ t p| ≤ |u₀| + |t| * Real.sqrt κ / lr κ p := by
      rw [lu]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_mul, abs_of_nonneg hs0, abs_of_pos hr0]
    have h2 : (2 + |u₀|) * lr κ p ≤ 2 + |u₀| := by
      have : 0 ≤ 2 + |u₀| := by positivity
      nlinarith
    have h3 : |t| * Real.sqrt κ / lr κ p * lr κ p = |t| * Real.sqrt κ := by
      field_simp
    nlinarith
  have hlog : Real.log (2 + |lu κ u₀ t p|) ≤ Real.log X + p ^ 2 / (2 * κ) := by
    calc Real.log (2 + |lu κ u₀ t p|) ≤ Real.log (X / lr κ p) :=
          Real.log_le_log (by positivity) hu
      _ = Real.log X - Real.log (lr κ p) := Real.log_div hX0.ne' hr0.ne'
      _ = Real.log X + p ^ 2 / (2 * κ) := by rw [lr, Real.log_exp]; ring
  have hlX : Real.log X ≤ X := (Real.log_le_sub_one_of_pos hX0).trans (by linarith)
  calc κ * Real.log (2 + |lu κ u₀ t p|) ≤ κ * (Real.log X + p ^ 2 / (2 * κ)) :=
        mul_le_mul_of_nonneg_left hlog hκ.le
    _ ≤ κ * (X + p ^ 2 / (2 * κ)) := by nlinarith
    _ = κ * X + p ^ 2 / 2 := by field_simp

end scalar

/-- Position, scalar form of eq:logcrude: `|y| + |∂_p y| + |∂_p² y| ≤ (Cp/4) n² |y|`. -/
theorem crude_pos_scalar {Y Y' : ℝ → ℂ} {κ u₀ t p M α lam n : ℝ} (hκ : 0 < κ) (hp : 0 ≤ p)
    (hY : Y (lu κ u₀ t p) ≠ 0)
    (h4 : |lu κ u₀ t p - u₀| * ‖Y' (lu κ u₀ t p)‖ ≤ M * ‖Y (lu κ u₀ t p)‖)
    (h5 : |lu κ u₀ t p - u₀| ^ 2 ≤ M * ‖Y (lu κ u₀ t p)‖ ^ 2) (hM0 : 0 ≤ M)
    (hn2 : 1 ≤ n ^ 2) (han : p / κ ≤ α * n ^ 2) (hiκn : 1 / κ ≤ 2 / lam * n ^ 2)
    (ha2 : (p / κ) ^ 2 ≤ α ^ 2 * n ^ 2) :
    ‖lpos Y κ u₀ t p‖ + ‖lposD1 Y Y' κ u₀ t p‖ + ‖lposD2 Y Y' κ u₀ t p‖ ≤
      (1 + α * (M + 1) + (2 / lam + α ^ 2) * (M + 1) + α ^ 2 * M) * n ^ 2 * ‖lpos Y κ u₀ t p‖ := by
  obtain ⟨hd1, hd2⟩ := lpos_deriv_bounds (Y' := Y') hκ hp hY h4 h5
  set P := ‖lpos Y κ u₀ t p‖ with hPdef
  have hP0 : 0 ≤ P := norm_nonneg _
  set a := p / κ with ha
  have e1 : a * (M + 1) ≤ α * n ^ 2 * (M + 1) := mul_le_mul_of_nonneg_right han (by linarith)
  have e2 : (1 / κ + a ^ 2) * (M + 1) ≤ (2 / lam * n ^ 2 + α ^ 2 * n ^ 2) * (M + 1) :=
    mul_le_mul_of_nonneg_right (add_le_add hiκn ha2) (by linarith)
  have e3 : a ^ 2 * M ≤ α ^ 2 * n ^ 2 * M := mul_le_mul_of_nonneg_right ha2 hM0
  have hcoef : 1 + a * (M + 1) + ((1 / κ + a ^ 2) * (M + 1) + a ^ 2 * M) ≤
      (1 + α * (M + 1) + (2 / lam + α ^ 2) * (M + 1) + α ^ 2 * M) * n ^ 2 := by
    have e4 : (1 + α * (M + 1) + (2 / lam + α ^ 2) * (M + 1) + α ^ 2 * M) * n ^ 2 =
        n ^ 2 + α * n ^ 2 * (M + 1) + (2 / lam * n ^ 2 + α ^ 2 * n ^ 2) * (M + 1) +
          α ^ 2 * n ^ 2 * M := by ring
    linarith
  have hm := mul_le_mul_of_nonneg_right hcoef hP0
  have e5 : (1 + a * (M + 1) + ((1 / κ + a ^ 2) * (M + 1) + a ^ 2 * M)) * P =
      P + a * (M + 1) * P + ((1 / κ + a ^ 2) * (M + 1) + a ^ 2 * M) * P := by ring
  linarith

/-- Velocity, scalar form of eq:logcrude: `|y'| + |∂_p y'| + |∂_p² y'| ≤ (Cv/4) n²`. -/
theorem crude_vel_scalar {Y Y' : ℝ → ℂ} {κ u₀ t p M α lam n V : ℝ} (hκ : 0 < κ) (hp : 0 ≤ p)
    (hY : Y (lu κ u₀ t p) ≠ 0)
    (h3 : |lu κ u₀ t p - u₀| ≤ M * ‖Y (lu κ u₀ t p)‖)
    (h5 : |lu κ u₀ t p - u₀| ^ 2 ≤ M * ‖Y (lu κ u₀ t p)‖ ^ 2) (hM0 : 0 ≤ M) (hlam : 0 < lam)
    (hκl : κ ≤ lam)
    (hn2 : 1 ≤ n ^ 2) (han : p / κ ≤ α * n ^ 2) (hiκn : 1 / κ ≤ 2 / lam * n ^ 2)
    (ha2 : (p / κ) ^ 2 ≤ α ^ 2 * n ^ 2) (hWV : Real.sqrt κ * ‖Y' (lu κ u₀ t p)‖ ≤ V) :
    Real.sqrt κ * ‖Y' (lu κ u₀ t p)‖ + ‖lvelD1 Y κ u₀ t p‖ + ‖lvelD2 Y Y' κ u₀ t p‖ ≤
      (V + (1 + lam) * α * M + (1 + 2 / lam + (1 + lam) * α ^ 2) * M + 3 * M * α ^ 2 * V) *
        n ^ 2 := by
  obtain ⟨hv1, hv2⟩ := lvel_deriv_bounds (Y' := Y') hκ hp hY h3 h5
  set s := Real.sqrt κ with hs
  set W := s * ‖Y' (lu κ u₀ t p)‖ with hW
  set a := p / κ with ha
  have ha0 : 0 ≤ a := div_nonneg hp hκ.le
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = κ := Real.sq_sqrt hκ.le
  have hW0 : 0 ≤ W := by positivity
  have hV0 : 0 ≤ V := hW0.trans hWV
  have hs1 : s ≤ 1 + κ := by
    have := sq_nonneg (s - 1)
    nlinarith
  have hsl : s ≤ 1 + lam := by linarith
  have hsκ : s * (1 / κ) ≤ 1 + 1 / κ := by
    have e : s * (1 / κ) = s / κ := by ring
    rw [e, div_le_iff₀ hκ]
    have e' : (1 + 1 / κ) * κ = κ + 1 := by field_simp
    rw [e']; linarith
  have f1 : s * a * M ≤ (1 + lam) * α * M * n ^ 2 := by
    have g : s * a ≤ (1 + lam) * (α * n ^ 2) := mul_le_mul hsl han ha0 (by linarith)
    have := mul_le_mul_of_nonneg_right g hM0
    linarith
  have g1 : s * (1 / κ) ≤ (1 + 2 / lam) * n ^ 2 := by
    have e : (1 + 2 / lam) * n ^ 2 = n ^ 2 + 2 / lam * n ^ 2 := by ring
    linarith
  have g2 : s * a ^ 2 ≤ (1 + lam) * (α ^ 2 * n ^ 2) :=
    mul_le_mul hsl ha2 (by positivity) (by linarith)
  have f2 : s * (1 / κ + a ^ 2) * M ≤ (1 + 2 / lam + (1 + lam) * α ^ 2) * M * n ^ 2 := by
    have g : s * (1 / κ + a ^ 2) ≤ (1 + 2 / lam + (1 + lam) * α ^ 2) * n ^ 2 := by
      have e : s * (1 / κ + a ^ 2) = s * (1 / κ) + s * a ^ 2 := by ring
      have e' : (1 + 2 / lam + (1 + lam) * α ^ 2) * n ^ 2 =
          (1 + 2 / lam) * n ^ 2 + (1 + lam) * (α ^ 2 * n ^ 2) := by ring
      linarith
    have := mul_le_mul_of_nonneg_right g hM0
    linarith
  have f3 : 3 * M * a ^ 2 * W ≤ 3 * M * α ^ 2 * V * n ^ 2 := by
    have g : a ^ 2 * W ≤ α ^ 2 * n ^ 2 * V := mul_le_mul ha2 hWV hW0 (by positivity)
    have := mul_le_mul_of_nonneg_left g (by positivity : (0 : ℝ) ≤ 3 * M)
    linarith
  have f0 : W ≤ V * n ^ 2 := by
    have := mul_le_mul_of_nonneg_left hn2 hV0
    linarith
  have e : (V + (1 + lam) * α * M + (1 + 2 / lam + (1 + lam) * α ^ 2) * M + 3 * M * α ^ 2 * V) *
      n ^ 2 = V * n ^ 2 + (1 + lam) * α * M * n ^ 2 +
        (1 + 2 / lam + (1 + lam) * α ^ 2) * M * n ^ 2 + 3 * M * α ^ 2 * V * n ^ 2 := by ring
  linarith

/-- `√κ |Y'(u)| ≤ √(M B₀)` on `|t| ≤ 1`, `κ ≤ λ`, `0 < p ≤ p₂`, `|u₀| ≤ U`. -/
theorem sqrt_kappa_speed_le {Y' : ℝ → ℂ} {κ u₀ t p M lam U p₂ : ℝ} (hκ : 0 < κ) (hκl : κ ≤ lam)
    (hp : 0 ≤ p) (hkp : p ≤ p₂) (hu₀ : |u₀| ≤ U) (ht1 : |t| ≤ 1) (hM0 : 0 ≤ M)
    (h2 : ‖Y' (lu κ u₀ t p)‖ ^ 2 ≤ M * Real.log (2 + |lu κ u₀ t p|)) :
    Real.sqrt κ * ‖Y' (lu κ u₀ t p)‖ ≤ Real.sqrt (M * (lam * (3 + U + lam) + p₂ ^ 2 / 2)) := by
  set s := Real.sqrt κ with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = κ := Real.sq_sqrt hκ.le
  have hlam : 0 < lam := hκ.trans_le hκl
  have hs1 : s ≤ 1 + κ := by
    have := sq_nonneg (s - 1)
    nlinarith
  have hsl : s ≤ 1 + lam := by linarith
  apply Real.le_sqrt_of_sq_le
  have hL := kappa_log_le (u₀ := u₀) (t := t) (p := p) hκ
  have hk1 : p ^ 2 ≤ p₂ ^ 2 := pow_le_pow_left₀ hp hkp 2
  have hts : |t| * s ≤ 1 + lam := by
    calc |t| * s ≤ 1 * (1 + lam) := mul_le_mul ht1 hsl hs0 zero_le_one
      _ = 1 + lam := one_mul _
  have hX : κ * (2 + |u₀| + |t| * s) ≤ lam * (3 + U + lam) := by
    have : 2 + |u₀| + |t| * s ≤ 3 + U + lam := by linarith
    exact mul_le_mul hκl this (by positivity) hlam.le
  have hκL : κ * Real.log (2 + |lu κ u₀ t p|) ≤ lam * (3 + U + lam) + p₂ ^ 2 / 2 := by linarith
  calc (s * ‖Y' (lu κ u₀ t p)‖) ^ 2 = κ * ‖Y' (lu κ u₀ t p)‖ ^ 2 := by rw [mul_pow, hss]
    _ ≤ κ * (M * Real.log (2 + |lu κ u₀ t p|)) := mul_le_mul_of_nonneg_left h2 hκ.le
    _ = M * (κ * Real.log (2 + |lu κ u₀ t p|)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hκL hM0

/-- Conjunct (c) of I1-C2 (eq:logcrude) for the witness `Psi lam`, `0 ≤ j ≤ 2`, on `|t| ≤ N^{-H}`. -/
theorem Psi_crude {d : ℕ} {lam H : ℝ} (hlam : 0 < lam) (hH : 0 < H) {K : Set (PairParam d)}
    (hK : IsCompact K) (hdom : ∀ k ∈ K, IsPairParamDomain 0 k) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ k ∈ K, ∀ t : ℝ, |t| ≤ (N : ℝ) ^ (-H) → ∀ j ≤ 2,
      ‖iteratedFDeriv ℝ j
          (fun q : ℝ × Pos d × Pos d => (Psi lam N (q.1, k.2.1, q.2.1, q.2.2, k.2.2.2.2) t 0).1)
          (k.1, k.2.2.1, k.2.2.2.1)‖ ≤ C * (N : ℝ) ^ 2 * ‖(Psi lam N k t 0).1‖ ∧
      ‖iteratedFDeriv ℝ j
          (fun q : ℝ × Pos d × Pos d => (Psi lam N (q.1, k.2.1, q.2.1, q.2.2, k.2.2.2.2) t 0).2)
          (k.1, k.2.2.1, k.2.2.2.1)‖ ≤ C * (N : ℝ) ^ 2 := by
  obtain ⟨p₂, b₁, b₂, U, hp₂, hb₁, hU, hK'⟩ := compact_param_bounds hK hdom
  obtain ⟨M, hM1, hMb⟩ := profile_bounds (b₂ := b₂) hb₁ hU
  have hM0 : 0 ≤ M := by linarith
  have hα0 : 0 ≤ 2 * p₂ / lam := by positivity
  set V := Real.sqrt (M * (lam * (3 + U + lam) + p₂ ^ 2 / 2)) with hV
  set Cp := 4 * (1 + 2 * p₂ / lam * (M + 1) + (2 / lam + (2 * p₂ / lam) ^ 2) * (M + 1) +
    (2 * p₂ / lam) ^ 2 * M) with hCp
  set Cv := 4 * (V + (1 + lam) * (2 * p₂ / lam) * M +
    (1 + 2 / lam + (1 + lam) * (2 * p₂ / lam) ^ 2) * M + 3 * M * (2 * p₂ / lam) ^ 2 * V) with hCv
  refine ⟨max Cp Cv, eventually_atTop.2 ⟨1, fun N hN k hk t ht j hj => ?_⟩⟩
  obtain ⟨hp, -, hb, hA, hB, hAB⟩ := hdom k hk
  obtain ⟨hkp, hkb, hku⟩ := hK' k hk
  have hN0 : 0 < N := hN
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hnn : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hn2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hκe : pairKappa 0 lam N = lam / (2 * N) := pairKappa_zero_eq lam N
  have hκ : 0 < pairKappa 0 lam N := pairKappa_pos hlam hN0
  have hκl : pairKappa 0 lam N ≤ lam := by
    rw [hκe, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * N by linarith) hlam.le
    linarith
  have hiκ : 1 / pairKappa 0 lam N = 2 / lam * N := by rw [hκe]; field_simp
  have ha : k.1 / pairKappa 0 lam N ≤ 2 * p₂ / lam * N := by
    have e : k.1 / pairKappa 0 lam N = 2 / lam * N * k.1 := by rw [hκe]; field_simp
    have e2 : 2 * p₂ / lam * N = 2 / lam * N * p₂ := by ring
    rw [e, e2]
    exact mul_le_mul_of_nonneg_left hkp (by positivity)
  have ha0 : 0 ≤ k.1 / pairKappa 0 lam N := div_nonneg hp.le hκ.le
  have ha2 : (k.1 / pairKappa 0 lam N) ^ 2 ≤ (2 * p₂ / lam) ^ 2 * (N : ℝ) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ ha0 ha 2
  have han : k.1 / pairKappa 0 lam N ≤ 2 * p₂ / lam * (N : ℝ) ^ 2 :=
    ha.trans (mul_le_mul_of_nonneg_left hnn hα0)
  have hiκn : 1 / pairKappa 0 lam N ≤ 2 / lam * (N : ℝ) ^ 2 := by
    rw [hiκ]; exact mul_le_mul_of_nonneg_left hnn (by positivity)
  have ht1 : |t| ≤ 1 := ht.trans (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith))
  have hP := isLogPair_logPair (hb rfl)
  obtain ⟨hc3, hc2⟩ := IsLogPair.contDiff hP
  obtain ⟨-, h2, h3, h4, h5⟩ := hMb k.2.1 hkb _ _ hP
    (lu (pairKappa 0 lam N) k.2.2.2.2 t k.1) k.2.2.2.2 hku
  constructor
  · have hpl := norm_iteratedFDeriv_planeMap_le
      (f := lpos (logPair k.2.1).1 (pairKappa 0 lam N) k.2.2.2.2 t)
      (contDiff_lpos (hc3.of_le (by norm_num)) _ _ _) (k.1, k.2.2.1, k.2.2.2.1) hA hB hj
    rw [deriv_lpos hP hκ, iteratedDeriv_two_lpos hP hκ] at hpl
    have hs := crude_pos_scalar hκ hp.le (hP.ne _) h4 h5 hM0 hn2 han hiκn ha2
    have hnorm : ‖(Psi lam N k t 0).1‖ =
        ‖lpos (logPair k.2.1).1 (pairKappa 0 lam N) k.2.2.2.2 t k.1‖ := by
      rw [norm_lpos]
      exact norm_planeMap_lpos hA hB hAB _ _ _ _ _
    rw [hnorm]
    refine hpl.trans ?_
    have hP0 := norm_nonneg (lpos (logPair k.2.1).1 (pairKappa 0 lam N) k.2.2.2.2 t k.1)
    have hm : Cp * (N : ℝ) ^ 2 ≤ max Cp Cv * (N : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hm' := mul_le_mul_of_nonneg_right hm hP0
    rw [hCp] at hm' ⊢
    linarith
  · have hvl := norm_iteratedFDeriv_planeMap_le
      (f := lvel (logPair k.2.1).2 (pairKappa 0 lam N) k.2.2.2.2 t)
      (contDiff_lvel hc2 _ _ _) (k.1, k.2.2.1, k.2.2.2.1) hA hB hj
    rw [deriv_lvel hP hκ, iteratedDeriv_two_lvel hP hκ, norm_lvel] at hvl
    have hWV := sqrt_kappa_speed_le hκ hκl hp.le hkp hku ht1 hM0 h2
    have hs := crude_vel_scalar hκ hp.le (hP.ne _) h3 h5 hM0 hlam hκl hn2 han hiκn ha2 hWV
    refine hvl.trans ?_
    have hm : Cv * (N : ℝ) ^ 2 ≤ max Cp Cv * (N : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    rw [hCv] at hm ⊢
    linarith

end KineticRiesz.Impl.LaneG.I1C2
