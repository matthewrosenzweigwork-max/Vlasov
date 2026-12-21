module
public import KineticRiesz.Pro.MainCMoment
public import KineticRiesz.Pro.MainCBudget
public import KineticRiesz.Impl.LaneC.LemFieldderKbound

/-! Lower dyadic scales. Choose an exponent strictly between 1/c₂
and d-(1+s) and apply the uniform weighted potential bound. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.LaneC.Sec2
open KineticRiesz.Impl.LaneC.PairFlow KineticRiesz.Impl.LaneE.Criterion

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

noncomputable def near (K : Pos d → Pos d) (χ : Pos d → ℝ) (r : ℝ) (y : Pos d) :=
  χ (r⁻¹ • y) • K y

theorem near_add_far (K : Pos d → Pos d) (hχ : IsRadialCutoff χ) (r : ℝ) (y : Pos d) :
    near K χ r y + Kfar K χ r y = K y := by
  unfold near Kfar
  split_ifs with hy
  · subst y
    simp [hχ.2.2.2.1 0 (by simp)]
  rw [← add_smul, add_sub_cancel, one_smul]

theorem measurable_near (hK : Measurable K) (hχ : IsRadialCutoff χ) (r : ℝ) :
    Measurable (near K χ r) :=
  (hχ.1.continuous.measurable.comp (show Measurable (fun y : Pos d => r⁻¹ • y) by fun_prop)).smul hK

theorem near_majorant {s CK : ℝ} (hK : KernelBounds s CK K) (hχ : IsRadialCutoff χ)
    {r u : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) (hu : 0 < u) {y : Pos d} (hy : y ≠ 0) :
    ‖near K χ r y‖ ≤ (max CK 0 * 2 ^ u * r ^ u) * (1 + ‖y‖ ^ (-(1 + s + u))) := by
  have hny := norm_pos_iff.mpr hy
  have hχ' := radialCutoff_mem_Icc hχ (r⁻¹ • y)
  rw [near, norm_smul, Real.norm_eq_abs, abs_of_nonneg hχ'.1]
  by_cases h : ‖y‖ ≤ 2 * r
  · have hk := (hK 0 (by norm_num)).1 y hny (by linarith)
    simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero] at hk
    have he : ‖y‖ ^ (-(1 + s)) = ‖y‖ ^ u * ‖y‖ ^ (-(1 + s + u)) := by
      rw [← Real.rpow_add hny]; ring_nf
    have hp : ‖y‖ ^ u ≤ (2 : ℝ) ^ u * r ^ u := by
      rw [← Real.mul_rpow (by norm_num) hr.le]
      exact Real.rpow_le_rpow hny.le h hu.le
    refine (mul_le_of_le_one_left (norm_nonneg _) hχ'.2).trans (hk.trans ?_)
    rw [he, ← mul_assoc, mul_assoc (max CK 0) _ (r ^ u)]
    exact mul_le_mul
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left hp (le_max_right _ _)))
      (le_add_of_nonneg_left zero_le_one) (by positivity) (by positivity)
  · have hz := hχ.2.2.2.2 (r⁻¹ • y) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul,
        lt_div_iff₀ hr]; exact lt_of_not_ge h)
    rw [hz, zero_mul]
    positivity

theorem near_moment (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (hχ : IsRadialCutoff χ)
    {u : ℝ} (hu : 0 < u) (hud : 1 + s + u < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc (0 : ℝ) (1/2), ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos d,
      ∫⁻ y, ‖near K χ r (x-y.1)‖ₑ ∂densMeas (f t) ≤ ENNReal.ofReal (C * r^u) := by
  obtain ⟨Z, hZ, -⟩ := KineticRiesz.LaneE.twoTimeFlow_existsUnique hd hK2 hs hKb hr hw hsol
  obtain ⟨B,hB,h⟩ := repeat_weight_total hd hK2 hs hKb hr hw hsol hZ (by positivity) hud
  refine ⟨max CK 0 * 2 ^ u * B, by positivity, ?_⟩
  intro r hR t ht x
  have hr0 := hR.1
  have hm := (hsol.regular t ht).1.continuous.measurable.ennreal_ofReal
  rw [densMeas, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    mul_right_comm _ B, ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ (mul_le_mul_right (h t ht x) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ((ae_fst_ne (by omega) x).mono fun y hy => ?_)
  simp only [Pi.mul_apply]
  rw [mul_comm, ← mul_assoc, ← ofReal_norm, ← ENNReal.ofReal_mul (show 0 ≤ max CK 0 * 2 ^ u * r ^ u by positivity)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (near_majorant hKb hχ hR.1 hR.2 hu (sub_ne_zero.mpr (Ne.symm hy)))) _

#print axioms near_moment
end KineticRiesz.Pro.MainC
