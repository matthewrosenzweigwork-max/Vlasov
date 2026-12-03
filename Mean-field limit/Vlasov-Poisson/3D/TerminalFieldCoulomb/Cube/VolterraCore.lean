import Mathlib
import TerminalFieldCoulomb.Cube.MinkowskiIntegral
import TerminalFieldCoulomb.Frozen.Space

/-!
# The deterministic (pathwise) core of `cube_volterra` (manuscript the corresponding source passage)

For one fixed sample and one terminal time `t`, the source combines four ingredients into
`(cube:volterra)`:
* the residual identity on the ball `B_{R_N}`: `|D_t(x) - ∫₀ᵗ T_{s,t}c(s)(x) ds| ≤ ρ`
  (`ρ = C r`, from `cube_mesh_residual`), giving `L^p` norm `≤ |B_R|^{1/p} ρ` there;
* the tail `D_t` off `B_{R_N}` (kept as `‖1_{B_R^c} D_t‖_p`, bounded downstream by
  `C R_N^{-2+3/p}`);
* Minkowski for the time integral (`eLpNorm_intervalIntegral_le`);
* the split of `(0, t]` into nonexceptional times (`cube_operator` clause 1:
  `‖T_{s,t}c‖_p ≤ C_T p (t-s)(‖D_s‖_p + a²)`) and exceptional times (clause 2, a uniform bound
  `Kexc`, on a set of measure `≤ δ`, `δ = N⁻³⁰`).

`volterra_core` is the resulting inequality in `ℝ≥0∞` (no junk values: the time integral is a
lower Lebesgue integral).  `lintegral_volterra_toReal` converts its time integral to the real
integral `C_T p ∫₀ᵗ (t-s)(‖D_s‖_p + a²) ds` under a uniform finite bound on `‖D_s‖_p` over
`(0, t]` (no junk Bochner integral).  The exceptional set need not be measurable.
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Metric Function
open scoped ENNReal
open TerminalFieldCoulomb

/-- **Ball/tail split with a residual**: if `‖D(x) - I(x)‖ ≤ ρ` on `B_R`, then
`‖D‖_p ≤ |B_R|^{1/p} ρ + ‖I‖_p + ‖1_{B_R^c} D‖_p`. -/
theorem eLpNorm_le_ball_residual_add {D I : Space → Space} (hD : AEStronglyMeasurable D volume)
    (hI : AEStronglyMeasurable I volume) {R ρ : ℝ}
    (hres : ∀ x ∈ closedBall (0 : Space) R, ‖D x - I x‖ ≤ ρ) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm D (ENNReal.ofReal p) volume ≤
      volume (closedBall (0 : Space) R) ^ p⁻¹ * ENNReal.ofReal ρ +
        eLpNorm I (ENNReal.ofReal p) volume +
        eLpNorm ((closedBall (0 : Space) R)ᶜ.indicator D) (ENNReal.ofReal p) volume := by
  set B := closedBall (0 : Space) R
  have hB : MeasurableSet B := measurableSet_closedBall
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  have e : D = B.indicator (D - I) + B.indicator I + Bᶜ.indicator D := by
    funext x
    by_cases hx : x ∈ B <;> simp [hx]
  have hres' : eLpNorm (B.indicator (D - I)) (ENNReal.ofReal p) volume ≤
      volume B ^ p⁻¹ * ENNReal.ofReal ρ := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hB]
    refine (eLpNorm_le_of_ae_bound (hD.sub hI).restrict
      (ae_restrict_of_forall_mem hB fun x hx => hres x hx)).trans (le_of_eq ?_)
    rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal (by linarith)]
  calc eLpNorm D (ENNReal.ofReal p) volume
      = eLpNorm (B.indicator (D - I) + B.indicator I + Bᶜ.indicator D) (ENNReal.ofReal p)
          volume := by rw [← e]
    _ ≤ eLpNorm (B.indicator (D - I) + B.indicator I) (ENNReal.ofReal p) volume +
          eLpNorm (Bᶜ.indicator D) (ENNReal.ofReal p) volume :=
        eLpNorm_add_le hp1
    _ ≤ (eLpNorm (B.indicator (D - I)) (ENNReal.ofReal p) volume +
          eLpNorm (B.indicator I) (ENNReal.ofReal p) volume) +
          eLpNorm (Bᶜ.indicator D) (ENNReal.ofReal p) volume := by
        gcongr; exact eLpNorm_add_le hp1
    _ ≤ _ := by
        gcongr
        exact eLpNorm_indicator_le _ hB

/-- **Exceptional/nonexceptional split of a time integral**: with `G ≤ g` off `Exc` and
`G ≤ Kexc` on `Exc` (in `(0, t]`), and `|Exc ∩ (0, t]| ≤ δ` (`Exc` arbitrary),
`∫_{(0,t]} G ≤ Kexc δ + ∫_{(0,t]} g`. -/
theorem lintegral_Ioc_split_exceptional {G g : ℝ → ℝ≥0∞} {t : ℝ} (Exc : Set ℝ) {Kexc δ : ℝ≥0∞}
    (hnon : ∀ s ∈ Ioc 0 t, s ∉ Exc → G s ≤ g s)
    (hexc : ∀ s ∈ Ioc 0 t, s ∈ Exc → G s ≤ Kexc)
    (hδ : volume.restrict (Ioc 0 t) Exc ≤ δ) :
    ∫⁻ s in Ioc 0 t, G s ≤ Kexc * δ + ∫⁻ s in Ioc 0 t, g s := by
  set S := toMeasurable (volume.restrict (Ioc 0 t)) Exc
  have hS : MeasurableSet S := measurableSet_toMeasurable _ _
  have hle : ∀ s ∈ Ioc 0 t, G s ≤ S.indicator (fun _ => Kexc) s + g s := by
    intro s hs
    by_cases hx : s ∈ Exc
    · rw [indicator_of_mem (subset_toMeasurable _ _ hx)]
      exact (hexc s hs hx).trans le_self_add
    · exact (hnon s hs hx).trans le_add_self
  calc ∫⁻ s in Ioc 0 t, G s
      ≤ ∫⁻ s in Ioc 0 t, (S.indicator (fun _ => Kexc) s + g s) :=
        lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc hle)
    _ = Kexc * volume.restrict (Ioc 0 t) S + ∫⁻ s in Ioc 0 t, g s := by
        rw [lintegral_add_left (measurable_const.indicator hS), lintegral_indicator_const hS]
    _ ≤ Kexc * δ + ∫⁻ s in Ioc 0 t, g s := by
        rw [measure_toMeasurable]
        gcongr

/-- **Pathwise Volterra core** (the corresponding source passage): with the residual bound `ρ` on `B_R`, cube_operator's
nonexceptional bound `‖F_s‖_p ≤ K p (t-s)(‖D_s‖_p + a²)` off `Exc`, a bound `Kexc` on `Exc`
(of measure `≤ δ` in `(0, t]`), and `F` jointly a.e.-strongly measurable,
`‖D_t‖_p ≤ |B_R|^{1/p} ρ + ‖1_{B_R^c} D_t‖_p + Kexc δ + ∫_{(0,t]} K p (t-s)(‖D_s‖_p + a²) ds`. -/
theorem volterra_core {D F : ℝ → Space → Space} {t : ℝ} (ht : 0 ≤ t)
    (hF : AEStronglyMeasurable (uncurry F) ((volume.restrict (Ioc 0 t)).prod volume))
    (hDt : AEStronglyMeasurable (D t) volume) {R ρ : ℝ}
    (hres : ∀ x ∈ closedBall (0 : Space) R, ‖D t x - ∫ s in (0 : ℝ)..t, F s x‖ ≤ ρ)
    {p : ℝ} (hp : 1 ≤ p) {K a : ℝ} (Exc : Set ℝ) {Kexc δ : ℝ≥0∞}
    (hnon : ∀ s ∈ Ioc 0 t, s ∉ Exc → eLpNorm (F s) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (K * p * (t - s)) *
        (eLpNorm (D s) (ENNReal.ofReal p) volume + ENNReal.ofReal (a ^ 2)))
    (hexc : ∀ s ∈ Ioc 0 t, s ∈ Exc → eLpNorm (F s) (ENNReal.ofReal p) volume ≤ Kexc)
    (hδ : volume.restrict (Ioc 0 t) Exc ≤ δ) :
    eLpNorm (D t) (ENNReal.ofReal p) volume ≤
      volume (closedBall (0 : Space) R) ^ p⁻¹ * ENNReal.ofReal ρ +
        eLpNorm ((closedBall (0 : Space) R)ᶜ.indicator (D t)) (ENNReal.ofReal p) volume +
        Kexc * δ +
        ∫⁻ s in Ioc 0 t, ENNReal.ofReal (K * p * (t - s)) *
          (eLpNorm (D s) (ENNReal.ofReal p) volume + ENNReal.ofReal (a ^ 2)) := by
  have hI : AEStronglyMeasurable (fun x => ∫ s in (0 : ℝ)..t, F s x) volume := by
    have h := (hF.prod_swap).integral_prod_right'
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [intervalIntegral.integral_of_le ht, Prod.swap, uncurry]
  have hM := eLpNorm_intervalIntegral_le (ν := (volume : Measure Space)) ht hF hp
  have hsplit := lintegral_Ioc_split_exceptional Exc hnon hexc hδ
  calc eLpNorm (D t) (ENNReal.ofReal p) volume
      ≤ volume (closedBall (0 : Space) R) ^ p⁻¹ * ENNReal.ofReal ρ +
          eLpNorm (fun x => ∫ s in (0 : ℝ)..t, F s x) (ENNReal.ofReal p) volume +
          eLpNorm ((closedBall (0 : Space) R)ᶜ.indicator (D t)) (ENNReal.ofReal p) volume :=
        eLpNorm_le_ball_residual_add hDt hI hres hp
    _ ≤ volume (closedBall (0 : Space) R) ^ p⁻¹ * ENNReal.ofReal ρ +
          (Kexc * δ + ∫⁻ s in Ioc 0 t, ENNReal.ofReal (K * p * (t - s)) *
            (eLpNorm (D s) (ENNReal.ofReal p) volume + ENNReal.ofReal (a ^ 2))) +
          eLpNorm ((closedBall (0 : Space) R)ᶜ.indicator (D t)) (ENNReal.ofReal p) volume := by
        gcongr
        exact hM.trans hsplit
    _ = _ := by ring

/-- **Conversion to the real time integral**: if `‖D_s‖_p ≤ M` on `(0, t]` and `s ↦ ‖D_s‖_p` is
a.e.-measurable there, the `ℝ≥0∞` time integral of `volterra_core` equals
`C p ∫₀ᵗ (t-s)(‖D_s‖_p + a²) ds` (a genuine, integrable real integral). -/
theorem lintegral_volterra_toReal {D : ℝ → Space → Space} {t : ℝ} (ht : 0 ≤ t) {p K a M : ℝ}
    (hK : 0 ≤ K) (hp : 0 ≤ p)
    (hm : AEMeasurable (fun s => eLpNorm (D s) (ENNReal.ofReal p) volume)
      (volume.restrict (Ioc 0 t)))
    (hMb : ∀ s ∈ Ioc 0 t, eLpNorm (D s) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal M) :
    ∫⁻ s in Ioc 0 t, ENNReal.ofReal (K * p * (t - s)) *
        (eLpNorm (D s) (ENNReal.ofReal p) volume + ENNReal.ofReal (a ^ 2)) =
      ENNReal.ofReal (K * p * ∫ s in (0 : ℝ)..t,
        (t - s) * ((eLpNorm (D s) (ENNReal.ofReal p) volume).toReal + a ^ 2)) := by
  set u : ℝ → ℝ := fun s => (t - s) * ((eLpNorm (D s) (ENNReal.ofReal p) volume).toReal + a ^ 2)
  have hu0 : ∀ s ∈ Ioc 0 t, 0 ≤ u s := fun s hs =>
    mul_nonneg (by linarith [hs.2]) (add_nonneg ENNReal.toReal_nonneg (sq_nonneg a))
  have hpt : ∀ s ∈ Ioc 0 t, ENNReal.ofReal (K * p * (t - s)) *
      (eLpNorm (D s) (ENNReal.ofReal p) volume + ENNReal.ofReal (a ^ 2)) =
      ENNReal.ofReal (K * p * u s) := by
    intro s hs
    have hne : eLpNorm (D s) (ENNReal.ofReal p) volume ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hMb s hs)
    rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (sq_nonneg a),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hK hp) (by linarith [hs.2]))]
    congr 1
    simp only [u]; ring
  have hM0 : ∀ s ∈ Ioc 0 t, (eLpNorm (D s) (ENNReal.ofReal p) volume).toReal ≤ max M 0 :=
    fun s hs => (ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
      ((hMb s hs).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
  have hui : Integrable (fun s => K * p * u s) (volume.restrict (Ioc 0 t)) := by
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    refine Integrable.mono' (integrable_const (K * p * (t * (max M 0 + a ^ 2))))
      ((((measurable_const.sub measurable_id).aemeasurable.mul
        (hm.ennreal_toReal.add aemeasurable_const)).const_mul _).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hK hp) (hu0 s hs))]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK hp)
    exact mul_le_mul (by linarith [hs.1]) (by linarith [hM0 s hs])
      (add_nonneg ENNReal.toReal_nonneg (sq_nonneg a))
      (by linarith)
  rw [setLIntegral_congr_fun measurableSet_Ioc hpt,
    ← ofReal_integral_eq_lintegral_ofReal hui
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
        mul_nonneg (mul_nonneg hK hp) (hu0 s hs)),
    integral_const_mul, intervalIntegral.integral_of_le ht]

end TerminalFieldCoulomb.Cube
