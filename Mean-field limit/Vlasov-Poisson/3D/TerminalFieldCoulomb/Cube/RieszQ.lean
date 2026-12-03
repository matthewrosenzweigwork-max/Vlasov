import Mathlib
import TerminalFieldCoulomb.Prescribed.PresFlow
import TerminalFieldCoulomb.Prescribed.Tests
import TerminalFieldCoulomb.Prescribed.PresFlowVolume
import TerminalFieldCoulomb.Potential.Gradient

/-!
# The vector field `Q_{s,t}` of `cube_riesz_repr` (manuscript the corresponding source passage): pointwise bound

`Q_{s,t}(x) = N⁻¹ ∑ᵢ 𝔼_{Zᵢ}[(Jᵢ cᵢ) φ_a(x - Y_t^i)]` (the corresponding source passage), with `Y_t^i` the terminal
position of the prescribed flow from `Zᵢ`, `Jᵢ = D_v Y_t^i` and `cᵢ` held fixed (`rieszQ`).
The weight `wᵢ(x) = 𝔼 φ_a(x - Y_t^i) = P_{s,t}[φ_a(x - ·)](Zᵢ)` is the occupation summand
(the `occU` of the occupation lane with `θ = φ`).

* `norm_rieszQ_le`: `|Q(x)| ≤ (t-s) e^{(1+B)(t-s)} N⁻¹ ∑ᵢ wᵢ(x) |cᵢ|` (from `pres_first_variation`,
  `|Jᵢ| ≤ C_T τ`);
* `continuous_rieszWeight`: `wᵢ` is continuous (hence measurable);
* `lintegral_rieszWeight`: `∫ wᵢ = 1` (Tonelli and the unit mass of `φ_a`).

These feed `cube_riesz_Q_bound` (Cube/RieszQBound) with `K = (t-s)e^{(1+B)(t-s)}`.
The Riesz identity `(cube:Riesz)` itself is not in this file; the is not claimed.
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed
  TerminalFieldCoulomb.Glassey

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The weight `wᵢ(x) = 𝔼 φ_a(x - Y_t)` for the prescribed flow started at `z` at time `s`. -/
noncomputable def rieszWeight (P : Measure Ω) (Bm : ℝ≥0 → Ω → Space) (ν : ℝ)
    (E : ℝ → Space → Space) (φ : Space → ℝ) (a s t : ℝ) (z : Phase) (x : Space) : ℝ :=
  presTransition P Bm ν E s t (fun w => mollScale φ a (x - w.pos)) z

/-- `Q_{s,t}(x) = N⁻¹ ∑ᵢ 𝔼[(Jᵢ cᵢ) φ_a(x - Y_t^i)]`, `Jᵢ cᵢ = D_v Y_t^i [cᵢ]` (the corresponding source passage). -/
noncomputable def rieszQ (P : Measure Ω) (Bm : ℝ≥0 → Ω → Space) (ν : ℝ)
    (E : ℝ → Space → Space) (φ : Space → ℝ) (a s t : ℝ) (N : ℕ) (Z : Fin N → Phase)
    (c : Fin N → Space) (x : Space) : Space :=
  (N : ℝ)⁻¹ • ∑ i, ∫ ω, mollScale φ a (x - (presFlow E (noisePath Bm ν ω) s (Z i) t).pos) •
    posL (fderiv ℝ (fun z => presFlow E (noisePath Bm ν ω) s z t) (Z i) (velIn (c i))) ∂P

variable {P : Measure Ω} [IsProbabilityMeasure P] {Bm : ℝ≥0 → Ω → Space} {ν : ℝ}
  {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} {φ : Space → ℝ}

theorem continuous_rieszWeight (hE : IsLipSpaceField E) (hBm : ∀ r, Measurable (Bm r))
    (hBc : ∀ᵐ ω ∂P, Continuous fun r => Bm r ω) (hφ : IsRadialMollifier φ) {a : ℝ}
    (ha : 0 < a) (s t : ℝ) (z : Phase) :
    Continuous (rieszWeight P Bm ν E φ a s t z) := by
  obtain ⟨M, hM⟩ := hφ.exists_bound_mollScale ha
  have hc := hφ.continuous_mollScale a
  unfold rieszWeight presTransition
  refine continuous_of_dominated (bound := fun _ => M)
    (fun x => aestronglyMeasurable_presFlow hE hBm hBc
      (hc.comp (continuous_const.sub (posL.continuous))) s t z)
    (fun x => Eventually.of_forall fun ω => by simpa using hM _) (integrable_const M)
    (Eventually.of_forall fun ω => hc.comp (continuous_id.sub continuous_const))

/-- Unit mass of the weight: `∫ 𝔼 φ_a(x - Y_t) dx = 1`. -/
theorem lintegral_rieszWeight (hE : IsLipSpaceField E) (hBm : ∀ r, Measurable (Bm r))
    (hBc : ∀ᵐ ω ∂P, Continuous fun r => Bm r ω) (hφ : IsRadialMollifier φ) {a : ℝ}
    (ha : 0 < a) (s t : ℝ) (z : Phase) :
    ∫⁻ x, ENNReal.ofReal (rieszWeight P Bm ν E φ a s t z x) = 1 := by
  obtain ⟨M, hM⟩ := hφ.exists_bound_mollScale ha
  have hc := hφ.continuous_mollScale a
  have h0 := hφ.mollScale_nonneg ha
  obtain ⟨gp, hgp, hgpe⟩ := exists_measurable_path (P := P) hBm hBc ν
  set Y : Ω → Space := fun ω => (presFlow E (gp ω) s z t).pos with hY
  have hYm : Measurable Y :=
    (posL.continuous.comp (continuous_presFlow_path hE s t z)).measurable.comp hgp
  have hcongr : ∀ x, rieszWeight P Bm ν E φ a s t z x = ∫ ω, mollScale φ a (x - Y ω) ∂P := by
    intro x
    refine integral_congr_ae ?_
    filter_upwards [hgpe] with ω hω
    simp only [hY, hω]
  have hint : ∀ x, Integrable (fun ω => mollScale φ a (x - Y ω)) P := fun x =>
    Integrable.mono' (integrable_const M)
      ((hc.measurable.comp (measurable_const.sub hYm)).aestronglyMeasurable)
      (Eventually.of_forall fun ω => by simpa using hM _)
  have hF : Measurable fun p : Space × Ω => ENNReal.ofReal (mollScale φ a (p.1 - Y p.2)) :=
    ENNReal.measurable_ofReal.comp (hc.measurable.comp (measurable_fst.sub (hYm.comp measurable_snd)))
  have hunit : ∀ y : Space, ∫⁻ x, ENNReal.ofReal (mollScale φ a (x - y)) = 1 := by
    intro y
    rw [lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (mollScale φ a x)) y,
      ← ofReal_integral_eq_lintegral_ofReal (hφ.integrable_mollScale ha)
        (Eventually.of_forall h0), hφ.integral_mollScale ha, ENNReal.ofReal_one]
  calc ∫⁻ x, ENNReal.ofReal (rieszWeight P Bm ν E φ a s t z x)
      = ∫⁻ x, ∫⁻ ω, ENNReal.ofReal (mollScale φ a (x - Y ω)) ∂P := by
        refine lintegral_congr fun x => ?_
        rw [hcongr, ofReal_integral_eq_lintegral_ofReal (hint x)
          (Eventually.of_forall fun ω => h0 _)]
    _ = ∫⁻ ω, (∫⁻ x, ENNReal.ofReal (mollScale φ a (x - Y ω))) ∂P := by
        rw [lintegral_lintegral_swap (f := fun x ω => ENNReal.ofReal (mollScale φ a (x - Y ω)))
          hF.aemeasurable]
    _ = 1 := by simp only [hunit, lintegral_const, measure_univ, mul_one]

/-- **Pointwise bound for `Q`** (the corresponding source passage): `|Q(x)| ≤ C_T τ N⁻¹ ∑ᵢ wᵢ(x) |cᵢ|` with
`C_T τ = (t-s) e^{(1+B)(t-s)}` from `pres_first_variation`. -/
theorem norm_rieszQ_le (hE : IsC1SpaceField E DE) {B : ℝ} (hB : 0 ≤ B)
    (hDE : ∀ r x, ‖DE r x‖ ≤ B) (hBm : ∀ r, Measurable (Bm r))
    (hBc : ∀ᵐ ω ∂P, Continuous fun r => Bm r ω) (hφ : IsRadialMollifier φ) {a : ℝ}
    (ha : 0 < a) {s t : ℝ} (hst : s ≤ t) (N : ℕ) (Z : Fin N → Phase) (c : Fin N → Space)
    (x : Space) :
    ‖rieszQ P Bm ν E φ a s t N Z c x‖ ≤
      ((t - s) * Real.exp ((1 + B) * (t - s))) *
        ((N : ℝ)⁻¹ * ∑ i, rieszWeight P Bm ν E φ a s t (Z i) x * ‖c i‖) := by
  set K := (t - s) * Real.exp ((1 + B) * (t - s)) with hK
  have hK0 : 0 ≤ K := mul_nonneg (by linarith) (Real.exp_pos _).le
  obtain ⟨M, hM⟩ := hφ.exists_bound_mollScale ha
  have hc := hφ.continuous_mollScale a
  have h0 := hφ.mollScale_nonneg ha
  have hi : ∀ i, ‖∫ ω, mollScale φ a (x - (presFlow E (noisePath Bm ν ω) s (Z i) t).pos) •
      posL (fderiv ℝ (fun z => presFlow E (noisePath Bm ν ω) s z t) (Z i) (velIn (c i))) ∂P‖ ≤
      K * ‖c i‖ * rieszWeight P Bm ν E φ a s t (Z i) x := by
    intro i
    set g : Ω → ℝ := fun ω => K * ‖c i‖ *
      mollScale φ a (x - (presFlow E (noisePath Bm ν ω) s (Z i) t).pos) with hg
    have hgm : AEStronglyMeasurable g P :=
      (aestronglyMeasurable_presFlow hE.toIsLipSpaceField hBm hBc
        (hc.comp (continuous_const.sub posL.continuous)) s t (Z i)).const_mul _
    have hgi : Integrable g P :=
      Integrable.mono' (integrable_const (K * ‖c i‖ * M)) hgm (Eventually.of_forall fun ω => by
        rw [hg, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by simpa using hM _))
          (by positivity))
    refine (norm_integral_le_integral_norm _).trans ?_
    have : ∫ ω, g ω ∂P = K * ‖c i‖ * rieszWeight P Bm ν E φ a s t (Z i) x := by
      rw [hg, integral_const_mul]; rfl
    rw [← this]
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => norm_nonneg _) hgi ?_
    filter_upwards [hBc] with ω hω
    have hw : Continuous (noisePath Bm ν ω) :=
      (hω.comp continuous_real_toNNReal).const_smul (Real.sqrt (2 * ν))
    obtain ⟨J, hJ, -, hJpos⟩ := pres_first_variation hE hw hB hDE hst (Z i)
    rw [hJ.fderiv, norm_smul, Real.norm_of_nonneg (h0 _), hg]
    have : ‖posL (J (velIn (c i)))‖ ≤ K * ‖c i‖ :=
      ((posL.comp (J.comp velIn)).le_opNorm (c i)).trans
        (mul_le_mul_of_nonneg_right hJpos (norm_nonneg _))
    calc mollScale φ a (x - (presFlow E (noisePath Bm ν ω) s (Z i) t).pos) *
          ‖posL (J (velIn (c i)))‖
        ≤ mollScale φ a (x - (presFlow E (noisePath Bm ν ω) s (Z i) t).pos) * (K * ‖c i‖) :=
          mul_le_mul_of_nonneg_left this (h0 _)
      _ = _ := by ring
  unfold rieszQ
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (N : ℝ)⁻¹ * ‖∑ i, _‖ ≤ (N : ℝ)⁻¹ * ∑ i, K * ‖c i‖ * rieszWeight P Bm ν E φ a s t (Z i) x :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hi i))
          (by positivity)
    _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring

end TerminalFieldCoulomb.Cube
