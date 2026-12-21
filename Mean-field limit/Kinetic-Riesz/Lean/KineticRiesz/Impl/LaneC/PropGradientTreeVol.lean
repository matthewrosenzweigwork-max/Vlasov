module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import KineticRiesz.Frozen.Shared.Phase

/-!
# S6 (sec:geometry#forest), generic volume facts

- `vol_preimage_antilip`: on a finite-dimensional space with an additive Haar measure, preimages under
  a `K`-antilipschitz self-map have measure at most `(A K)^n` times the measure of the set.
- `vol_preimage_unscale`: the map `(x, v) ↦ (x / H, v)` (coordinatewise on `ι → Phase d`) multiplies
  volumes of preimages by `H^{d·|ι|}`. This restores the Jacobian of the rescaled position variables.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric Module KineticRiesz
open scoped ENNReal NNReal

theorem vol_preimage_antilip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] : ∃ A : ℝ≥0, ∀ {K : ℝ≥0} {Ψ : E → E}, AntilipschitzWith K Ψ →
      ∀ S : Set E, μ (Ψ ⁻¹' S) ≤ ((A * K : ℝ≥0) : ℝ≥0∞) ^ finrank ℝ E * μ S := by
  set n := finrank ℝ E with hn
  let eL : E ≃L[ℝ] (Fin n → ℝ) :=
    (LinearEquiv.ofFinrankEq E (Fin n → ℝ) (by simp [hn])).toContinuousLinearEquiv
  let eM : E ≃ᵐ (Fin n → ℝ) := eL.toHomeomorph.toMeasurableEquiv
  have heMs : ∀ y, eM.symm y = eL.symm y := fun _ => rfl
  have : (μ.map eL).IsAddHaarMeasure := eL.isAddHaarMeasure_map μ
  set c := Measure.addHaarScalarFactor (μ.map eL) volume with hc
  have hν : μ.map eL = c • (volume : Measure (Fin n → ℝ)) := Measure.isAddLeftInvariant_eq_smul _ _
  have hμ : ∀ X : Set E, μ X = c * volume (eM.symm ⁻¹' X) := by
    intro X
    have h1 : μ.map eM (eM.symm ⁻¹' X) = μ X := by
      rw [eM.map_apply]; congr 1; ext x; simp
    have h2 : μ.map eM = μ.map eL := rfl
    rw [← h1, h2, hν, Measure.smul_apply]; rfl
  refine ⟨‖(eL : E →L[ℝ] (Fin n → ℝ))‖₊ * ‖(eL.symm : (Fin n → ℝ) →L[ℝ] E)‖₊, ?_⟩
  intro K Ψ hΨ S
  have hL : AntilipschitzWith ‖(eL.symm : (Fin n → ℝ) →L[ℝ] E)‖₊ eL :=
    (eL.symm : (Fin n → ℝ) →L[ℝ] E).lipschitzWith.to_rightInverse (fun z => eL.symm_apply_apply z)
  have hLs : AntilipschitzWith ‖(eL : E →L[ℝ] (Fin n → ℝ))‖₊ eL.symm :=
    (eL : E →L[ℝ] (Fin n → ℝ)).lipschitzWith.to_rightInverse (fun z => eL.apply_symm_apply z)
  set Ψ' : (Fin n → ℝ) → (Fin n → ℝ) := eL ∘ Ψ ∘ eL.symm with hΨ'def
  have hΨ' : AntilipschitzWith (‖(eL : E →L[ℝ] (Fin n → ℝ))‖₊ * K *
      ‖(eL.symm : (Fin n → ℝ) →L[ℝ] E)‖₊) Ψ' := hL.comp (hΨ.comp hLs)
  have key := hΨ'.hausdorffMeasure_preimage_le (Nat.cast_nonneg (Fintype.card (Fin n)))
    (eM.symm ⁻¹' S)
  have hH : (μH[(Fintype.card (Fin n) : ℝ)] : Measure (Fin n → ℝ)) = volume :=
    hausdorffMeasure_pi_real
  rw [hH, ENNReal.rpow_natCast, Fintype.card_fin] at key
  have hpre : eM.symm ⁻¹' (Ψ ⁻¹' S) = Ψ' ⁻¹' (eM.symm ⁻¹' S) := by
    ext y; simp [hΨ'def, heMs]
  rw [hμ, hμ S, hpre]
  calc c * volume (Ψ' ⁻¹' (eM.symm ⁻¹' S))
      ≤ c * (((‖(eL : E →L[ℝ] (Fin n → ℝ))‖₊ * K * ‖(eL.symm : (Fin n → ℝ) →L[ℝ] E)‖₊ : ℝ≥0) :
          ℝ≥0∞) ^ n * volume (eM.symm ⁻¹' S)) := by gcongr
    _ = _ := by
      rw [show (‖(eL : E →L[ℝ] (Fin n → ℝ))‖₊ * K * ‖(eL.symm : (Fin n → ℝ) →L[ℝ] E)‖₊ : ℝ≥0) =
        ‖(eL : E →L[ℝ] (Fin n → ℝ))‖₊ * ‖(eL.symm : (Fin n → ℝ) →L[ℝ] E)‖₊ * K by ring]
      ring

variable {d : ℕ}

/-- Rescaling the positions: `vol {z | (x_i / H, v_i)_i ∈ X} = H^{d |ι|} vol X`. -/
theorem vol_preimage_unscale {ι : Type*} [Fintype ι] {H : ℝ} (hH : 0 < H)
    (X : Set (ι → Phase d)) :
    volume ((fun z : ι → Phase d => fun i => (H⁻¹ • (z i).1, (z i).2)) ⁻¹' X) =
      ENNReal.ofReal (H ^ d) ^ Fintype.card ι * volume X := by
  let σ : (ι → Phase d) ≃L[ℝ] (ι → Phase d) :=
    (LinearEquiv.piCongrRight fun _ : ι =>
      (LinearEquiv.smulOfNeZero ℝ (Pos d) H⁻¹ (inv_ne_zero hH.ne')).prodCongr
        (LinearEquiv.refl ℝ (Pos d))).toContinuousLinearEquiv
  have hσ : ((σ : (ι → Phase d) → (ι → Phase d))) =
      fun z : ι → Phase d => fun i => (H⁻¹ • (z i).1, (z i).2) := rfl
  set c := ENNReal.ofReal |LinearMap.det (σ.symm : (ι → Phase d) →ₗ[ℝ] (ι → Phase d))| with hc
  have hHaar1 : (volume : Measure (Phase d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hHaar : (volume : Measure (ι → Phase d)).IsAddHaarMeasure := by
    rw [volume_pi]; exact Measure.pi.isAddHaarMeasure _
  have hgen : ∀ Y : Set (ι → Phase d), volume (σ ⁻¹' Y) = c * volume Y := fun Y =>
    Measure.addHaar_preimage_continuousLinearEquiv volume σ Y
  -- boxes
  set Bx : ℝ → Set (ι → Phase d) := fun r => univ.pi fun _ => ball (0 : Pos d) r ×ˢ ball (0 : Pos d) 1
    with hBx
  have hvol : ∀ r : ℝ, 0 < r → volume (Bx r) =
      ENNReal.ofReal (r ^ d) ^ Fintype.card ι *
        (volume (ball (0 : Pos d) 1) * volume (ball (0 : Pos d) 1)) ^ Fintype.card ι := by
    intro r hr
    rw [hBx, volume_pi, Measure.pi_pi]
    simp only [Measure.volume_eq_prod, Measure.prod_prod]
    have hb : volume (ball (0 : Pos d) r) = ENNReal.ofReal (r ^ d) * volume (ball (0 : Pos d) 1) := by
      have := Measure.addHaar_ball_mul_of_pos (volume : Measure (Pos d)) (0 : Pos d) hr 1
      rw [mul_one, finrank_euclideanSpace_fin] at this
      exact this
    rw [hb, Finset.prod_const, Finset.card_univ, ← mul_pow, mul_assoc]
  have hpre : σ ⁻¹' Bx 1 = Bx H := by
    ext z
    simp only [hσ, hBx, mem_preimage, mem_pi, mem_univ, true_implies, mem_prod, mem_ball_zero_iff]
    refine forall_congr' fun i => and_congr_left' ?_
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hH, inv_mul_lt_iff₀ hH, mul_one]
  have hB1 : volume (ball (0 : Pos d) 1) ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  have hB1' : volume (ball (0 : Pos d) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hP0 : (volume (ball (0 : Pos d) 1) * volume (ball (0 : Pos d) 1)) ^ Fintype.card ι ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero hB1 hB1)
  have hPt : (volume (ball (0 : Pos d) 1) * volume (ball (0 : Pos d) 1)) ^ Fintype.card ι ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.mul_ne_top hB1' hB1')
  have hceq : c = ENNReal.ofReal (H ^ d) ^ Fintype.card ι := by
    have e := hgen (Bx 1)
    rw [hpre, hvol H hH, hvol 1 one_pos, one_pow, ENNReal.ofReal_one, one_pow, one_mul] at e
    exact ((ENNReal.mul_left_inj hP0 hPt).1 e).symm
  rw [← hσ, hgen X, hceq]

end KineticRiesz.Impl.LaneC.PropGradientAux
