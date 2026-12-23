module

public import KineticRiesz.Impl.LaneH.GibbsUltra.FillAxial
public import KineticRiesz.LaneG.Sec5Symmetry
public import KineticRiesz.LaneG.FailureDataAdm

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.GibbsUltra

open MeasureTheory Set Filter Metric KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneG.Failure
open scoped ContDiff

variable {d : ℕ}

abbrev lastIndex (hd : 0 < d) : Fin d := ⟨d-1,by omega⟩

/-- The cap used in the original paired law has a uniform strictly
positive last direction. This is the direction retained by roundX. -/
theorem last_cap_lower (hd : 2 ≤ d) {x : Pos d} {ε : ℝ}
    (hε : 2 * ε < 1)
    (hx : x ∈ Metric.ball (EuclideanSpace.single (lastIndex (by omega : 0 < d)) 1) ε) :
    1/2 ≤ x (lastIndex (by omega : 0 < d)) := by
  let i := lastIndex (by omega : 0 < d)
  let e := EuclideanSpace.single i (1 : ℝ)
  have h1 : |x i-1| ≤ ‖x-e‖ := by simpa [e,PiLp.sub_apply,Real.norm_eq_abs] using
    (PiLp.norm_apply_le (x-e) i)
  have h2 : ‖x-e‖ < ε := by simpa [Metric.mem_ball,dist_eq_norm,e] using hx
  have h3 := (abs_le.mp (h1.trans h2.le)).1
  linarith

/-- The original cap and speed laws supply these bounds for the actual
nonzero support, without narrowing the parameter law. -/
theorem failData_axial_carrier (hd : 2 ≤ d) {s : ℝ} {δ : FailData d}
    (hδ : IsFailData d s δ) :
    ∃ pmin : ℝ, 0 < pmin ∧
      (∀ p, δ.π p ≠ 0 → pmin ≤ p) ∧
      (∀ x : Pos d, δ.g x ≠ 0 → 1/2 ≤ x (lastIndex (by omega : 0 < d))) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hpair,-⟩ := hδ
  obtain ⟨_,_,hpint,hpK,hpKpos,_,_,_,_,ε,hε⟩ := hpair hd
  obtain ⟨_,_,hεsmall,_,_,hgSupp,_,_,_⟩ := hε
  have hpne : (tsupport δ.π).Nonempty := by
    by_contra h
    have hz : ∀ x, δ.π x = 0 := fun x => image_eq_zero_of_notMem_tsupport (fun hx => h ⟨x,hx⟩)
    simp only [hz,integral_zero] at hpint
    norm_num at hpint
  obtain ⟨p₀,hp₀,hmin⟩ := hpK.exists_isMinOn hpne continuous_id.continuousOn
  refine ⟨p₀,hpKpos hp₀,fun p hp => hmin (subset_tsupport _ hp),?_⟩
  exact fun x hx => last_cap_lower hd hεsmall (hgSupp x hx)

/-- The two retained axial positions stay separated after an O(B) error
in each physical position. The estimate is for the last coordinate,
not for the full norm, so it survives the conditional filling. -/
theorem retained_axial_separation (hd : 0 < d) {h τ p pmin B : ℝ}
    (_hh : 0 < h) (hpmin : 0 < pmin) (hp : pmin ≤ p)
    (hτ : 3*h/4 ≤ |τ|) (hB : B ≤ 3*pmin*h/16) {C P w X₀ X₁ : Pos d}
    (hw : 1/2 ≤ w (lastIndex hd))
    (h0 : ‖X₀ - (C + τ • (P + p • w))‖ ≤ B)
    (h1 : ‖X₁ - (C + τ • (P - p • w))‖ ≤ B) :
    3*pmin*h/8 ≤ |X₀ (lastIndex hd) - X₁ (lastIndex hd)| := by
  let i := lastIndex hd
  let Y₀ := C + τ • (P + p • w)
  let Y₁ := C + τ • (P - p • w)
  have e0 : |X₀ i-Y₀ i| ≤ B := by
    refine (show |X₀ i-Y₀ i| ≤ ‖X₀-Y₀‖ from ?_).trans h0
    simpa only [PiLp.sub_apply,Real.norm_eq_abs] using (PiLp.norm_apply_le (X₀-Y₀) i)
  have e1 : |X₁ i-Y₁ i| ≤ B := by
    refine (show |X₁ i-Y₁ i| ≤ ‖X₁-Y₁‖ from ?_).trans h1
    simpa only [PiLp.sub_apply,Real.norm_eq_abs] using (PiLp.norm_apply_le (X₁-Y₁) i)
  have he : Y₀ i - Y₁ i = 2 * τ * p * w i := by
    simp only [Y₀,Y₁,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  have hdev : |Y₀ i-Y₁ i| ≤ |X₀ i-X₁ i| + (B+B) := by
    have heq : Y₀ i-Y₁ i = (X₀ i-X₁ i) + ((Y₀ i-X₀ i) + (X₁ i-Y₁ i)) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans
      (add_le_add (show |Y₀ i-X₀ i| ≤ B by rwa [abs_sub_comm (Y₀ i) (X₀ i)]) e1)))
  have hr : 3*pmin*h/4 ≤ |Y₀ i-Y₁ i| := by
    rw [he,abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_pos (hpmin.trans_le hp),abs_of_pos (by linarith : 0 < w i)]
    calc 3 * pmin * h / 4 = 2 * (3*h/4) * pmin * (1/2) := by ring
      _ ≤ 2 * |τ| * pmin * (1/2) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ (by norm_num)) hpmin.le) (by norm_num)
      _ ≤ 2 * |τ| * p * (1/2) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp (by positivity)) (by norm_num)
      _ ≤ 2 * |τ| * p * w i := mul_le_mul_of_nonneg_left hw
        (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (hpmin.le.trans hp))
  linarith

end KineticRiesz.Impl.LaneH.GibbsUltra
