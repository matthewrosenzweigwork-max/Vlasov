module
public import KineticRiesz.Pro.GradPairEnergy

/-! # Uniform coefficients for both displacement errors
The energies may be infinite. Only deterministic coefficients need be
finite to choose the common real constant. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.GradPair
open scoped ENNReal NNReal

theorem pair_majorants {P Q : ℝ≥0∞} (hP : P ≠ ⊤) (hQ : Q ≠ ⊤)
    {b : ℝ} (hb : 0 ≤ b) : ∃ D : ℝ, 0 ≤ D ∧ b ≤ D ∧
    P ≤ ENNReal.ofReal (D^2) ∧ Q ≤ ENNReal.ofReal (D^2) ∧ (2 : ℝ≥0∞) ≤ ENNReal.ofReal (D^2) := by
  let D := b + P.toReal + Q.toReal + 2
  have hp : 0 ≤ P.toReal := ENNReal.toReal_nonneg
  have hq : 0 ≤ Q.toReal := ENNReal.toReal_nonneg
  have hd : D ≤ D^2 := by
    have h : 1 ≤ D := by unfold D; linarith
    nlinarith
  refine ⟨D,by unfold D; positivity,by unfold D; linarith,?_,?_,?_⟩
  · calc
      P = ENNReal.ofReal P.toReal := (ENNReal.ofReal_toReal hP).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal ((show P.toReal ≤ D by unfold D; linarith).trans hd)
  · calc
      Q = ENNReal.ofReal Q.toReal := (ENNReal.ofReal_toReal hQ).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal ((show Q.toReal ≤ D by unfold D; linarith).trans hd)
  · have h : (2:ℝ) ≤ D^2 := (show 2 ≤ D by unfold D; linarith).trans hd
    simpa using ENNReal.ofReal_le_ofReal h

theorem pair_arith_aux {A I J K L B D : ℝ≥0∞}
    (hP : 4 * A * (I * (J ^ 2 * (I * K ^ 2) * B)) ≤ D)
    (hQ : 4 * A * L ^ 2 ≤ D) (hD : 2 ≤ D)
    (r a a₀ b u v z m : ℝ≥0∞) (ha : a₀ ≤ A*a) (hb : b ≤ B * (v+z)) :
    4 * a₀ * (I * (J^2 * (I * (K*r)^2) * b) + (L*r)^2 * u) + 2*m ≤
      D * r^2 * a * (u + (v+z)) + D*m := by
  refine add_le_add ?_ (mul_le_mul' hD le_rfl)
  refine (mul_le_mul' (mul_le_mul' le_rfl ha)
    (add_le_add (mul_le_mul' le_rfl (mul_le_mul' le_rfl hb)) le_rfl)).trans ?_
  calc
    _ = (4 * A * (I * (J ^ 2 * (I * K ^ 2) * B))) * r^2 * a * (v+z) +
        (4 * A * L ^ 2) * r^2 * a * u := by ring
    _ ≤ D * r^2 * a * (v+z) + D * r^2 * a * u :=
      add_le_add (mul_le_mul' (mul_le_mul' (mul_le_mul' hP le_rfl) le_rfl) le_rfl)
        (mul_le_mul' (mul_le_mul' (mul_le_mul' hQ le_rfl) le_rfl) le_rfl)
    _ = _ := by ring

theorem pair_arith (d : ℕ) {Cim : ℝ≥0∞} (hfin : Cim ≠ ⊤)
    {Ca Cp Cw Cx Ck C D₀ : ℝ} (ha : 0 ≤ Ca) (hp : 0 ≤ Cp) (hw : 0 ≤ Cw)
    (hx : 0 ≤ Cx) (hk : 0 ≤ Ck) (hc : 0 ≤ C) (hd : 0 ≤ D₀) :
    ∃ D : ℝ, 0 ≤ D ∧ C * Ca ≤ D ∧
    ∀ r : ℝ, 0 < r → ∀ a a₀ b u v z : ℝ≥0∞,
    a₀ ≤ ENNReal.ofReal (Ca^2) * a →
    b ≤ ENNReal.ofReal (errorConst d Cp Cw) * (v + z) →
    ∀ m : ℝ≥0∞,
      4 * a₀ * (Cim * (ENNReal.ofReal D₀ ^ 2 * (Cim * ENNReal.ofReal (Ck * r) ^ 2) * b) +
        ENNReal.ofReal (C * r * Cx)^2 * u) + 2 * m ≤
      ENNReal.ofReal ((D * r)^2) * a * (u + (v + z)) + ENNReal.ofReal (D^2) * m := by
  let A := ENNReal.ofReal (Ca^2)
  let K := ENNReal.ofReal Ck
  let J := ENNReal.ofReal D₀
  let L := ENNReal.ofReal (C*Cx)
  let B := ENNReal.ofReal (errorConst d Cp Cw)
  have hP : 4 * A * (Cim * (J^2 * (Cim * K^2) * B)) ≠ ⊤ := by
    unfold A J K B
    finiteness
  have hQ : 4 * A * L^2 ≠ ⊤ := by
    unfold A L
    finiteness
  obtain ⟨D,hD,hDC,hP',hQ',hD'⟩ := pair_majorants hP hQ (mul_nonneg hc ha)
  refine ⟨D,hD,hDC,?_⟩
  intro r hr a a₀ b u v z h₁ h₂ m
  rw [ENNReal.ofReal_mul hk,show C*r*Cx = C*Cx*r by ring, ENNReal.ofReal_mul (mul_nonneg hc hx),
    mul_pow D r, ENNReal.ofReal_mul (sq_nonneg D), ENNReal.ofReal_pow hr.le]
  exact pair_arith_aux hP' hQ' hD' _ _ _ _ _ _ _ _ h₁ h₂
#print axioms pair_arith
end KineticRiesz.Pro.GradPair
