module

public import KineticRiesz.Impl.LaneA.LemEstPicPhase
public import KineticRiesz.Impl.LaneA.LemEstPicOrder2
public import KineticRiesz.Impl.LaneA.LemEstPicClose
public import KineticRiesz.Impl.LaneAH.LemEstOrder2T

/-!
# lem:est LE-8h-2g (author A): the Picard map preserves the invariant class

`pic_inv`: if `F` is in the class `InPicClass T E σ a₂ a₃ b`, then so is `picT s f₀ ω ζ S T F`, under explicit numeric
conditions on the constants (Workers/A/notes/LE8H_PLAN.txt, UPDATE R17, 2g). The assembly 2i discharges these conditions in
the choice order C-2.
- (a) clamped: by construction (`clampT` is idempotent);
- (b) `C²` and (e) joint continuity: AH's 8e-t core `le8e_t_core` (j = 0), with the Holtsmark data of 2e (`class_phase`)
  and the flows of 8c (`picY_spec`, `isFlowOf_congr`), support radius `Rf + 1` (`pic_supp`);
- (c) U1: 8f `pic_close` with input gap `a = σS + σ` (the cut-off self-force is `≤ σS` with derivative `≤ σS`);
- (d) U2, U3: 2f `pic_order2` with the phase-field envelopes `(σ₂ + a₂) e^{bu}` and `(σ₃ + a₃) e^{2bu}` (8d premises).
Data: `PicRef` bundles the reference hypotheses of `pic_close` (provided by `LemEstPicRef.pic_ref_pack`); `PicSelf` bundles
the bounds of the cut-off self-forces `ζ S_i` (`σS` small, `σ₂`, `σ₃` uniform; from LE-6 / `cutoffSelf_iter_bound`).
Constants (C-2): `C` depends only on `AE1` and `T` (through `L = max 1 (1 + AE1 + 1)`), never on `b, σ, a₂, a₃, N`.
The derivative bound of the self-force used in the flow hypotheses is `Cs = 1` (from `σS ≤ 1`), fixed before `b`.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace KineticRiesz.Impl.LaneA.LemEstPicInv

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.Holtsmark
  KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneA.LemEstPicMap KineticRiesz.Impl.LaneA.LemEstPicHyp

variable {d n : ℕ}

/-- Reference data in the hypothesis form of `pic_close` (with `DE t = fderiv (E t)`, `Df t = fderiv (ft t)`). -/
structure PicRef (s : ℝ) (f₀ : Phase d → ℝ) (T : ℝ) (Φ : ℝ → Phase d → Phase d) (E : ℝ → Pos d → Pos d)
    (ft : ℝ → Phase d → ℝ) (AE1 AE2 Af1 Af2 Bf Rf ℓ c : ℝ) : Prop where
  hAE2 : 0 ≤ AE2
  hAf2 : 0 ≤ Af2
  hℓ0 : 0 ≤ ℓ
  hc0 : 0 ≤ c
  hΦ0 : ∀ z, Φ 0 z = z
  hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
    HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, E t (Φ t z).1) (Icc 0 T) t
  hEd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, HasFDerivAt (E t) (fderiv ℝ (E t) x) x
  hE1 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖fderiv ℝ (E t) x‖ ≤ AE1
  hE2 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x x', ‖fderiv ℝ (E t) x - fderiv ℝ (E t) x'‖ ≤ AE2 * ‖x - x'‖
  hftm : ∀ t ∈ Icc (0 : ℝ) T, Measurable (ft t)
  hft0 : ∀ t ∈ Icc (0 : ℝ) T, ∀ y, 0 ≤ ft t y
  hftd : ∀ t ∈ Icc (0 : ℝ) T, ∀ y, HasFDerivAt (ft t) (fderiv ℝ (ft t) y) y
  hf1 : ∀ t ∈ Icc (0 : ℝ) T, ∀ y, ‖fderiv ℝ (ft t) y‖ ≤ Af1
  hf2 : ∀ t ∈ Icc (0 : ℝ) T, ∀ y y', ‖fderiv ℝ (ft t) y - fderiv ℝ (ft t) y'‖ ≤ Af2 * ‖y - y'‖
  hftB : ∀ t ∈ Icc (0 : ℝ) T, ∀ y, ft t y ≤ Bf
  hftR : ∀ t ∈ Icc (0 : ℝ) T, ∀ y, ft t y ≠ 0 → ‖y‖ ≤ Rf
  hY : ∀ t ∈ Icc (0 : ℝ) T, ∀ w, ft t (Φ t w) = f₀ w
  hE : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, E t x = ∫ y, rieszForce s (x - y.1) ∂(densMeas (ft t))
  hℓ : ∀ t ∈ Icc (0 : ℝ) T, ∀ w w', ‖Φ t w - Φ t w'‖ ≤ ℓ * ‖w - w'‖
  hco : ∀ t ∈ Icc (0 : ℝ) T, ∀ w w', ‖w - w'‖ ≤ c * ‖Φ t w - Φ t w'‖

/-- Bounds of the cut-off self-forces `ζ S_i`: values and first derivatives `≤ σS`, `‖D²‖ ≤ σ₂`, `Lip D² ≤ σ₃`. -/
structure PicSelf (ζ : Pos d → ℝ) (S : Fin n → Pos d → Pos d) (σS σ₂ σ₃ : ℝ) : Prop where
  c2 : ∀ i, ContDiff ℝ 2 (fun x => ζ x • S i x)
  hσS : 0 ≤ σS
  hσ₂ : 0 ≤ σ₂
  hσ₃ : 0 ≤ σ₃
  b0 : ∀ i x, ‖ζ x • S i x‖ ≤ σS
  b1 : ∀ i x, ‖fderiv ℝ (fun x => ζ x • S i x) x‖ ≤ σS
  b2 : ∀ i x, ‖fderiv ℝ (fderiv ℝ (fun x => ζ x • S i x)) x‖ ≤ σ₂
  b3 : ∀ i x x', ‖fderiv ℝ (fderiv ℝ (fun x => ζ x • S i x)) x - fderiv ℝ (fderiv ℝ (fun x => ζ x • S i x)) x'‖ ≤
    σ₃ * ‖x - x'‖

section Kin

theorem norm_lift2_le (X : Pos d →L[ℝ] Pos d →L[ℝ] Pos d) :
    ‖liftedLinL.comp (X.comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)))‖ ≤ ‖X‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) fun p => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst']
  refine (norm_liftedLinL_le _).trans ((X.le_opNorm _).trans ?_)
  exact mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg X)

theorem kinD2_zero_eq {D2E : ℝ → Pos d → Pos d →L[ℝ] (Pos d →L[ℝ] Pos d)} {T u : ℝ} (hu : u ∈ Icc (0 : ℝ) T)
    (y : Pos d × Pos d) :
    kinD2 D2E (fun _ => 0) T 0 u y =
      liftedLinL.comp ((D2E u y.1).comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))) := by
  simp [kinD2, noiseInc, min_eq_left hu.2, max_eq_right hu.1]

end Kin

/-- `D²(ζ S_i + F_r) = D²(ζ S_i) + D²F_r`. -/
theorem picG_d2 {ζ : Pos d → ℝ} {S : Fin n → Pos d → Pos d} {F : ℝ → Pos d → Pos d} (i : Fin n) (r : ℝ)
    (hS : ContDiff ℝ 2 (fun x => ζ x • S i x)) (hF : ContDiff ℝ 2 (F r)) (x : Pos d) :
    fderiv ℝ (fderiv ℝ (picG ζ S F i r)) x =
      fderiv ℝ (fderiv ℝ (fun x => ζ x • S i x)) x + fderiv ℝ (fderiv ℝ (F r)) x := by
  have hfd : fderiv ℝ (picG ζ S F i r) = fun x => fderiv ℝ (fun x => ζ x • S i x) x + fderiv ℝ (F r) x :=
    funext fun x => ((hS.differentiable (by norm_num) x).hasFDerivAt.add
      ((hF.differentiable (by norm_num)) x).hasFDerivAt).fderiv
  rw [hfd]
  exact (((hS.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt.add
    (((hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x).hasFDerivAt).fderiv

theorem env1 {p q X : ℝ} (hp : 0 ≤ p) (hX : 1 ≤ X) : p + q * X ≤ (p + q) * X := by nlinarith

/-- The order-2 envelope arithmetic. -/
theorem arith2 {W H₁ H₂ ℓ C A2 b X f0 a₂ : ℝ} (hW : 0 ≤ W) (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂) (hC : 0 ≤ C)
    (hA2 : 0 ≤ A2) (hb : 0 < b) (hf0 : 0 ≤ f0) (hX : 1 ≤ X)
    (h : W * ((H₂ * ℓ * ℓ + H₁ * (C * A2 / b)) * f0) ≤ a₂) :
    W * ((H₂ * ℓ * ℓ + H₁ * (C * A2 * X / b)) * f0) ≤ a₂ * X := by
  have hq : 0 ≤ H₁ * (C * A2 / b) := by positivity
  have hp : 0 ≤ H₂ * ℓ * ℓ := by have := mul_self_nonneg ℓ; nlinarith
  have e : H₁ * (C * A2 * X / b) = H₁ * (C * A2 / b) * X := by ring
  rw [e]
  have h1 := env1 (q := H₁ * (C * A2 / b)) hp hX
  calc W * ((H₂ * ℓ * ℓ + H₁ * (C * A2 / b) * X) * f0)
      ≤ W * (((H₂ * ℓ * ℓ + H₁ * (C * A2 / b)) * X) * f0) := by gcongr
    _ = (W * ((H₂ * ℓ * ℓ + H₁ * (C * A2 / b)) * f0)) * X := by ring
    _ ≤ a₂ * X := mul_le_mul_of_nonneg_right h (by linarith)

/-- The order-(2,1) envelope arithmetic. -/
theorem arith3 {W H₁ H₂ H₃ ℓ C A2 A3 b X X2 f1 f0 a₃ : ℝ} (hW : 0 ≤ W) (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂)
    (hH₃ : 0 ≤ H₃) (hℓ : 0 ≤ ℓ) (hC : 0 ≤ C) (hA2 : 0 ≤ A2) (hb : 0 < b) (hf1 : 0 ≤ f1)
    (hf0 : 0 ≤ f0) (hX : 1 ≤ X) (hXX : X ≤ X2)
    (h : W * ((H₃ * ℓ ^ 3 + 3 * H₂ * ℓ * (C * A2 / b) + H₁ * (C * (A3 + A2 ^ 2) / b)) * f1 +
      2 * (H₂ * ℓ * ℓ + H₁ * (C * A2 / b)) * f0) ≤ a₃) :
    W * ((H₃ * ℓ ^ 3 + 3 * H₂ * ℓ * (C * A2 * X / b) + H₁ * (C * (A3 + A2 ^ 2) * X2 / b)) * f1 +
      2 * (H₂ * ℓ * ℓ + H₁ * (C * A2 * X / b)) * f0) ≤ a₃ * X2 := by
  set p1 := H₃ * ℓ ^ 3 with hp1
  set q1 := 3 * H₂ * ℓ * (C * A2 / b) with hq1
  set r1 := H₁ * (C * (A3 + A2 ^ 2) / b) with hr1
  set p0 := H₂ * ℓ * ℓ with hp0
  set q0 := H₁ * (C * A2 / b) with hq0
  have hp1' : 0 ≤ p1 := by positivity
  have hq1' : 0 ≤ q1 := by positivity
  have hp0' : 0 ≤ p0 := by positivity
  have hq0' : 0 ≤ q0 := by positivity
  have hX2 : 1 ≤ X2 := hX.trans hXX
  have e1 : 3 * H₂ * ℓ * (C * A2 * X / b) = q1 * X := by rw [hq1]; ring
  have e2 : H₁ * (C * (A3 + A2 ^ 2) * X2 / b) = r1 * X2 := by rw [hr1]; ring
  have e3 : H₁ * (C * A2 * X / b) = q0 * X := by rw [hq0]; ring
  rw [e1, e2, e3]
  have i1 : p1 + q1 * X + r1 * X2 ≤ (p1 + q1 + r1) * X2 := by nlinarith
  have i0 : p0 + q0 * X ≤ (p0 + q0) * X2 := by nlinarith
  calc W * ((p1 + q1 * X + r1 * X2) * f1 + 2 * (p0 + q0 * X) * f0)
      ≤ W * (((p1 + q1 + r1) * X2) * f1 + 2 * ((p0 + q0) * X2) * f0) := by gcongr
    _ = (W * ((p1 + q1 + r1) * f1 + 2 * (p0 + q0) * f0)) * X2 := by ring
    _ ≤ a₃ * X2 := mul_le_mul_of_nonneg_right h (by linarith)

section Facts

variable {s : ℝ} {f₀ : Phase d → ℝ} {ζ : Pos d → ℝ} {S : Fin n → Pos d → Pos d} {Φ : ℝ → Phase d → Phase d}
  {E : ℝ → Pos d → Pos d} {ft : ℝ → Phase d → ℝ} {T AE1 AE2 Af1 Af2 Bf Rf ℓ c σ σS σ₂ σ₃ a₂ a₃ b : ℝ}
  {F : ℝ → Pos d → Pos d}

/-- Flow data of a class member: flows (8c), global Lipschitz bound `1 + AE1 + 1`, input gaps, support radius `Rf + 1`. -/
theorem class_facts (hT : 0 ≤ T) (hAE1 : 0 ≤ AE1) (hR : PicRef s f₀ T Φ E ft AE1 AE2 Af1 Af2 Bf Rf ℓ c)
    (hSf : PicSelf ζ S σS σ₂ σ₃) (hσ : 0 ≤ σ) (hσS1 : σS ≤ 1) (hb : 3 + AE1 + AE2 ≤ b)
    (hsmall : (σS + σ) * Real.exp (b * T) ≤ 1) (hF : InPicClass T E σ a₂ a₃ b F) :
    PicFlowSpec T (picG ζ S F) (picY T (picG ζ S F)) ∧
      (∀ i r x x', ‖picG ζ S F i r x - picG ζ S F i r x'‖ ≤ (1 + AE1 + 1) * ‖x - x'‖) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖picG ζ S F i t x - E t x‖ ≤ (σS + σ) * Real.exp (b * t)) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ x x',
        ‖(picG ζ S F i t x - E t x) - (picG ζ S F i t x' - E t x')‖ ≤ (σS + σ) * Real.exp (b * t) * ‖x - x'‖) ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ y, f₀ (picY T (picG ζ S F) i t 0 y) ≠ 0 → ‖y‖ ≤ Rf + 1 := by
  have hb0 : 0 < b := by linarith [hR.hAE2]
  have hσS := hSf.hσS
  have hX1 : ∀ t ∈ Icc (0 : ℝ) T, 1 ≤ Real.exp (b * t) := fun t ht =>
    Real.one_le_exp (mul_nonneg hb0.le ht.1)
  have hσe : σ * Real.exp (b * T) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) hsmall
  have hS1 : ∀ i, ContDiff ℝ 1 (fun x => ζ x • S i x) := fun i => (hSf.c2 i).of_le (by norm_num)
  have hSd1 : ∀ i x, ‖fderiv ℝ (fun x => ζ x • S i x) x‖ ≤ 1 := fun i x => (hSf.b1 i x).trans hσS1
  obtain ⟨hhyp, hlip⟩ := class_flowHyp hF hT hb0.le hσe hAE1 zero_le_one hR.hEd hR.hE1 hS1 hSd1
  have hspec := picY_spec hhyp
  have hSlip : ∀ i x x', ‖ζ x • S i x - ζ x' • S i x'‖ ≤ σS * ‖x - x'‖ := fun i x x' =>
    LemEstC1Gap.lip_of_deriv_bound (fun y => ((hS1 i).differentiable (by norm_num) y).hasFDerivAt)
      (hSf.b1 i) x x'
  have hW0 : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖picG ζ S F i t x - E t x‖ ≤ (σS + σ) * Real.exp (b * t) := by
    intro i t ht x
    have e : picG ζ S F i t x - E t x = ζ x • S i x + (F t x - E t x) := by simp only [picG]; abel
    rw [e]
    calc ‖ζ x • S i x + (F t x - E t x)‖ ≤ σS + σ * Real.exp (b * t) :=
          (norm_add_le _ _).trans (add_le_add (hSf.b0 i x) (hF.gap0 t ht x))
      _ ≤ (σS + σ) * Real.exp (b * t) := by nlinarith [hX1 t ht]
  have hW1 : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ x x',
      ‖(picG ζ S F i t x - E t x) - (picG ζ S F i t x' - E t x')‖ ≤
        (σS + σ) * Real.exp (b * t) * ‖x - x'‖ := by
    intro i t ht x x'
    have e : (picG ζ S F i t x - E t x) - (picG ζ S F i t x' - E t x') =
        (ζ x • S i x - ζ x' • S i x') + ((F t x - E t x) - (F t x' - E t x')) := by
      simp only [picG]; abel
    rw [e]
    have hn := norm_nonneg (x - x')
    have h1 : σS * ‖x - x'‖ ≤ σS * ‖x - x'‖ * Real.exp (b * t) :=
      le_mul_of_one_le_right (mul_nonneg hσS hn) (hX1 t ht)
    calc ‖(ζ x • S i x - ζ x' • S i x') + ((F t x - E t x) - (F t x' - E t x'))‖
        ≤ σS * ‖x - x'‖ + σ * Real.exp (b * t) * ‖x - x'‖ :=
          (norm_add_le _ _).trans (add_le_add (hSlip i x x') (hF.gap1 t ht x x'))
      _ ≤ σS * ‖x - x'‖ * Real.exp (b * t) + σ * Real.exp (b * t) * ‖x - x'‖ := by linarith
      _ = (σS + σ) * Real.exp (b * t) * ‖x - x'‖ := by ring
  have hEL : ∀ t ∈ Icc (0 : ℝ) T, ∀ x x', ‖E t x - E t x'‖ ≤ AE1 * ‖x - x'‖ := fun t ht x x' =>
    LemEstC1Gap.lip_of_deriv_bound (hR.hEd t ht) (hR.hE1 t ht) x x'
  refine ⟨hspec, hlip, hW0, hW1, ?_⟩
  exact pic_supp (G := picG ζ S F) hAE1 (by linarith) (by linarith [hR.hAE2]) hsmall hspec.1 hspec.2.1
    hspec.2.2.2.1 hR.hΦ0 hR.hΦ hEL hW0 hR.hftR hR.hY

/-- Holtsmark data of the species flows of a class member, with the 8d envelopes `(σ₂ + a₂) e^{bu}`, `(σ₃ + a₃) e^{2bu}`. -/
theorem class_phase8d (hT : 0 ≤ T) (hAE1 : 0 ≤ AE1) (hR : PicRef s f₀ T Φ E ft AE1 AE2 Af1 Af2 Bf Rf ℓ c)
    (hSf : PicSelf ζ S σS σ₂ σ₃) (hσ : 0 ≤ σ) (hσS1 : σS ≤ 1) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (hb : 3 + AE1 + AE2 ≤ b)
    (hsmall : (σS + σ) * Real.exp (b * T) ≤ 1) (hF : InPicClass T E σ a₂ a₃ b F) (i : Fin n) :
    ∃ (H : ℝ → Phase d → Phase d) (D : ℝ → Phase d → Phase d →L[ℝ] Phase d)
      (D2 : ℝ → Phase d → Phase d →L[ℝ] (Phase d →L[ℝ] Phase d)) (L2 : ℝ),
      IsC1FieldM H D (max 1 (1 + AE1 + 1)) ∧ IsC2DerivM D D2 L2 ∧ IsFlowOf H T (picY T (picG ζ S F) i) ∧
      (∀ u ∈ Icc (0 : ℝ) T, ∀ y, ‖D2 u y‖ ≤ (σ₂ + a₂) * Real.exp (b * u)) ∧
      (∀ u ∈ Icc (0 : ℝ) T, ∀ y y', ‖D2 u y - D2 u y'‖ ≤ (σ₃ + a₃) * Real.exp (2 * b * u) * ‖y - y'‖) := by
  have hb0 : 0 < b := by linarith [hR.hAE2]
  have hX1 : ∀ t ∈ Icc (0 : ℝ) T, 1 ≤ Real.exp (b * t) := fun t ht =>
    Real.one_le_exp (mul_nonneg hb0.le ht.1)
  have hσe : σ * Real.exp (b * T) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith [hSf.hσS]) (Real.exp_pos _).le) hsmall
  have hSd1 : ∀ i x, ‖fderiv ℝ (fun x => ζ x • S i x) x‖ ≤ 1 := fun i x => (hSf.b1 i x).trans hσS1
  obtain ⟨hspec, -⟩ := class_facts hT hAE1 hR hSf hσ hσS1 hb hsmall hF
  have hphase := LemEstPicPhase.class_phase (σ₂ := σ₂) hF hT hb0.le hσe hAE1 zero_le_one ha₂ hR.hEd hR.hE1
    hSf.c2 hSd1 hSf.b2 i
  have hflowK : IsFlowOf (kinH (picG ζ S F i) (fun _ => 0) T 0) T (picY T (picG ζ S F) i) := by
    obtain ⟨H, hH, hHe⟩ := hspec.2.2.2.2 i
    refine isFlowOf_congr hH fun r hr => funext fun p => ?_
    rw [hHe r hr p, hphase.2.2 r hr p]
  refine ⟨_, _, _, _, hphase.1, hphase.2.1, hflowK, fun u hu y => ?_, fun u hu y y' => ?_⟩
  · rw [kinD2_zero_eq hu]
    refine (norm_lift2_le _).trans ?_
    rw [picG_d2 i u (hSf.c2 i) (hF.c2 u)]
    have h1 : σ₂ ≤ σ₂ * Real.exp (b * u) := le_mul_of_one_le_right hSf.hσ₂ (hX1 u hu)
    calc ‖fderiv ℝ (fderiv ℝ (fun x => ζ x • S i x)) y.1 + fderiv ℝ (fderiv ℝ (F u)) y.1‖
        ≤ σ₂ + a₂ * Real.exp (b * u) :=
          LemEstPicPhase.norm_add_le_of_le' (W := Pos d →L[ℝ] Pos d →L[ℝ] Pos d) (hSf.b2 i _) (hF.d2 u hu _)
      _ ≤ σ₂ * Real.exp (b * u) + a₂ * Real.exp (b * u) := by linarith
      _ = (σ₂ + a₂) * Real.exp (b * u) := by ring
  · rw [kinD2_zero_eq hu, kinD2_zero_eq hu, ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
    refine (norm_lift2_le _).trans ?_
    rw [picG_d2 i u (hSf.c2 i) (hF.c2 u), picG_d2 i u (hSf.c2 i) (hF.c2 u)]
    have e : (fderiv ℝ (fderiv ℝ (fun x => ζ x • S i x)) y.1 + fderiv ℝ (fderiv ℝ (F u)) y.1) -
        (fderiv ℝ (fderiv ℝ (fun x => ζ x • S i x)) y'.1 + fderiv ℝ (fderiv ℝ (F u)) y'.1) =
        (fderiv ℝ (fderiv ℝ (fun x => ζ x • S i x)) y.1 - fderiv ℝ (fderiv ℝ (fun x => ζ x • S i x)) y'.1) +
        (fderiv ℝ (fderiv ℝ (F u)) y.1 - fderiv ℝ (fderiv ℝ (F u)) y'.1) := by abel
    rw [e]
    have h1 : ‖y.1 - y'.1‖ ≤ ‖y - y'‖ := by rw [← Prod.fst_sub]; exact norm_fst_le _
    have hX2 : 1 ≤ Real.exp (2 * b * u) := Real.one_le_exp (by nlinarith [hu.1])
    have hn := norm_nonneg (y.1 - y'.1)
    have h2 : σ₃ * ‖y.1 - y'.1‖ ≤ σ₃ * ‖y.1 - y'.1‖ * Real.exp (2 * b * u) :=
      le_mul_of_one_le_right (mul_nonneg hSf.hσ₃ hn) hX2
    calc _ ≤ σ₃ * ‖y.1 - y'.1‖ + a₃ * Real.exp (2 * b * u) * ‖y.1 - y'.1‖ :=
          LemEstPicPhase.norm_add_le_of_le' (W := Pos d →L[ℝ] Pos d →L[ℝ] Pos d) (hSf.b3 i _ _)
            (hF.d2lip u hu _ _)
      _ ≤ σ₃ * ‖y.1 - y'.1‖ * Real.exp (2 * b * u) + a₃ * Real.exp (2 * b * u) * ‖y.1 - y'.1‖ := by linarith
      _ = (σ₃ + a₃) * Real.exp (2 * b * u) * ‖y.1 - y'.1‖ := by ring
      _ ≤ (σ₃ + a₃) * Real.exp (2 * b * u) * ‖y - y'‖ := by
          gcongr
          exact mul_nonneg (add_nonneg hSf.hσ₃ ha₃) (Real.exp_pos _).le

end Facts

/-- **LE-8h-2g.** The Picard map preserves the class `InPicClass T E σ a₂ a₃ b`, under explicit conditions on the
constants. `C` depends only on `AE1` and `T`. -/
theorem pic_inv (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {T AE1 : ℝ} (hT : 0 ≤ T) (hAE1 : 0 ≤ AE1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {f₀ : Phase d → ℝ} (ω : Fin n → ℝ) {ζ : Pos d → ℝ} {S : Fin n → Pos d → Pos d}
      {Φ : ℝ → Phase d → Phase d} {E : ℝ → Pos d → Pos d} {ft : ℝ → Phase d → ℝ}
      {AE2 Af1 Af2 Bf Rf ℓ c H₁ H₂ H₃ σ σS σ₂ σ₃ a₂ a₃ b : ℝ} {F : ℝ → Pos d → Pos d},
      PicRef s f₀ T Φ E ft AE1 AE2 Af1 Af2 Bf Rf ℓ c → PicSelf ζ S σS σ₂ σ₃ →
      ContDiff ℝ 2 f₀ → (∀ z, 0 ≤ f₀ z) → (∀ z, ‖fderiv ℝ f₀ z‖ ≤ H₁) →
      (∀ z, ‖fderiv ℝ (fderiv ℝ f₀) z‖ ≤ H₂) →
      0 ≤ H₃ → (∀ z z', ‖fderiv ℝ (fderiv ℝ f₀) z - fderiv ℝ (fderiv ℝ f₀) z'‖ ≤ H₃ * ‖z - z'‖) →
      (∑ j, ω j) = 1 → 0 ≤ σ → 0 ≤ a₂ → 0 ≤ a₃ → σS ≤ 1 →
      3 + AE1 + AE2 ≤ b →
      (σS + σ) * Real.exp (b * T) ≤ 1 →
      c * ((1 + AE2) * ℓ * (σS + σ) * Real.exp (b * T)) ≤ 1 / 2 →
      (∑ j, |ω j|) * ((2 * c * (1 + AE2) * ℓ * Af1 + 2 * Af2) * fieldConst d s (Rf + 1 + 1) +
        2 * Af1 * fieldConst d s (Rf + 1)) * (σS + σ) ≤ σ * (b - (2 + AE1 + AE2)) →
      (∑ j, |ω j|) * ((H₂ * Real.exp (max 1 (1 + AE1 + 1) * T) * Real.exp (max 1 (1 + AE1 + 1) * T) +
        H₁ * (C * (σ₂ + a₂) / b)) * fieldConst d s (Rf + 1)) ≤ a₂ →
      (∑ j, |ω j|) * ((H₃ * Real.exp (max 1 (1 + AE1 + 1) * T) ^ 3 +
          3 * H₂ * Real.exp (max 1 (1 + AE1 + 1) * T) * (C * (σ₂ + a₂) / b) +
          H₁ * (C * ((σ₃ + a₃) + (σ₂ + a₂) ^ 2) / b)) * fieldConst d s (Rf + 1 + 1) +
        2 * (H₂ * Real.exp (max 1 (1 + AE1 + 1) * T) * Real.exp (max 1 (1 + AE1 + 1) * T) +
          H₁ * (C * (σ₂ + a₂) / b)) * fieldConst d s (Rf + 1)) ≤ a₃ →
      InPicClass T E σ a₂ a₃ b F → InPicClass T E σ a₂ a₃ b (picT s f₀ ω ζ S T F) := by
  have hL : 0 ≤ max 1 (1 + AE1 + 1) := le_trans zero_le_one (le_max_left _ _)
  obtain ⟨C, hC0, hC⟩ := LemEstPicOrder2.pic_order2 hd hs0 hsd hL hT
  refine ⟨C, hC0, ?_⟩
  intro n f₀ ω ζ S Φ E ft AE2 Af1 Af2 Bf Rf ℓ c H₁ H₂ H₃ σ σS σ₂ σ₃ a₂ a₃ b F hR hSf hf₀2 hf₀0 hH₁ hH₂ hH₃0 hH₃
    hω hσ ha₂ ha₃ hσS1 hb hsmall hsmall2 hclose hd2c hd3c hF
  have hb0 : 0 < b := by linarith [hR.hAE2]
  have hX1 : ∀ t ∈ Icc (0 : ℝ) T, 1 ≤ Real.exp (b * t) := fun t ht =>
    Real.one_le_exp (mul_nonneg hb0.le ht.1)
  obtain ⟨hspec, -, hW0, hW1, hsupp⟩ := class_facts hT hAE1 hR hSf hσ hσS1 hb hsmall hF
  obtain ⟨hid, hcomp, hcont, hode, -⟩ := hspec
  have hfl8d := class_phase8d hT hAE1 hR hSf hσ hσS1 ha₂ ha₃ hb hsmall hF
  have hflT : ∀ i, ∃ (H : ℝ → Phase d → Phase d) (D : ℝ → Phase d → Phase d →L[ℝ] Phase d)
      (D2 : ℝ → Phase d → Phase d →L[ℝ] (Phase d →L[ℝ] Phase d)) (L L2 : ℝ),
      IsC1FieldM H D L ∧ IsC2DerivM D D2 L2 ∧ IsFlowOf H T (picY T (picG ζ S F) i) := fun i => by
    obtain ⟨H, D, D2, L2, h1, h2, h3, -⟩ := hfl8d i
    exact ⟨H, D, D2, _, L2, h1, h2, h3⟩
  obtain ⟨hTc2, hTcont⟩ := KineticRiesz.Impl.LaneAH.LemEstOrder2T.le8e_t_core hd hsd ω hT hf₀2 hf₀0 hflT hsupp
  have hO2 := hC f₀ ω (picY T (picG ζ S F)) H₁ H₂ H₃ (Rf + 1) b (σ₂ + a₂) (σ₃ + a₃) hf₀2 hf₀0 hH₁ hH₂ hH₃
    (by linarith [hR.hAE2]) (by linarith [hSf.hσ₂]) (by linarith [hSf.hσ₃]) hfl8d hsupp
  have hcl := LemEstPicClose.pic_close (DE := fun t x => fderiv ℝ (E t) x) (Df := fun t y => fderiv ℝ (ft t) y)
    hd hs0 hsd (hf₀2.continuous.measurable) hf₀0 ω hid hcomp hcont hode hAE1 hR.hAE2 hR.hAf2 hR.hℓ0 hR.hc0
    (by linarith [hSf.hσS]) hb hsmall (by linarith [hsmall2]) hR.hΦ0 hR.hΦ hR.hEd hR.hE1 hR.hE2 hR.hftm hR.hft0
    hR.hftd hR.hf1 hR.hf2 hR.hftB hR.hftR hR.hY (fun t ht x => by rw [hω, one_smul]; exact hR.hE t ht x) hR.hℓ
    hR.hco hW0 hW1
  have hσ₂ := hSf.hσ₂
  have hσ₃ := hSf.hσ₃
  -- constants
  have hW : 0 ≤ ∑ j, |ω j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hH₁0 : 0 ≤ H₁ := le_trans (by positivity) (hH₁ 0)
  have hH₂0 : 0 ≤ H₂ := le_trans (by positivity) (hH₂ 0)
  have hsd' : s + 1 < (d : ℝ) := hsd
  have hfc0 := fieldConst_nonneg hsd' (Rf + 1)
  have hfc1 := fieldConst_nonneg hsd' (Rf + 1 + 1)
  have hKpos : 0 < b - (2 + AE1 + AE2) := by linarith
  have hpT : ∀ t ∈ Icc (0 : ℝ) T, picT s f₀ ω ζ S T F t = compField s f₀ ω (picY T (picG ζ S F)) t :=
      fun t ht => by
    funext x; simp only [picT, clampT_of_mem ht]
  refine ⟨fun r => ?_, fun r => ?_, fun t ht x => ?_, fun t ht x x' => ?_, fun t ht x => ?_,
    fun t ht x x' => ?_, ?_⟩
  · funext x
    simp only [picT, clampT_of_mem (clampT_mem hT r)]
  · have e : picT s f₀ ω ζ S T F r = compField s f₀ ω (picY T (picG ζ S F)) (clampT T r) := by
      funext x; simp only [picT]
    rw [e]
    exact hTc2 _ (clampT_mem hT r)
  · rw [hpT t ht]
    refine ((hcl t ht).1 x).trans ?_
    set Kc := (2 * c * (1 + AE2) * ℓ * Af1 + 2 * Af2) * fieldConst d s (Rf + 1 + 1) +
      2 * Af1 * fieldConst d s (Rf + 1) with hKc
    have e : (∑ j, |ω j|) * Kc * ((σS + σ) * Real.exp (b * t) / (b - (2 + AE1 + AE2))) =
        ((∑ j, |ω j|) * Kc * (σS + σ)) * Real.exp (b * t) / (b - (2 + AE1 + AE2)) := by ring
    rw [e, div_le_iff₀ hKpos]
    calc ((∑ j, |ω j|) * Kc * (σS + σ)) * Real.exp (b * t)
        ≤ (σ * (b - (2 + AE1 + AE2))) * Real.exp (b * t) :=
          mul_le_mul_of_nonneg_right hclose (Real.exp_pos _).le
      _ = σ * Real.exp (b * t) * (b - (2 + AE1 + AE2)) := by ring
  · rw [hpT t ht]
    refine ((hcl t ht).2 x x').trans ?_
    set Kc := (2 * c * (1 + AE2) * ℓ * Af1 + 2 * Af2) * fieldConst d s (Rf + 1 + 1) +
      2 * Af1 * fieldConst d s (Rf + 1) with hKc
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have e : (∑ j, |ω j|) * Kc * ((σS + σ) * Real.exp (b * t) / (b - (2 + AE1 + AE2))) =
        ((∑ j, |ω j|) * Kc * (σS + σ)) * Real.exp (b * t) / (b - (2 + AE1 + AE2)) := by ring
    rw [e, div_le_iff₀ hKpos]
    calc ((∑ j, |ω j|) * Kc * (σS + σ)) * Real.exp (b * t)
        ≤ (σ * (b - (2 + AE1 + AE2))) * Real.exp (b * t) :=
          mul_le_mul_of_nonneg_right hclose (Real.exp_pos _).le
      _ = σ * Real.exp (b * t) * (b - (2 + AE1 + AE2)) := by ring
  · rw [hpT t ht]
    refine ((hO2 t ht).2.1 x).trans ?_
    exact arith2 hW hH₁0 hH₂0 hC0 (by linarith) hb0 hfc0 (hX1 t ht) hd2c
  · rw [hpT t ht]
    refine ((hO2 t ht).2.2 x x').trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hXX : Real.exp (b * t) ≤ Real.exp (2 * b * t) := Real.exp_le_exp.2 (by nlinarith [ht.1])
    exact arith3 hW hH₁0 hH₂0 hH₃0 (Real.exp_pos _).le hC0 (by linarith) hb0 hfc1 hfc0
      (hX1 t ht) hXX hd3c
  · have h0 := hTcont 0 (by norm_num)
    have e := (continuousMultilinearCurryFin0 ℝ (Pos d) (Pos d)).continuous.comp_continuousOn h0
    refine e.congr ?_
    rintro ⟨t, x⟩ hp
    simp only [Function.comp_apply]
    rw [hpT t (mem_prod.1 hp).1]
    exact ((continuousMultilinearCurryFin0 ℝ (Pos d) (Pos d)).apply_symm_apply _).symm

end KineticRiesz.Impl.LaneA.LemEstPicInv
