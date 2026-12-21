module

public import KineticRiesz.Impl.LaneA.LemEstPicHyp
public import KineticRiesz.Impl.Holtsmark.FlowFieldM
public import KineticRiesz.Impl.Holtsmark.FlowField2M

/-!
# lem:est LE-8h-2e (author A): Holtsmark phase-field data of the Picard fields

For `F` in the class U and a `C²` cut-off self-force `ζ S_i`, the clamped phase field
`kinH (picG ζ S F i) 0 T 0 r p = (p.2, picG ζ S F i (clamp r) p.1)` carries the Holtsmark data `IsC1FieldM` (bound
`max 1 (Cs + AE + 1)`) and `IsC2DerivM` (bound `σ₂ + a₂ e^{bT}`). It agrees with `(p.2, picG ζ S F i r p.1)` on `[0,T]`.
Joint measurability of the derivatives is derived in the Holtsmark builders `isC1FieldM_kin` and `isC2DerivM_kin`
(staged ports) from the joint continuity `cont0` of the class. These are the inputs of 8d (`LE8d_hier`) and 8e-t.
-/

set_option autoImplicit false

public section

open Set Filter Topology
open scoped NNReal

namespace KineticRiesz.Impl.LaneA.LemEstPicPhase

open KineticRiesz KineticRiesz.Impl.Holtsmark KineticRiesz.Impl.LaneA.LemEstPicClass
  KineticRiesz.Impl.LaneA.LemEstPicMap KineticRiesz.Impl.LaneA.LemEstPicHyp

variable {d n : ℕ} {T σ a₂ a₃ b AE Cs σ₂ : ℝ} {E : ℝ → Pos d → Pos d} {F : ℝ → Pos d → Pos d}
  {ζ : Pos d → ℝ} {S : Fin n → Pos d → Pos d}

theorem norm_add_le_of_le' {W : Type*} [NormedAddCommGroup W] {u v : W} {A B : ℝ} (hu : ‖u‖ ≤ A)
    (hv : ‖v‖ ≤ B) : ‖u + v‖ ≤ A + B :=
  (norm_add_le u v).trans (add_le_add hu hv)

/-- **LE-8h-2e.** Holtsmark data of the clamped phase field of `ζ S_i + F`, for `F` in the class. -/
theorem class_phase (hF : InPicClass T E σ a₂ a₃ b F) (hT : 0 ≤ T) (hb : 0 ≤ b)
    (hsm : σ * Real.exp (b * T) ≤ 1) (hAE : 0 ≤ AE) (hCs : 0 ≤ Cs) (ha₂ : 0 ≤ a₂)
    (hEd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, HasFDerivAt (E t) (fderiv ℝ (E t) x) x)
    (hE1 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖fderiv ℝ (E t) x‖ ≤ AE)
    (hS2 : ∀ i, ContDiff ℝ 2 (fun x => ζ x • S i x)) (hSd : ∀ i x, ‖fderiv ℝ (fun x => ζ x • S i x) x‖ ≤ Cs)
    (hS2b : ∀ i x, ‖fderiv ℝ (fderiv ℝ (fun x => ζ x • S i x)) x‖ ≤ σ₂) (i : Fin n) :
    IsC1FieldM (kinH (picG ζ S F i) (fun _ => 0) T 0)
        (kinD (fun r x => fderiv ℝ (picG ζ S F i r) x) (fun _ => 0) T 0) (max 1 (Cs + AE + 1)) ∧
      IsC2DerivM (kinD (fun r x => fderiv ℝ (picG ζ S F i r) x) (fun _ => 0) T 0)
        (kinD2 (fun r x => fderiv ℝ (fderiv ℝ (picG ζ S F i r)) x) (fun _ => 0) T 0)
        (σ₂ + a₂ * Real.exp (b * T)) ∧
      ∀ r ∈ Icc (0 : ℝ) T, ∀ p, kinH (picG ζ S F i) (fun _ => 0) T 0 r p = (p.2, picG ζ S F i r p.1) := by
  have hS1 : ∀ i, ContDiff ℝ 1 (fun x => ζ x • S i x) := fun i => (hS2 i).of_le (by norm_num)
  have hhyp := (class_flowHyp hF hT hb hsm hAE hCs hEd hE1 hS1 hSd).1
  have hG2 : ∀ r, ContDiff ℝ 2 (picG ζ S F i r) := fun r => (hS2 i).add (hF.c2 r)
  have hw : ContinuousOn (fun _ : ℝ => (0 : Pos d)) (Icc 0 T) := continuousOn_const
  have hEc : ContinuousOn (fun p : ℝ × Pos d => picG ζ S F i p.1 p.2) (Icc 0 T ×ˢ univ) :=
    ((hS2 i).continuous.comp continuous_snd).continuousOn.add hF.cont0
  have hfd : ∀ r, fderiv ℝ (picG ζ S F i r) =
      fun x => fderiv ℝ (fun x => ζ x • S i x) x + fderiv ℝ (F r) x := fun r => funext fun x =>
    (((hS2 i).differentiable (by norm_num) x).hasFDerivAt.add ((hF.diff r) x).hasFDerivAt).fderiv
  have hd2 : ∀ r x, HasFDerivAt (fderiv ℝ (picG ζ S F i r))
      (fderiv ℝ (fderiv ℝ (fun x => ζ x • S i x)) x + fderiv ℝ (fderiv ℝ (F r)) x) x := fun r x => by
    rw [hfd r]
    exact ((((hS2 i).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x).hasFDerivAt.add
      ((hF.diff2 r) x).hasFDerivAt
  have hL2 : ∀ r x, ‖fderiv ℝ (fderiv ℝ (picG ζ S F i r)) x‖ ≤ σ₂ + a₂ * Real.exp (b * T) := fun r x => by
    rw [(hd2 r x).fderiv]
    refine norm_add_le_of_le' (W := Pos d →L[ℝ] Pos d →L[ℝ] Pos d) (hS2b i x) ?_
    rw [hF.clamped r]
    have ht := clampT_mem hT r
    refine (hF.d2 _ ht x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ha₂)
    exact mul_le_mul_of_nonneg_left ht.2 hb
  refine ⟨?_, ?_, fun r hr p => ?_⟩
  · exact isC1FieldM_kin hT hEc (fun r _ x => ((hG2 r).differentiable (by norm_num) x).hasFDerivAt)
      (fun r _ => (hG2 r).continuous_fderiv (by norm_num)) (fun r _ x => hhyp.2.2.1 i r x) hw
  · exact isC2DerivM_kin hT hEc (fun r _ x => ((hG2 r).differentiable (by norm_num) x).hasFDerivAt)
      (fun r _ x => (hd2 r x).differentiableAt.hasFDerivAt)
      (fun r _ => ((hG2 r).fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num))
      (fun r _ x => hL2 r x) hw
  · simp [kinH, liftedField, noiseInc, min_eq_left hr.2, max_eq_right hr.1]

end KineticRiesz.Impl.LaneA.LemEstPicPhase
