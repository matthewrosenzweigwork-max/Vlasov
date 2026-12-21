module

public import KineticRiesz.Impl.LaneA.LemEstPair
public import KineticRiesz.Frozen.LaneF.TransKernel
public import KineticRiesz.Frozen.LaneF.CutScore

/-!
# lem:est LE-17b (helper S2, author T; reviewer C): the velocity gradient of the pair kernel `H_{ij,b}[u]`

Source l.4170-4176: `|∇_v H_{ij,b}[u]| ≲ W b^{-a} (1 + u/b) (I_u + b^p)` at positivity points. The statement is
`Workers/T/notes/LE17b_STATEMENT.v2.lean.txt` (sha256 c4b55db59af94977da4af539efe3fd76569836344762efb71dc534f866e6db93,
accepted by the coordinator; `pairKernel_fderiv_bound` has exactly its binders and conclusion).

Pattern of LE-17a (`LemEstPair.pairKernel_pos_bound`): `C` depends only on `(d, q, s, K, δ, φ, R)`; the density hypotheses
are the TC-2 (K)(R)(M) facts at time `τ = t + u`; the flow hypotheses (`∇_v X(u) = O(u)`, `∇_v Ψ = O(1)`) are discharged
by T's node 17b-flow; `Gχ`, `G1` (cut-score value and derivative bounds) by T's node 17b-score.

Provenance (reused unchanged): F's `dyadicPiece_fderiv_bound`, `dyadicMean_hasFDerivAt` (DyadicBounds, DyadicMeans); A's
`centeredKernel_pos_bound`, `gridDist_comm`, `gridWeight_nonneg` (LemEstPair).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneT.LemEst

open MeasureTheory Set
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA.LemEst

open Classical in
theorem cutScore_apply {d n : ℕ} (f₀ h : Phase d → ℝ) (χ : ℝ → ℝ) (H : ℝ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (i : Fin n) (τ : ℝ) (y : Phase d) (k : Pos d) :
    cutScore f₀ h χ H Ψ i τ y k =
      (χ (H * Real.log n * h (Ψ i τ 0 y)) •
        (if 0 < compDens f₀ Ψ i τ y then
          fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i τ (y.1, v))) y.2
         else (0 : Pos d →L[ℝ] ℝ))) k := by
  unfold cutScore
  split_ifs <;> simp

open Classical in
theorem norm_Abar_le {d n : ℕ} (f₀ h : Phase d → ℝ) (χ : ℝ → ℝ) (H : ℝ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (i : Fin n) (τ : ℝ) (y : Phase d) {Gχ : ℝ}
    (hpos : 0 < compDens f₀ Ψ i τ y)
    (hG : |χ (H * Real.log n * h (Ψ i τ 0 y))| *
      ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i τ (y.1, v))) y.2‖ ≤ Gχ) :
    ‖χ (H * Real.log n * h (Ψ i τ 0 y)) •
        (if 0 < compDens f₀ Ψ i τ y then
          fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i τ (y.1, v))) y.2
         else (0 : Pos d →L[ℝ] ℝ))‖ ≤ Gχ := by
  simp only [hpos, ↓reduceIte, norm_smul, Real.norm_eq_abs]
  exact hG

/-- Derivative of the centered kernel in the position of its first phase. -/
theorem hasFDerivAt_centered_fst {d q n : ℕ} (hq : 2 * q ≤ d) (s : ℝ) (φ : ℝ → ℝ) (b : ℝ)
    (f₀ : Phase d → ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (j : Fin n) (τ : ℝ) (w w' : Phase d)
    {DJ : Pos d × Pos d →L[ℝ] Pos d}
    (hJ : HasFDerivAt (fun p : Pos d × Pos d => dyadicPiece s q hq φ b p.1 p.2) DJ (w.1, w'.1))
    {L : Pos d →L[ℝ] Pos d}
    (hL : HasFDerivAt (fun x' => ∫ y, dyadicPiece s q hq φ b x' y.1 ∂(densMeas (compDens f₀ Ψ j τ))) L w.1) :
    HasFDerivAt (fun y : Phase d => centeredKernel f₀ N side Ψ (dyadicPiece s q hq φ b) j τ y w')
      (((n : ℝ) * gridWeight N side j) •
        ((DJ.comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)) - L).comp
          (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)))) w := by
  have h1 : HasFDerivAt (fun y : Phase d => dyadicPiece s q hq φ b y.1 w'.1)
      (DJ.comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)) |>.comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))) w := by
    have hc : HasFDerivAt (fun y : Phase d => (y.1, w'.1))
        ((ContinuousLinearMap.inl ℝ (Pos d) (Pos d)).comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))) w := by
      exact (hasFDerivAt_fst (p := w)).prodMk (hasFDerivAt_const w'.1 w) |>.congr_fderiv (by
        ext y <;> simp)
    exact hJ.comp w hc
  have h2 : HasFDerivAt (fun y : Phase d => ∫ y', dyadicPiece s q hq φ b y.1 y'.1 ∂(densMeas (compDens f₀ Ψ j τ)))
      (L.comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))) w :=
    hL.comp w (hasFDerivAt_fst (p := w))
  have h3 := (h1.sub h2).const_smul ((n : ℝ) * gridWeight N side j)
  have e : (fun y : Phase d => centeredKernel f₀ N side Ψ (dyadicPiece s q hq φ b) j τ y w') =
      ((n : ℝ) * gridWeight N side j) • ((fun y : Phase d => dyadicPiece s q hq φ b y.1 w'.1) -
        fun y : Phase d => ∫ y', dyadicPiece s q hq φ b y.1 y'.1 ∂(densMeas (compDens f₀ Ψ j τ))) := by
    funext y
    simp only [centeredKernel, Pi.smul_apply, Pi.sub_apply]
  rw [e]
  refine h3.congr_fderiv (ContinuousLinearMap.ext fun y => ?_)
  simp [ContinuousLinearMap.comp_apply]

/-- Derivative of the centered kernel in the position of its second phase. -/
theorem hasFDerivAt_centered_snd {d q n : ℕ} (hq : 2 * q ≤ d) (s : ℝ) (φ : ℝ → ℝ) (b : ℝ)
    (f₀ : Phase d → ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (i : Fin n) (τ : ℝ) (w w' : Phase d)
    {DJ : Pos d × Pos d →L[ℝ] Pos d}
    (hJ : HasFDerivAt (fun p : Pos d × Pos d => dyadicPiece s q hq φ b p.1 p.2) DJ (w'.1, w.1)) :
    HasFDerivAt (fun y : Phase d => centeredKernel f₀ N side Ψ (dyadicPiece s q hq φ b) i τ w' y)
      (((n : ℝ) * gridWeight N side i) •
        ((DJ.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))).comp
          (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)))) w := by
  have h1 : HasFDerivAt (fun y : Phase d => dyadicPiece s q hq φ b w'.1 y.1)
      ((DJ.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))).comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))) w := by
    have hc : HasFDerivAt (fun y : Phase d => (w'.1, y.1))
        ((ContinuousLinearMap.inr ℝ (Pos d) (Pos d)).comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))) w := by
      exact (hasFDerivAt_const w'.1 w).prodMk (hasFDerivAt_fst (p := w)) |>.congr_fderiv (by
        ext y <;> simp)
    exact hJ.comp w hc
  have h3 := (h1.sub_const (∫ y', dyadicPiece s q hq φ b w'.1 y'.1 ∂(densMeas (compDens f₀ Ψ i τ)))).const_smul
    ((n : ℝ) * gridWeight N side i)
  have e : (fun y : Phase d => centeredKernel f₀ N side Ψ (dyadicPiece s q hq φ b) i τ w' y) =
      fun y : Phase d => ((n : ℝ) * gridWeight N side i) •
        (dyadicPiece s q hq φ b w'.1 y.1 -
          ∫ y', dyadicPiece s q hq φ b w'.1 y'.1 ∂(densMeas (compDens f₀ Ψ i τ))) := by
    funext y
    simp only [centeredKernel]
  rw [e]
  exact h3

theorem norm_Dk1_le {d : ℕ} (c : ℝ) (hc : 0 ≤ c) (DJ : Pos d × Pos d →L[ℝ] Pos d) (L : Pos d →L[ℝ] Pos d)
    (p : Phase d) :
    ‖(c • ((DJ.comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)) - L).comp
      (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)))) p‖ ≤ c * (‖DJ‖ + ‖L‖) * ‖p.1‖ := by
  simp only [smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.coe_fst']
  rw [norm_smul, Real.norm_of_nonneg hc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  refine (norm_sub_le _ _).trans ?_
  rw [add_mul]
  refine add_le_add ?_ (L.le_opNorm _)
  refine (DJ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (norm_nonneg _))
  simp [Prod.norm_def]

theorem norm_Dk2_le {d : ℕ} (c : ℝ) (hc : 0 ≤ c) (DJ : Pos d × Pos d →L[ℝ] Pos d) (p : Phase d) :
    ‖(c • ((DJ.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))).comp
      (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)))) p‖ ≤ c * ‖DJ‖ * ‖p.1‖ := by
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst']
  rw [norm_smul, Real.norm_of_nonneg hc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  refine (DJ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (norm_nonneg _))
  simp [Prod.norm_def]

open Classical in
/-- Assembly of the velocity derivative of the transported pair kernel. -/
theorem hasFDerivAt_transKernel_v {d q n : ℕ} (s : ℝ) (hq : 2 * q ≤ d) (f₀ h : Phase d → ℝ) (χ : ℝ → ℝ)
    (H : ℝ) (φ : ℝ → ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d)
    (b : ℝ) (i j : Fin n) (t u : ℝ) (z z' : Phase d)
    {DA : Phase d →L[ℝ] (Pos d →L[ℝ] ℝ)}
    (hDA : HasFDerivAt (fun y : Phase d => χ (H * Real.log n * h (Ψ i (t + u) 0 y)) •
          (if 0 < compDens f₀ Ψ i (t + u) y then
            fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i (t + u) (y.1, v))) y.2
           else (0 : Pos d →L[ℝ] ℝ))) DA (Ψ i t (t + u) z))
    {Dk1 Dk2 : Phase d →L[ℝ] Pos d}
    (hKd1 : HasFDerivAt (fun y : Phase d =>
      centeredKernel f₀ N side Ψ (dyadicPiece s q hq φ b) j (t + u) y (Ψ j t (t + u) z')) Dk1 (Ψ i t (t + u) z))
    (hKd2 : HasFDerivAt (fun y : Phase d =>
      centeredKernel f₀ N side Ψ (dyadicPiece s q hq φ b) i (t + u) (Ψ j t (t + u) z') y) Dk2 (Ψ i t (t + u) z))
    {DY : Pos d →L[ℝ] Phase d} (hDY : HasFDerivAt (fun v => Ψ i t (t + u) (z.1, v)) DY z.2) :
    HasFDerivAt (fun v => transKernel s hq f₀ h χ H φ N side Ψ b i j t u (z.1, v) z')
      ((((χ (H * Real.log n * h (Ψ i (t + u) 0 (Ψ i t (t + u) z))) •
          (if 0 < compDens f₀ Ψ i (t + u) (Ψ i t (t + u) z) then
            fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i (t + u) ((Ψ i t (t + u) z).1, v)))
              (Ψ i t (t + u) z).2
           else (0 : Pos d →L[ℝ] ℝ))).comp Dk1 +
        DA.flip (centeredKernel f₀ N side Ψ (dyadicPiece s q hq φ b) j (t + u) (Ψ i t (t + u) z)
          (Ψ j t (t + u) z'))) +
        (χ (H * Real.log n * h (Ψ j (t + u) 0 (Ψ j t (t + u) z'))) •
          (if 0 < compDens f₀ Ψ j (t + u) (Ψ j t (t + u) z') then
            fderiv ℝ (fun v => Real.log (compDens f₀ Ψ j (t + u) ((Ψ j t (t + u) z').1, v)))
              (Ψ j t (t + u) z').2
           else (0 : Pos d →L[ℝ] ℝ))).comp Dk2).comp DY) z.2 := by
  have hT1 := hDA.clm_apply hKd1
  have hT2 := (χ (H * Real.log n * h (Ψ j (t + u) 0 (Ψ j t (t + u) z'))) •
          (if 0 < compDens f₀ Ψ j (t + u) (Ψ j t (t + u) z') then
            fderiv ℝ (fun v => Real.log (compDens f₀ Ψ j (t + u) ((Ψ j t (t + u) z').1, v)))
              (Ψ j t (t + u) z').2
           else (0 : Pos d →L[ℝ] ℝ))).hasFDerivAt.comp (Ψ i t (t + u) z) hKd2
  have hT := (hT1.add hT2).comp z.2 hDY
  have hfun : (fun v => transKernel s hq f₀ h χ H φ N side Ψ b i j t u (z.1, v) z') =
      ((fun y : Phase d => (χ (H * Real.log n * h (Ψ i (t + u) 0 y)) •
          (if 0 < compDens f₀ Ψ i (t + u) y then
            fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i (t + u) (y.1, v))) y.2
           else (0 : Pos d →L[ℝ] ℝ))) (centeredKernel f₀ N side Ψ (dyadicPiece s q hq φ b) j (t + u) y
              (Ψ j t (t + u) z')) +
        (χ (H * Real.log n * h (Ψ j (t + u) 0 (Ψ j t (t + u) z'))) •
          (if 0 < compDens f₀ Ψ j (t + u) (Ψ j t (t + u) z') then
            fderiv ℝ (fun v => Real.log (compDens f₀ Ψ j (t + u) ((Ψ j t (t + u) z').1, v)))
              (Ψ j t (t + u) z').2
           else (0 : Pos d →L[ℝ] ℝ)))
          (centeredKernel f₀ N side Ψ (dyadicPiece s q hq φ b) i (t + u) (Ψ j t (t + u) z') y)) ∘
        (fun v => Ψ i t (t + u) (z.1, v))) := by
    funext v
    simp only [Function.comp_apply, transKernel, pairKernel, cutScore_apply]
  rw [hfun]
  exact hT

/-- Operator norm of the assembled velocity derivative. -/
theorem norm_Dtrans_le {d : ℕ} (Ai Aj : Pos d →L[ℝ] ℝ) (DA : Phase d →L[ℝ] (Pos d →L[ℝ] ℝ))
    (Dk1 Dk2 : Phase d →L[ℝ] Pos d) (k : Pos d) (DY : Pos d →L[ℝ] Phase d)
    {Gχ G1 Cx Cv u E1 E2 Kn : ℝ} (hG0 : 0 ≤ Gχ) (hG1 : 0 ≤ G1) (hCx : 0 ≤ Cx) (hCv : 0 ≤ Cv) (hu : 0 ≤ u)
    (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2) (hKn : 0 ≤ Kn)
    (hAi : ‖Ai‖ ≤ Gχ) (hAj : ‖Aj‖ ≤ Gχ) (hDA : ‖DA‖ ≤ G1)
    (hD1 : ∀ p, ‖Dk1 p‖ ≤ E1 * ‖p.1‖) (hD2 : ∀ p, ‖Dk2 p‖ ≤ E2 * ‖p.1‖) (hk : ‖k‖ ≤ Kn)
    (hDYx : ∀ y, ‖(DY y).1‖ ≤ Cx * u * ‖y‖) (hDYv : ∀ y, ‖DY y‖ ≤ Cv * ‖y‖) :
    ‖(((Ai.comp Dk1 + DA.flip k) + Aj.comp Dk2).comp DY)‖ ≤
      Gχ * E1 * (Cx * u) + G1 * Cv * Kn + Gχ * E2 * (Cx * u) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun y => ?_)
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.flip_apply]
  have hy0 : 0 ≤ ‖y‖ := norm_nonneg y
  have e1 : ‖Ai (Dk1 (DY y))‖ ≤ Gχ * (E1 * (Cx * u * ‖y‖)) :=
    (Ai.le_opNorm _).trans (mul_le_mul hAi ((hD1 _).trans (mul_le_mul_of_nonneg_left (hDYx y) hE1))
      (norm_nonneg _) hG0)
  have e3 : ‖Aj (Dk2 (DY y))‖ ≤ Gχ * (E2 * (Cx * u * ‖y‖)) :=
    (Aj.le_opNorm _).trans (mul_le_mul hAj ((hD2 _).trans (mul_le_mul_of_nonneg_left (hDYx y) hE2))
      (norm_nonneg _) hG0)
  have e2 : ‖DA (DY y) k‖ ≤ G1 * (Cv * ‖y‖) * Kn :=
    ((DA (DY y)).le_opNorm k).trans (mul_le_mul ((DA.le_opNorm _).trans (mul_le_mul hDA (hDYv y)
      (norm_nonneg _) hG1)) hk (norm_nonneg _) (by positivity))
  refine (norm_add₃_le).trans ?_
  nlinarith [e1, e2, e3]

/-- Real arithmetic of LE-17b. -/
theorem arith17b {Gχ G1 Cx Cv C0 C1 Cm W Bw Bp I M u b : ℝ} (hb : 0 < b) (hu : 0 ≤ u) (hG0 : 0 ≤ Gχ)
    (hG1 : 0 ≤ G1) (hCx : 0 ≤ Cx) (hCv : 0 ≤ Cv) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hCm : 0 ≤ Cm)
    (hW0 : 0 ≤ W) (hBw : 0 ≤ Bw) (hBp : 0 ≤ Bp) (hI0 : 0 ≤ I) (hM : 0 ≤ M) :
    Gχ * (W * (C1 * (Bw / b) * I + Cm * M * (Bw * Bp / b))) * (Cx * u) +
      G1 * Cv * (C0 * (W * Bw * (I + M * Bp))) +
      Gχ * (W * (C1 * (Bw / b) * I)) * (Cx * u) ≤
    (C0 + 2 * C1 + Cm) * W * Bw * (1 + u / b) * (I + M * Bp) * (Gχ * (1 + Cx) + G1 * Cv) := by
  obtain ⟨r, hr⟩ : ∃ r, r = u / b := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ div_nonneg hu hb.le
  have hu' : u * b⁻¹ = r := by rw [hr, div_eq_mul_inv]
  obtain ⟨X, hX⟩ : ∃ X, X = W * Bw * (I + M * Bp) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := hX ▸ by positivity
  have key1 : Gχ * (W * (C1 * (Bw / b) * I + Cm * M * (Bw * Bp / b))) * (Cx * u) +
      Gχ * (W * (C1 * (Bw / b) * I)) * (Cx * u) =
      Gχ * Cx * r * (W * Bw * (2 * C1 * I + Cm * M * Bp)) := by
    rw [← hu']; simp only [div_eq_mul_inv]; ring
  have hin : 2 * C1 * I + Cm * M * Bp ≤ (2 * C1 + Cm) * (I + M * Bp) := by
    nlinarith [mul_nonneg hC1 (mul_nonneg hM hBp), mul_nonneg hCm hI0]
  have key2 : W * Bw * (2 * C1 * I + Cm * M * Bp) ≤ (2 * C1 + Cm) * X := by
    rw [hX]
    calc W * Bw * (2 * C1 * I + Cm * M * Bp) ≤ W * Bw * ((2 * C1 + Cm) * (I + M * Bp)) :=
          mul_le_mul_of_nonneg_left hin (mul_nonneg hW0 hBw)
      _ = _ := by ring
  have f1 : Cx * r * (2 * C1 + Cm) ≤ (C0 + 2 * C1 + Cm) * (1 + r) * (1 + Cx) := by
    nlinarith [mul_nonneg hr0 hCx, mul_nonneg hC0 hr0, mul_nonneg hC0 hCx, mul_nonneg hC0 (mul_nonneg hr0 hCx),
      mul_nonneg hC1 (mul_nonneg hr0 hCx), mul_nonneg hCm (mul_nonneg hr0 hCx), mul_nonneg hC1 hCx,
      mul_nonneg hCm hCx, mul_nonneg hC1 hr0, mul_nonneg hCm hr0]
  have f2 : C0 ≤ (C0 + 2 * C1 + Cm) * (1 + r) := by
    nlinarith [mul_nonneg hC0 hr0, mul_nonneg hC1 hr0, mul_nonneg hCm hr0]
  have hfin : Gχ * Cx * r * (2 * C1 + Cm) + G1 * Cv * C0 ≤
      (C0 + 2 * C1 + Cm) * (1 + r) * (Gχ * (1 + Cx) + G1 * Cv) := by
    have h1 := mul_le_mul_of_nonneg_left f1 hG0
    have h2 := mul_le_mul_of_nonneg_left f2 (mul_nonneg hG1 hCv)
    nlinarith
  have e1 : Gχ * (W * (C1 * (Bw / b) * I + Cm * M * (Bw * Bp / b))) * (Cx * u) +
      G1 * Cv * (C0 * (W * Bw * (I + M * Bp))) +
      Gχ * (W * (C1 * (Bw / b) * I)) * (Cx * u) =
      (Gχ * Cx * r * (W * Bw * (2 * C1 * I + Cm * M * Bp))) + G1 * Cv * (C0 * X) := by
    rw [hX]; linear_combination key1
  rw [e1, ← hr]
  calc Gχ * Cx * r * (W * Bw * (2 * C1 * I + Cm * M * Bp)) + G1 * Cv * (C0 * X)
      ≤ Gχ * Cx * r * ((2 * C1 + Cm) * X) + G1 * Cv * (C0 * X) := by
        have := mul_le_mul_of_nonneg_left key2 (mul_nonneg (mul_nonneg hG0 hCx) hr0)
        linarith
    _ = (Gχ * Cx * r * (2 * C1 + Cm) + G1 * Cv * C0) * X := by ring
    _ ≤ ((C0 + 2 * C1 + Cm) * (1 + r) * (Gχ * (1 + Cx) + G1 * Cv)) * X :=
        mul_le_mul_of_nonneg_right hfin hX0
    _ = _ := by rw [hX]; ring

theorem pairKernel_fderiv_bound (d q : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hq : 2 * q ≤ d) (hp : 2 ≤ d - q)
    (K : Set (Pos d)) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφs : ∀ r, φ r ≠ 0 → r ∈ Icc (1 / 2 : ℝ) 2) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 0 < b → b ≤ 1 / 2 → ∀ {n : ℕ} (f₀ h : Phase d → ℝ) (χ : ℝ → ℝ) (H : ℝ)
      (N : ℕ) (side : Fin n → Fin q → ℕ) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (i j : Fin n)
      (t u : ℝ) (z z' : Phase d) (M W Gχ G1 Cx Cv : ℝ),
      0 ≤ u → 0 ≤ M → 0 ≤ Gχ → 0 ≤ G1 → 0 ≤ Cx → 0 ≤ Cv →
      (∀ l, (n : ℝ) * gridWeight N side l ≤ W) →
      (∀ l, Measurable (compDens f₀ Ψ l (t + u))) → (∀ l y, compDens f₀ Ψ l (t + u) y ≤ M) →
      (∀ l y, compDens f₀ Ψ l (t + u) y ≠ 0 →
        y.1 ∈ K ∧ (∀ k, δ ≤ planeRadius q hq k y.1) ∧ ‖y.2‖ ≤ R) →
      0 < compDens f₀ Ψ i (t + u) (Ψ i t (t + u) z) → 0 < compDens f₀ Ψ j (t + u) (Ψ j t (t + u) z') →
      -- cut-score bound at the two transported phases (v2, coordinator ruling): |χ(H log n h_{i,τ})| ‖∇_v log μ_{i,τ}‖ ≤ Gχ
      |χ (H * Real.log n * h (Ψ i (t + u) 0 (Ψ i t (t + u) z)))| *
        ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i (t + u) ((Ψ i t (t + u) z).1, v)))
          (Ψ i t (t + u) z).2‖ ≤ Gχ →
      |χ (H * Real.log n * h (Ψ j (t + u) 0 (Ψ j t (t + u) z')))| *
        ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ j (t + u) ((Ψ j t (t + u) z').1, v)))
          (Ψ j t (t + u) z').2‖ ≤ Gχ →
      -- the cut-off score field of species i has derivative DA at the transported phase, with ‖DA‖ ≤ G1
      ∀ DA : Phase d →L[ℝ] (Pos d →L[ℝ] ℝ),
        HasFDerivAt (fun y : Phase d => χ (H * Real.log n * h (Ψ i (t + u) 0 y)) •
          (if 0 < compDens f₀ Ψ i (t + u) y then
            fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i (t + u) (y.1, v))) y.2
           else (0 : Pos d →L[ℝ] ℝ))) DA (Ψ i t (t + u) z) → ‖DA‖ ≤ G1 →
      -- the flow in the initial velocity
      ∀ DY : Pos d →L[ℝ] Phase d,
        HasFDerivAt (fun v => Ψ i t (t + u) (z.1, v)) DY z.2 →
        (∀ y, ‖(DY y).1‖ ≤ Cx * u * ‖y‖) → (∀ y, ‖DY y‖ ≤ Cv * ‖y‖) →
      DifferentiableAt ℝ (fun v => transKernel s hq f₀ h χ H φ N side Ψ b i j t u (z.1, v) z') z.2 ∧
      ‖fderiv ℝ (fun v => transKernel s hq f₀ h χ H φ N side Ψ b i j t u (z.1, v) z') z.2‖ ≤
        C * W * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) * (1 + u / b) *
          ((if gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * b then 1 else 0) +
            M * b ^ (((d - q : ℕ) : ℝ))) * (Gχ * (1 + Cx) + G1 * Cv) := by
  obtain ⟨C0, hC0, hk⟩ := centeredKernel_pos_bound d q s hs0 hq hp K hK δ hδ hφ hφs R
  obtain ⟨C1, hC1, hJd⟩ := dyadicPiece_fderiv_bound q s hs0 hq hp K hK δ hδ hφ hφs
  obtain ⟨Cm, hCm, hmean⟩ := dyadicMean_hasFDerivAt q s hs0 hq hp K hK δ hδ hφ hφs R
  refine ⟨C0 + 2 * C1 + Cm, by positivity, ?_⟩
  intro b hb hb2 n f₀ h χ H N side Ψ i j t u z z' M W Gχ G1 Cx Cv hu hM hG0 hG1 hCx hCv hW hmeas hfM hfS
    hwpos hw'pos hGw hGw' DA hDA hDAb DY hDY hDYx hDYv
  set P : ℝ := ((d - q : ℕ) : ℝ) with hP
  set a : ℝ := P / 2 + orbitExcess d q s with ha
  have hwS := hfS i _ hwpos.ne'
  have hw'S := hfS j _ hw'pos.ne'
  obtain ⟨hJd1, hJb1⟩ := hJd b hb _ hwS.1 _ hw'S.1 hwS.2.1 hw'S.2.1
  obtain ⟨hJd2, hJb2⟩ := hJd b hb _ hw'S.1 _ hwS.1 hw'S.2.1 hwS.2.1
  obtain ⟨L, hL, hLb⟩ := hmean b hb hb2 (compDens f₀ Ψ j (t + u)) M (hmeas j) hM (hfM j) (hfS j) _ hwS.1 hwS.2.1
  have hk1 := hk b hb hb2 f₀ N side Ψ j (t + u) (Ψ i t (t + u) z) (Ψ j t (t + u) z') M W hM (hW j) (hmeas j)
    (hfM j) (hfS j) hwS.1 hwS.2.1 hw'pos
  rw [gridDist_comm q hq _ _] at hJb2
  have hKd1 := hasFDerivAt_centered_fst hq s φ b f₀ N side Ψ j (t + u) (Ψ i t (t + u) z) (Ψ j t (t + u) z')
    hJd1.hasFDerivAt hL
  have hKd2 := hasFDerivAt_centered_snd hq s φ b f₀ N side Ψ i (t + u) (Ψ i t (t + u) z) (Ψ j t (t + u) z')
    hJd2.hasFDerivAt
  have hT' := hasFDerivAt_transKernel_v s hq f₀ h χ H φ N side Ψ b i j t u z z' hDA hKd1 hKd2 hDY
  refine ⟨hT'.differentiableAt, ?_⟩
  rw [hT'.fderiv]
  have hW0 : 0 ≤ W := le_trans (mul_nonneg (Nat.cast_nonneg n) (gridWeight_nonneg N side j)) (hW j)
  have hnw1 : 0 ≤ (n : ℝ) * gridWeight N side j := mul_nonneg (Nat.cast_nonneg n) (gridWeight_nonneg N side j)
  have hnw2 : 0 ≤ (n : ℝ) * gridWeight N side i := mul_nonneg (Nat.cast_nonneg n) (gridWeight_nonneg N side i)
  have hBw : 0 ≤ b ^ (-a) := Real.rpow_nonneg hb.le _
  have hBp : 0 ≤ b ^ P := Real.rpow_nonneg hb.le _
  have hba1 : b ^ (-a - 1) = b ^ (-a) / b := Real.rpow_sub_one hb.ne' (-a)
  have hbm : b ^ (P - a - 1) = b ^ (-a) * b ^ P / b := by
    rw [Real.rpow_sub_one hb.ne' (P - a), show P - a = -a + P by ring, Real.rpow_add hb]
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = if gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * b then 1 else 0 :=
    ⟨_, rfl⟩
  have hI0 : 0 ≤ I := by rw [hI]; split_ifs <;> norm_num
  rw [← hI] at hk1 hJb1 hJb2
  rw [← hI]
  rw [hba1] at hJb1 hJb2
  have hLb' : ‖L‖ ≤ Cm * M * (b ^ (-a) * b ^ P / b) := by rw [← hbm]; exact hLb
  have hE1 : ∀ p : Phase d, ‖(((n : ℝ) * gridWeight N side j) •
        ((fderiv ℝ (fun y : Pos d × Pos d => dyadicPiece s q hq φ b y.1 y.2)
          ((Ψ i t (t + u) z).1, (Ψ j t (t + u) z').1)).comp
          (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)) - L).comp
          (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))) p‖ ≤
      W * (C1 * (b ^ (-a) / b) * I + Cm * M * (b ^ (-a) * b ^ P / b)) * ‖p.1‖ := fun p => by
    refine (norm_Dk1_le _ hnw1 _ _ p).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact mul_le_mul (hW j) (add_le_add hJb1 hLb') (by positivity) hW0
  have hE2 : ∀ p : Phase d, ‖(((n : ℝ) * gridWeight N side i) •
        ((fderiv ℝ (fun y : Pos d × Pos d => dyadicPiece s q hq φ b y.1 y.2)
          ((Ψ j t (t + u) z').1, (Ψ i t (t + u) z).1)).comp
          (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))).comp
          (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))) p‖ ≤
      W * (C1 * (b ^ (-a) / b) * I) * ‖p.1‖ := fun p => by
    refine (norm_Dk2_le _ hnw2 _ p).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact mul_le_mul (hW i) hJb2 (by positivity) hW0
  have hkn : ‖centeredKernel f₀ N side Ψ (dyadicPiece s q hq φ b) j (t + u) (Ψ i t (t + u) z)
      (Ψ j t (t + u) z')‖ ≤ C0 * (W * b ^ (-a) * (I + M * b ^ P)) := by
    refine hk1.trans (le_of_eq ?_); ring
  refine (norm_Dtrans_le _ _ DA _ _ _ DY hG0 hG1 hCx hCv hu (by positivity) (by positivity) (by positivity)
    (norm_Abar_le f₀ h χ H Ψ i (t + u) _ hwpos hGw) (norm_Abar_le f₀ h χ H Ψ j (t + u) _ hw'pos hGw') hDAb
    hE1 hE2 hkn hDYx hDYv).trans ?_
  have := arith17b (Gχ := Gχ) (G1 := G1) (Cx := Cx) (Cv := Cv) (C0 := C0) (C1 := C1) (Cm := Cm) (W := W)
    (Bw := b ^ (-a)) (Bp := b ^ P) (I := I) (M := M) (u := u) (b := b) hb hu hG0 hG1 hCx hCv hC0 hC1 hCm hW0
    hBw hBp hI0 hM
  exact this

end KineticRiesz.Impl.LaneT.LemEst
