module

public import KineticRiesz.Impl.LaneD.QREstimate
public import KineticRiesz.Frozen.Shared.Phase
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# lem:local, node L2b: the `Q_u` identity from the first variational equation (lane D)

Source: proof of lem:local, l.9681-9684 ("twice integrating the characteristic equations gives
`Q_u = -τ I + λ ∫_u^t (r-u) ∇F_r(X_{r,t}) Q_r dr`").

The inputs are hypotheses on arbitrary functions; they are the shape of L1a's first variational
identity (A1) and are discharged by L1a at assembly. Nothing here refers to another lane's theorem.

* `integral_tail_swap`: `∫_u^t ∫_r^t h = ∫_u^t (s - u) h(s) ds`;
* `rebase`: `DY_u = 1 + ∫_0^u K` and `DY_t ∘ P = 1` give `DY_u ∘ P = 1 - ∫_u^t K ∘ P`;
* `kinD`: the derivative `(dx, dv) ↦ (dv, κ N dx)` of a kinetic field;
* `Q_identity`: for `G_u = 1 - ∫_u^t kinD(N_r) ∘ G_r`, the block `Q_u = fst ∘ G_u ∘ inr` satisfies
  exactly the hypothesis of `QREstimate.norm_Q_le`.

Proof-internal helpers; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Topology intervalIntegral

namespace KineticRiesz.Impl.LaneD.KinFlowQ

/-- `∫_u^t (∫_r^t h) dr = ∫_u^t (s - u) • h s ds` for continuous `h`. -/
theorem integral_tail_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {h : ℝ → E} (hh : Continuous h) (u t : ℝ) :
    ∫ r in u..t, (∫ s in r..t, h s) = ∫ s in u..t, (s - u) • h s := by
  set G : ℝ → E := fun r => ∫ s in r..t, h s with hG
  have hGd : ∀ r, HasDerivAt G (-h r) r := by
    intro r
    have h1 : HasDerivAt (fun r => ∫ s in t..r, h s) (h r) r :=
      intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable _ _)
        hh.aestronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt
    have h2 : G = fun r => -∫ s in t..r, h s := by
      funext r; simp only [hG]; rw [intervalIntegral.integral_symm]
    rw [h2]; exact h1.neg
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun r => (hGd r).continuousAt
  have hΦ : ∀ r ∈ uIcc u t, HasDerivAt (fun r => (r - u) • G r) (G r + (r - u) • (-h r)) r := by
    intro r _
    exact (((hasDerivAt_id' r).sub_const u).smul (hGd r)).congr_deriv (by rw [one_smul, add_comm])
  have hint : IntervalIntegrable (fun r => G r + (r - u) • (-h r)) volume u t :=
    (hGc.add ((continuous_id.sub continuous_const).smul hh.neg)).intervalIntegrable _ _
  have hfund := integral_eq_sub_of_hasDerivAt hΦ hint
  have hGt : G t = 0 := by simp [hG]
  rw [hGt, smul_zero, sub_self, zero_smul, sub_zero] at hfund
  rw [intervalIntegral.integral_add (f := G) (g := fun y => (y - u) • -h y)
    (hGc.intervalIntegrable _ _)
    (((continuous_id.sub continuous_const).smul hh.neg).intervalIntegrable _ _)] at hfund
  simp only [smul_neg, intervalIntegral.integral_neg] at hfund
  have : ∫ r in u..t, G r = ∫ s in u..t, (s - u) • h s := by
    rw [← sub_eq_zero, ← hfund, sub_eq_add_neg]
  exact this

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- Re-basing the first variational identity at the terminal time `t`. -/
theorem rebase {DY K : ℝ → B →L[ℝ] B} (hK : Continuous K)
    (hDY : ∀ u, DY u = 1 + ∫ r in (0 : ℝ)..u, K r) {t : ℝ} {P : B →L[ℝ] B}
    (hP : (DY t).comp P = 1) (u : ℝ) :
    (DY u).comp P = 1 - ∫ r in u..t, (K r).comp P := by
  have hKi : ∀ a b : ℝ, IntervalIntegrable K volume a b := fun a b => hK.intervalIntegrable a b
  have hsplit : (∫ r in (0 : ℝ)..t, K r) = (∫ r in (0 : ℝ)..u, K r) + ∫ r in u..t, K r :=
    (intervalIntegral.integral_add_adjacent_intervals (hKi 0 u) (hKi u t)).symm
  have hDu : DY u = DY t - ∫ r in u..t, K r := by
    rw [hDY u, hDY t, hsplit]; abel
  have hcomm : (∫ r in u..t, K r).comp P = ∫ r in u..t, (K r).comp P := by
    have := ContinuousLinearMap.intervalIntegral_comp_comm
      ((ContinuousLinearMap.compL ℝ B B B).flip P) (hKi u t)
    simpa using this.symm
  rw [hDu, ContinuousLinearMap.sub_comp, hP, hcomm]

/-- Fixed pre- and post-composition commutes with interval integrals. -/
theorem comp_integral_comp {E1 E2 E3 E4 : Type*} [NormedAddCommGroup E1] [NormedSpace ℝ E1]
    [NormedAddCommGroup E2] [NormedSpace ℝ E2] [NormedAddCommGroup E3] [NormedSpace ℝ E3]
    [CompleteSpace E3] [NormedAddCommGroup E4] [NormedSpace ℝ E4] [CompleteSpace E4]
    (L : E3 →L[ℝ] E4) (R : E1 →L[ℝ] E2) {φ : ℝ → E2 →L[ℝ] E3} (hφ : Continuous φ) (a b : ℝ) :
    L.comp ((∫ r in a..b, φ r).comp R) = ∫ r in a..b, L.comp ((φ r).comp R) := by
  set T : (E2 →L[ℝ] E3) →L[ℝ] (E1 →L[ℝ] E4) :=
    (ContinuousLinearMap.compL ℝ E1 E3 E4 L).comp ((ContinuousLinearMap.compL ℝ E1 E2 E3).flip R)
  have hT : ∀ M, T M = L.comp (M.comp R) := fun M => rfl
  rw [← hT, ← T.intervalIntegral_comp_comm (hφ.intervalIntegrable a b)]
  simp only [hT]

variable {d : ℕ}

/-- The derivative of the kinetic field `(x, v) ↦ (v, κ F x)` at a point where `DF = N`. -/
@[expose] noncomputable def kinD (κ : ℝ) (N : Pos d →L[ℝ] Pos d) : Phase d →L[ℝ] Phase d :=
  (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)).comp (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)) +
    κ • (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)).comp
      (N.comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)))

theorem kinD_apply (κ : ℝ) (N : Pos d →L[ℝ] Pos d) (w : Phase d) :
    kinD κ N w = (w.2, κ • N w.1) := by
  simp [kinD]

/-- The `Q_u` identity in the form of `QREstimate.norm_Q_le`. -/
theorem Q_identity {κ t : ℝ} {N : ℝ → Pos d →L[ℝ] Pos d} {Gm : ℝ → Phase d →L[ℝ] Phase d}
    (hN : Continuous N) (hGc : Continuous Gm)
    (hG : ∀ u, Gm u = 1 - ∫ r in u..t, (kinD κ (N r)).comp (Gm r)) (u : ℝ) :
    (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp ((Gm u).comp
        (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) =
      -((t - u) • (1 : Pos d →L[ℝ] Pos d)) +
        κ • ∫ s in u..t, (s - u) • ((N s).comp
          ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp ((Gm s).comp
            (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))))) := by
  set fstL := ContinuousLinearMap.fst ℝ (Pos d) (Pos d)
  set sndL := ContinuousLinearMap.snd ℝ (Pos d) (Pos d)
  set inrL := ContinuousLinearMap.inr ℝ (Pos d) (Pos d)
  set Qf : ℝ → Pos d →L[ℝ] Pos d := fun s => fstL.comp ((Gm s).comp inrL) with hQf
  set Pf : ℝ → Pos d →L[ℝ] Pos d := fun s => sndL.comp ((Gm s).comp inrL) with hPf
  have hKc : Continuous (fun r => (kinD κ (N r)).comp (Gm r)) := by
    have : Continuous (fun r => kinD κ (N r)) := by
      unfold kinD
      exact continuous_const.add
        ((continuous_const.clm_comp (hN.clm_comp continuous_const)).const_smul κ)
    exact this.clm_comp hGc
  have hQc : Continuous Qf := continuous_const.clm_comp (hGc.clm_comp continuous_const)
  have hPc : Continuous Pf := continuous_const.clm_comp (hGc.clm_comp continuous_const)
  have hfstK : ∀ M, fstL.comp (kinD κ M) = sndL := fun M =>
    ContinuousLinearMap.ext fun w => by simp [fstL, sndL, kinD_apply]
  have hsndK : ∀ M, sndL.comp (kinD κ M) = κ • M.comp fstL := fun M =>
    ContinuousLinearMap.ext fun w => by simp [fstL, sndL, kinD_apply]
  have hfi : fstL.comp ((1 : Phase d →L[ℝ] Phase d).comp inrL) = 0 := by
    ext w; simp [fstL, inrL]
  have hsi : sndL.comp ((1 : Phase d →L[ℝ] Phase d).comp inrL) = 1 := by
    ext w; simp [sndL, inrL]
  -- the two block identities
  have hQ1 : ∀ u, Qf u = -∫ r in u..t, Pf r := by
    intro u
    have e : Qf u = fstL.comp (((1 : Phase d →L[ℝ] Phase d) -
        ∫ r in u..t, (kinD κ (N r)).comp (Gm r)).comp inrL) := by
      simp only [hQf]; rw [← hG u]
    rw [e, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, hfi,
      comp_integral_comp fstL inrL hKc, zero_sub]
    congr 2
    funext r
    simp only [hPf]
    rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc, hfstK,
      ContinuousLinearMap.comp_assoc]
  have hP1 : ∀ r, Pf r = 1 - κ • ∫ s in r..t, (N s).comp (Qf s) := by
    intro r
    have e : Pf r = sndL.comp (((1 : Phase d →L[ℝ] Phase d) -
        ∫ s in r..t, (kinD κ (N s)).comp (Gm s)).comp inrL) := by
      simp only [hPf]; rw [← hG r]
    rw [e, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, hsi,
      comp_integral_comp sndL inrL hKc, ← intervalIntegral.integral_smul]
    congr 2
    funext s
    simp only [hQf]
    rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc, hsndK]
    simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc]
  have hNQ : Continuous (fun s => (N s).comp (Qf s)) := hN.clm_comp hQc
  have htail : Continuous (fun r => ∫ s in r..t, (N s).comp (Qf s)) :=
    continuous_iff_continuousAt.2 fun r =>
      (intervalIntegral.integral_hasDerivAt_left (hNQ.intervalIntegrable _ _)
        hNQ.aestronglyMeasurable.stronglyMeasurableAtFilter hNQ.continuousAt).continuousAt
  have hPint : ∫ r in u..t, Pf r = ∫ r in u..t,
      ((1 : Pos d →L[ℝ] Pos d) - κ • ∫ s in r..t, (N s).comp (Qf s)) :=
    intervalIntegral.integral_congr fun r _ => hP1 r
  have key : -∫ r in u..t, Pf r = -((t - u) • (1 : Pos d →L[ℝ] Pos d)) +
      κ • ∫ s in u..t, (s - u) • ((N s).comp (Qf s)) := by
    rw [hPint, intervalIntegral.integral_sub (f := fun _ => (1 : Pos d →L[ℝ] Pos d))
      (g := fun r => κ • ∫ s in r..t, (N s).comp (Qf s)) (continuous_const.intervalIntegrable _ _)
      ((htail.const_smul κ).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_smul, integral_tail_swap hNQ u t]
    abel
  exact (hQ1 u).trans key

end KineticRiesz.Impl.LaneD.KinFlowQ
