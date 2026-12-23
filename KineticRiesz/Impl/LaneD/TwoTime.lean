module

public import KineticRiesz.Impl.LaneD.KinFlowQ
public import KineticRiesz.Impl.LaneD.JointCont
public import Mathlib.Analysis.Normed.Ring.Units

/-!
# lem:local, node L2f: two-time flows and their propagator (lane D)

Source: proof of lem:local, l.9636-9672 (`Z_{u,t}` is the phase at `u` with terminal phase `z` at `t`;
`U(t,u)` is the propagator along `Z_{r,t}`). With L1a's flow `Y` and inverse `Yi`, `Z_{u,t} = Y u ∘ Yi t`.

Hypotheses in the shape of L1a (`flow_smooth`, with A1's first variational identity) and of
`IsSmoothBddField` (`JC H`):

* `fderiv_twoTime`: `D(Y u ∘ Yi r) w = 1 - ∫_u^r DH_s(Y s (Yi r w)) ∘ D(Y s ∘ Yi r) w ds`;
* `propagator_eq`: `P u r = D(Y u ∘ Yi r)(Y r (Yi t z))` satisfies `P u r = 1 - ∫_u^r A_s ∘ P s r ds` with
  `A_s = DH_s(Y s (Yi t z))`, the hypothesis of `Duhamel.duhamel`;
* `continuous_propagator`: `(u, r) ↦ P u r` is jointly continuous.

Proof-internal helpers; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Topology Function

namespace KineticRiesz.Impl.LaneD.TwoTime

open KineticRiesz.Impl.LaneD.KinFlowQ KineticRiesz.Impl.LaneD.JointCont

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  {H Y Yi : ℝ → B → B}

omit [CompleteSpace B] in
/-- Derivative of `Yi r` at `Y r p` composed with `D(Y r) p`, both ways. -/
theorem fderiv_inv_comp (hinv : ∀ t, LeftInverse (Yi t) (Y t) ∧ RightInverse (Yi t) (Y t))
    (hYs : ∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Y t) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Yi t))
    (r : ℝ) (p : B) :
    (fderiv ℝ (Y r) p).comp (fderiv ℝ (Yi r) (Y r p)) = 1 ∧
      (fderiv ℝ (Yi r) (Y r p)).comp (fderiv ℝ (Y r) p) = 1 := by
  have hY := (hYs r).1.differentiable (by simp)
  have hYi := (hYs r).2.differentiable (by simp)
  have e1 : Y r ∘ Yi r = id := funext fun w => (hinv r).2 w
  have e2 : Yi r ∘ Y r = id := funext fun w => (hinv r).1 w
  constructor
  · have h := fderiv_comp (Y r p) (hY (Yi r (Y r p))) (hYi (Y r p))
    rw [e1, fderiv_id, (hinv r).1 p] at h
    exact h.symm
  · have h := fderiv_comp p (hYi (Y r p)) (hY p)
    rw [e2, fderiv_id] at h
    exact h.symm

/-- Two-time variational identity. -/
theorem fderiv_twoTime (hH : JC H) (hY : JC Y)
    (hinv : ∀ t, LeftInverse (Yi t) (Y t) ∧ RightInverse (Yi t) (Y t))
    (hYs : ∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Y t) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Yi t))
    (hDY : ∀ t z, fderiv ℝ (Y t) z = ContinuousLinearMap.id ℝ B +
      ∫ u in (0 : ℝ)..t, (fderiv ℝ (H u) (Y u z)).comp (fderiv ℝ (Y u) z))
    (u r : ℝ) (w : B) :
    fderiv ℝ (Y u ∘ Yi r) w =
      1 - ∫ s in u..r, (fderiv ℝ (H s) (Y s (Yi r w))).comp (fderiv ℝ (Y s ∘ Yi r) w) := by
  set p := Yi r w with hp
  have hYd : ∀ s, Differentiable ℝ (Y s) := fun s => (hYs s).1.differentiable (by simp)
  have hYid : Differentiable ℝ (Yi r) := (hYs r).2.differentiable (by simp)
  have hch : ∀ s, fderiv ℝ (Y s ∘ Yi r) w = (fderiv ℝ (Y s) p).comp (fderiv ℝ (Yi r) w) :=
    fun s => fderiv_comp w (hYd s p) (hYid w)
  set Q := fderiv ℝ (Yi r) w
  have hQ : (fderiv ℝ (Y r) p).comp Q = 1 := by
    have h := (fderiv_inv_comp hinv hYs r p).1
    rwa [hp, (hinv r).2 w] at h
  have hK : Continuous (fun s => (fderiv ℝ (H s) (Y s p)).comp (fderiv ℝ (Y s) p)) := by
    have h1 : Continuous (fun s => fderiv ℝ (H s) (Y s p)) :=
      hH.fderiv.continuous.comp (continuous_id.prodMk
        (hY.continuous.comp (continuous_id.prodMk continuous_const)))
    have h2 : Continuous (fun s => fderiv ℝ (Y s) p) :=
      hY.fderiv.continuous.comp (continuous_id.prodMk continuous_const)
    exact h1.clm_comp h2
  have hDY' : ∀ s, fderiv ℝ (Y s) p =
      1 + ∫ x in (0 : ℝ)..s, (fderiv ℝ (H x) (Y x p)).comp (fderiv ℝ (Y x) p) := fun s => by
    rw [hDY s p, ContinuousLinearMap.one_def]
  have hre := rebase hK hDY' hQ u
  rw [hch u, hre]
  congr 2
  funext s
  rw [hch s, ContinuousLinearMap.comp_assoc]

/-- The propagator identity along the backward characteristic through `(t, z)`. -/
theorem propagator_eq (hH : JC H) (hY : JC Y)
    (hinv : ∀ t, LeftInverse (Yi t) (Y t) ∧ RightInverse (Yi t) (Y t))
    (hYs : ∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Y t) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Yi t))
    (hDY : ∀ t z, fderiv ℝ (Y t) z = ContinuousLinearMap.id ℝ B +
      ∫ u in (0 : ℝ)..t, (fderiv ℝ (H u) (Y u z)).comp (fderiv ℝ (Y u) z))
    (t : ℝ) (z : B) (u r : ℝ) :
    fderiv ℝ (Y u ∘ Yi r) (Y r (Yi t z)) =
      1 - ∫ s in u..r, (fderiv ℝ (H s) (Y s (Yi t z))).comp
        (fderiv ℝ (Y s ∘ Yi r) (Y r (Yi t z))) := by
  rw [fderiv_twoTime hH hY hinv hYs hDY u r, (hinv r).1 (Yi t z)]

/-- Joint continuity of the propagator. -/
theorem continuous_propagator (hY : JC Y)
    (hinv : ∀ t, LeftInverse (Yi t) (Y t) ∧ RightInverse (Yi t) (Y t))
    (hYs : ∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Y t) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Yi t))
    (p : B) :
    Continuous (uncurry fun u r => fderiv ℝ (Y u ∘ Yi r) (Y r p)) := by
  have hDYc : Continuous (fun s => fderiv ℝ (Y s) p) :=
    hY.fderiv.continuous.comp (continuous_id.prodMk continuous_const)
  have hinvEq : ∀ r, fderiv ℝ (Yi r) (Y r p) = Ring.inverse (fderiv ℝ (Y r) p) := by
    intro r
    obtain ⟨h1, h2⟩ := fderiv_inv_comp hinv hYs r p
    let U : (B →L[ℝ] B)ˣ := ⟨fderiv ℝ (Y r) p, fderiv ℝ (Yi r) (Y r p),
      by rw [ContinuousLinearMap.mul_def]; exact h1, by rw [ContinuousLinearMap.mul_def]; exact h2⟩
    change _ = Ring.inverse (U : B →L[ℝ] B)
    rw [Ring.inverse_unit]
    rfl
  have hIc : Continuous (fun r => Ring.inverse (fderiv ℝ (Y r) p)) := by
    refine continuous_iff_continuousAt.2 fun r => ?_
    obtain ⟨h1, h2⟩ := fderiv_inv_comp hinv hYs r p
    let U : (B →L[ℝ] B)ˣ := ⟨fderiv ℝ (Y r) p, fderiv ℝ (Yi r) (Y r p),
      by rw [ContinuousLinearMap.mul_def]; exact h1, by rw [ContinuousLinearMap.mul_def]; exact h2⟩
    exact (NormedRing.inverse_continuousAt U).comp (f := fun r => fderiv ℝ (Y r) p)
      hDYc.continuousAt
  have he : (uncurry fun u r => fderiv ℝ (Y u ∘ Yi r) (Y r p)) =
      fun q : ℝ × ℝ => (fderiv ℝ (Y q.1) p).comp (Ring.inverse (fderiv ℝ (Y q.2) p)) := by
    funext q
    simp only [uncurry]
    rw [fderiv_comp (Y q.2 p) (((hYs q.1).1.differentiable (by simp)) _)
      (((hYs q.2).2.differentiable (by simp)) _), (hinv q.2).1 p, hinvEq q.2]
  rw [he]
  exact (hDYc.comp continuous_fst).clm_comp (hIc.comp continuous_snd)

end KineticRiesz.Impl.LaneD.TwoTime
