module

public import KineticRiesz.Impl.LaneD.SpatialDecay
public import KineticRiesz.Impl.LaneD.JointCont

/-!
# lem:local, node L2 (§13 (c4a)): spatial derivatives of a velocity integral (lane D)

Source: proof of lem:local, l.9672 ("project onto pure spatial derivatives and integrate in terminal velocity").

`iteratedFDeriv_vint_apply`: `D^k(∫ Φ(·, v) dv)(x)[e⃗] = ∫ D^kΦ(x, v)[inl ∘ e⃗] dv` for a uniformly decaying family Φ.
Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set

namespace KineticRiesz.Impl.LaneD.ProjDeriv

open KineticRiesz KineticRiesz.Impl.LaneD.SpatialDecay KineticRiesz.Impl.LaneD.JointCont

variable {d : ℕ} {ι : Type}

/-- Moving the last direction inside: `snoc (inl ∘ init e) (inl (e last)) = inl ∘ e`. -/
theorem snoc_inl {k : ℕ} (e : Fin (k + 1) → Pos d) :
    (Fin.snoc (fun j => (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)) (Fin.init e j))
      ((ContinuousLinearMap.inl ℝ (Pos d) (Pos d)) (e (Fin.last k))) : Fin (k + 1) → Phase d) =
      fun j => ContinuousLinearMap.inl ℝ (Pos d) (Pos d) (e j) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp
  · simp [Fin.init]

theorem iteratedFDeriv_vint_apply {N : ℝ} (hN : 0 ≤ N) (k : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {Φ : ι → Phase d → F}, PhaseDecay N Φ → ∀ i (x : Pos d) (e : Fin k → Pos d),
      iteratedFDeriv ℝ k (vint (Φ i)) x e =
        vint (fun z => iteratedFDeriv ℝ k (Φ i) z
          (fun j => ContinuousLinearMap.inl ℝ (Pos d) (Pos d) (e j))) x := by
  induction k with
  | zero =>
    intro F _ _ _ Φ h i x e
    simp only [iteratedFDeriv_zero_apply]
  | succ k ih =>
    intro F _ _ _ Φ h i x e
    rw [iteratedFDeriv_succ_apply_right, fderiv_vint hN h i, ih h.dx i x (Fin.init e)]
    -- integrability of the CLM-valued section
    have hint : Integrable (fun v => iteratedFDeriv ℝ k (dx (Φ i)) (x, v)
        (fun j => ContinuousLinearMap.inl ℝ (Pos d) (Pos d) (Fin.init e j))) := by
      obtain ⟨C, hC⟩ := h.dx.2 k
      set A := ∏ j, ‖ContinuousLinearMap.inl ℝ (Pos d) (Pos d) (Fin.init e j)‖
      refine (integrable_vweight.const_mul (C * (1 + ‖x‖) ^ (-N) * A)).mono'
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Phase d) (Pos d →L[ℝ] F)
          (fun j => ContinuousLinearMap.inl ℝ (Pos d) (Pos d) (Fin.init e j))).continuous.comp
          (((h.dx.1 i).continuous_iteratedFDeriv (le_top_nat k)).comp
            (Continuous.prodMk_right x))).aestronglyMeasurable
        (ae_of_all _ fun v => ?_)
      refine ((iteratedFDeriv ℝ k (dx (Φ i)) (x, v)).le_opNorm _).trans ?_
      have := hC i (x, v)
      simp only at this
      have hA : 0 ≤ A := Finset.prod_nonneg fun j _ => norm_nonneg _
      calc ‖iteratedFDeriv ℝ k (dx (Φ i)) (x, v)‖ * A
          ≤ C * ((1 + ‖x‖) ^ (-N) * (1 + ‖v‖) ^ (-((d : ℝ) + 1))) * A :=
            mul_le_mul_of_nonneg_right this hA
        _ = C * (1 + ‖x‖) ^ (-N) * A * (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := by ring
    unfold vint
    beta_reduce
    rw [ContinuousLinearMap.integral_apply hint]
    congr 1
    funext v
    -- pointwise: `D^k(dx Φ) z (inl ∘ init e) (e last) = D^{k+1} Φ z (inl ∘ e)`
    have hfd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ (Φ i)) :=
      (h.1 i).fderiv_right le_rfl
    have hdx : dx (Φ i) = (inlL (d := d) (F := F)) ∘ fderiv ℝ (Φ i) := rfl
    have hc := (inlL (d := d) (F := F)).iteratedFDeriv_comp_left (hfd.contDiffAt (x := (x, v)))
      (le_top_nat k)
    rw [hdx]
    refine (congrArg (fun T => T (fun j => ContinuousLinearMap.inl ℝ (Pos d) (Pos d) (Fin.init e j))
      (e (Fin.last k))) hc).trans ?_
    change iteratedFDeriv ℝ k (fderiv ℝ (Φ i)) (x, v)
        (fun j => ContinuousLinearMap.inl ℝ (Pos d) (Pos d) (Fin.init e j))
        (ContinuousLinearMap.inl ℝ (Pos d) (Pos d) (e (Fin.last k))) = _
    rw [← snoc_inl e, iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]

end KineticRiesz.Impl.LaneD.ProjDeriv
