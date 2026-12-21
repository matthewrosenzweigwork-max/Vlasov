module

public import KineticRiesz.Impl.LaneE.SingIBP

/-!
# X7g node GP.3, step (c4): symmetrisation of the pair derivative (source l.8779-8781)

For an even differentiable kernel `k`, `∬ Dk(A z - A z')(B z - B z') w w = 2 ∬ Dk(A z - A z')(B z) w w`
(swap `z ↔ z'`; `Dk` is odd). Applied with `k = ψ_ε g_s` (even: the bump is radial, `g_s` depends on `|y|`).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneD.X7g

open Set MeasureTheory

variable {d : ℕ}

theorem cutKernel_even (ε s : ℝ) (y : Pos d) :
    LaneE.SingIBP.cutε ε (-y) • rieszPotential s (-y) = LaneE.SingIBP.cutε ε y • rieszPotential s y := by
  simp only [LaneE.SingIBP.cutε, smul_neg, ContDiffBump.neg, rieszPotential, norm_neg]

theorem fderiv_neg_of_even {k : Pos d → ℝ} (hk : ∀ y, k (-y) = k y) (hkd : Differentiable ℝ k)
    (y v : Pos d) : fderiv ℝ k (-y) v = -(fderiv ℝ k y v) := by
  have h : HasFDerivAt (fun x => k (-x)) ((fderiv ℝ k (-y)).comp (-ContinuousLinearMap.id ℝ (Pos d))) y :=
    (hkd (-y)).hasFDerivAt.comp y (hasFDerivAt_id y).neg
  have hfun : (fun x => k (-x)) = k := funext hk
  rw [hfun] at h
  rw [h.fderiv]
  simp

/-- **GP.3c4 (symmetrisation).** -/
theorem pair_sym {k : Pos d → ℝ} (hk : ∀ y, k (-y) = k y) (hkd : Differentiable ℝ k)
    {A B : Phase d → Pos d} {w : Phase d → ℝ}
    (hint : Integrable fun q : Phase d × Phase d =>
      fderiv ℝ k (A q.1 - A q.2) (B q.1) * (w q.1 * w q.2)) :
    ∫ q : Phase d × Phase d, fderiv ℝ k (A q.1 - A q.2) (B q.1 - B q.2) * (w q.1 * w q.2) =
      2 * ∫ q : Phase d × Phase d, fderiv ℝ k (A q.1 - A q.2) (B q.1) * (w q.1 * w q.2) := by
  set F : Phase d × Phase d → ℝ := fun q => fderiv ℝ k (A q.1 - A q.2) (B q.1) * (w q.1 * w q.2) with hF
  have hswap : ∀ q : Phase d × Phase d,
      fderiv ℝ k (A q.1 - A q.2) (B q.2) * (w q.1 * w q.2) = -F q.swap := fun q => by
    simp only [hF, Prod.fst_swap, Prod.snd_swap]
    rw [show A q.2 - A q.1 = -(A q.1 - A q.2) by abel, fderiv_neg_of_even hk hkd]
    ring
  have hint2 : Integrable fun q : Phase d × Phase d => fderiv ℝ k (A q.1 - A q.2) (B q.2) * (w q.1 * w q.2) := by
    simp_rw [hswap]
    refine Integrable.neg ?_
    have := hint.swap
    rwa [← Measure.volume_eq_prod] at this
  have hsplit : ∀ q : Phase d × Phase d,
      fderiv ℝ k (A q.1 - A q.2) (B q.1 - B q.2) * (w q.1 * w q.2) =
        F q - fderiv ℝ k (A q.1 - A q.2) (B q.2) * (w q.1 * w q.2) := fun q => by
    simp only [hF, map_sub]; ring
  simp_rw [hsplit]
  rw [integral_sub hint hint2]
  simp_rw [hswap]
  rw [integral_neg]
  have hs : ∫ q : Phase d × Phase d, F q.swap = ∫ q : Phase d × Phase d, F q := by
    rw [Measure.volume_eq_prod]
    exact integral_prod_swap F
  rw [hs]
  ring

end KineticRiesz.Impl.LaneD.X7g
