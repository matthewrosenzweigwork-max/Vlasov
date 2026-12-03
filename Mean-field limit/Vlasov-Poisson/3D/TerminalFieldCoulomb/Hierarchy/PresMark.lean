import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarkedGen
import TerminalFieldCoulomb.Prescribed.PresMoments

/-!
# Prescribed marks on `Phase1` (`cmp_marked_eq`, A35(i))

The prescribed backward equation (`pres_backward_equation`, the corresponding source passage) is stated on the frozen
carrier `Phase = WithLp 2 (Space × Space)`, while the hierarchy uses `Phase1 = Space × Space`.
`toPhaseL : Phase1 →L[ℝ] Phase` is the identity map between the two carriers.  For
`u : ℝ → Phase → ℝ` with the first and second phase derivatives `Du, D2u` continuous on
`[0, t] × Phase` and the backward equation on `(0, t)`, the mark
`phaseMark c u s z = c · u(s, toPhaseL z)` is `C^{1,2}` on `[0, t]` (`HRS.IsC12On`, including
the one-sided time derivatives at `s = 0, t`, obtained from the continuity of the right-hand
side) and solves `IsBackwardSol t ν E` (`phaseMark_isC12On_backward`).  No time shift is needed:
the prescribed equation already lives on `s ∈ (0, t)`, and the horizon is taken to be `T = t`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology
open TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Prescribed

/-- `Phase1 = Space × Space → Phase`, `(y, u) ↦ phase y u`. -/
noncomputable def toPhaseL : Phase1 →L[ℝ] Phase :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Space Space).symm.toContinuousLinearMap

theorem toPhaseL_apply (z : Phase1) : toPhaseL z = phase z.1 z.2 := rfl

/-- The mark `c · u(s, ·)` on `Phase1`. -/
noncomputable def phaseMark (c : ℝ) (u : ℝ → Phase → ℝ) (s : ℝ) (z : Phase1) : ℝ :=
  c * u s (toPhaseL z)

/-- `L ↦ c · L ∘ toPhaseL`. -/
noncomputable def pullL (c : ℝ) : (Phase →L[ℝ] ℝ) →L[ℝ] (Phase1 →L[ℝ] ℝ) :=
  c • (ContinuousLinearMap.compL ℝ Phase1 Phase ℝ).flip toPhaseL

theorem pullL_apply (c : ℝ) (L : Phase →L[ℝ] ℝ) (z : Phase1) :
    pullL c L z = c * L (toPhaseL z) := rfl

/-- `M ↦ pullL c ∘ M ∘ toPhaseL`. -/
noncomputable def pullL2 (c : ℝ) :
    (Phase →L[ℝ] Phase →L[ℝ] ℝ) →L[ℝ] (Phase1 →L[ℝ] Phase1 →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ Phase1 (Phase →L[ℝ] ℝ) (Phase1 →L[ℝ] ℝ) (pullL c)).comp
    ((ContinuousLinearMap.compL ℝ Phase1 Phase (Phase →L[ℝ] ℝ)).flip toPhaseL)

theorem pullL2_apply (c : ℝ) (M : Phase →L[ℝ] Phase →L[ℝ] ℝ) (z z' : Phase1) :
    pullL2 c M z z' = c * M (toPhaseL z) (toPhaseL z') := rfl

/-- Closed-interval time derivative from the interior one and continuity. -/
theorem hasDerivWithinAt_Icc_of_interior {f g : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : ContinuousOn f (Icc 0 t)) (hg : ContinuousOn g (Icc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt f (g s) s) :
    ∀ s ∈ Icc 0 t, HasDerivWithinAt f (g s) (Icc 0 t) s := by
  have hdiff : DifferentiableOn ℝ f (Ioo 0 t) := fun x hx =>
    (hd x hx).differentiableAt.differentiableWithinAt
  have heq : ∀ x ∈ Ioo 0 t, deriv f x = g x := fun x hx => (hd x hx).deriv
  intro s hs
  rcases hs.1.eq_or_lt with h0 | h0
  · subst h0
    have hlim : Tendsto (deriv f) (𝓝[>] 0) (𝓝 (g 0)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT ht]
      exact (((hg 0 ⟨le_rfl, ht.le⟩).mono Ioo_subset_Icc_self).tendsto).congr'
        (eventually_nhdsWithin_of_forall fun x hx => (heq x hx).symm)
    exact (hasDerivWithinAt_Ici_of_tendsto_deriv hdiff
      ((hf 0 ⟨le_rfl, ht.le⟩).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsGT ht) hlim).mono
      Icc_subset_Ici_self
  rcases hs.2.eq_or_lt with h1 | h1
  · subst h1
    have hlim : Tendsto (deriv f) (𝓝[<] s) (𝓝 (g s)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT h0]
      exact (((hg s ⟨h0.le, le_rfl⟩).mono Ioo_subset_Icc_self).tendsto).congr'
        (eventually_nhdsWithin_of_forall fun x hx => (heq x hx).symm)
    exact (hasDerivWithinAt_Iic_of_tendsto_deriv hdiff
      ((hf s ⟨h0.le, le_rfl⟩).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsLT h0) hlim).mono
      Icc_subset_Iic_self
  · exact (hd s ⟨h0, h1⟩).hasDerivWithinAt

variable {u : ℝ → Phase → ℝ} {Du : ℝ → Phase → Phase →L[ℝ] ℝ}
  {D2u : ℝ → Phase → Phase →L[ℝ] (Phase →L[ℝ] ℝ)} {E : ℝ → Space → Space} {ν t : ℝ}

/-- **Transfer of the prescribed backward equation to `Phase1`** (A35(i)). -/
theorem phaseMark_isC12On_backward (ht : 0 < t) (hE : Continuous (uncurry E))
    (hu : Continuous fun p : ℝ × Phase => u p.1 p.2)
    (hDu : ContinuousOn (uncurry Du) (Icc 0 t ×ˢ univ))
    (hD2u : ContinuousOn (uncurry D2u) (Icc 0 t ×ˢ univ))
    (hd : ∀ s ∈ Icc 0 t, ∀ z, HasFDerivAt (u s) (Du s z) z ∧ HasFDerivAt (Du s) (D2u s z) z)
    (hb : ∀ s ∈ Ioo 0 t, ∀ z : Phase, HasDerivAt (fun r => u r z)
      (-(Du s z (phase z.vel (E s z.pos)) + ν * ∑ i, D2u s z (velE i) (velE i))) s) (c : ℝ) :
    HRS.IsC12On t univ (phaseMark c u) ∧ IsBackwardSol t ν E (phaseMark c u) ∧
      ∀ s ∈ Icc 0 t, ∀ z, fderiv ℝ (phaseMark c u s) z = pullL c (Du s (toPhaseL z)) ∧
        fderiv ℝ (fderiv ℝ (phaseMark c u s)) z = pullL2 c (D2u s (toPhaseL z)) := by
  have h1 : ∀ s ∈ Icc 0 t, ∀ z, HasFDerivAt (phaseMark c u s) (pullL c (Du s (toPhaseL z))) z :=
    fun s hs z => (((hd s hs (toPhaseL z)).1.comp z toPhaseL.hasFDerivAt).const_mul c).congr_fderiv
      (ContinuousLinearMap.ext fun y => rfl)
  have hF1 : ∀ s ∈ Icc 0 t, fderiv ℝ (phaseMark c u s) = fun z => pullL c (Du s (toPhaseL z)) :=
    fun s hs => funext fun z => (h1 s hs z).fderiv
  have h2 : ∀ s ∈ Icc 0 t, ∀ z, HasFDerivAt (fun z => pullL c (Du s (toPhaseL z)))
      (pullL2 c (D2u s (toPhaseL z))) z :=
    fun s hs z => ((pullL c).hasFDerivAt.comp z
      (((hd s hs (toPhaseL z)).2).comp z toPhaseL.hasFDerivAt)).congr_fderiv
      (ContinuousLinearMap.ext fun y => ContinuousLinearMap.ext fun y' => rfl)
  have hF2 : ∀ s ∈ Icc 0 t, ∀ z,
      fderiv ℝ (fderiv ℝ (phaseMark c u s)) z = pullL2 c (D2u s (toPhaseL z)) :=
    fun s hs z => by rw [hF1 s hs]; exact (h2 s hs z).fderiv
  set S : Set (ℝ × Phase1) := Icc 0 t ×ˢ univ
  have hFc : Continuous fun p : ℝ × Phase1 => (p.1, toPhaseL p.2) :=
    continuous_fst.prodMk (toPhaseL.continuous.comp continuous_snd)
  have hFm : MapsTo (fun p : ℝ × Phase1 => (p.1, toPhaseL p.2)) S (Icc 0 t ×ˢ univ) :=
    fun p hp => ⟨hp.1, mem_univ _⟩
  have hDu' : ContinuousOn (fun p : ℝ × Phase1 => Du p.1 (toPhaseL p.2)) S :=
    hDu.comp hFc.continuousOn hFm
  have hD2u' : ContinuousOn (fun p : ℝ × Phase1 => D2u p.1 (toPhaseL p.2)) S :=
    hD2u.comp hFc.continuousOn hFm
  set g : ℝ → Phase → ℝ := fun s z =>
    -(Du s z (phase z.vel (E s z.pos)) + ν * ∑ i, D2u s z (velE i) (velE i)) with hg
  have hgc : ContinuousOn (fun p : ℝ × Phase1 => c * g p.1 (toPhaseL p.2)) S := by
    refine continuousOn_const.mul (ContinuousOn.neg (ContinuousOn.add ?_ ?_))
    · refine hDu'.clm_apply (Continuous.continuousOn ?_)
      exact (toPhaseL.continuous.comp ((continuous_snd.comp continuous_snd).prodMk
        (hE.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))))
    · refine continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => ?_)
      exact (hD2u'.clm_apply continuousOn_const).clm_apply continuousOn_const
  have hder : ∀ x : Phase1, ∀ s ∈ Icc 0 t, HasDerivWithinAt (fun r => phaseMark c u r x)
      (c * g s (toPhaseL x)) (Icc 0 t) s := fun x =>
    hasDerivWithinAt_Icc_of_interior ht
      ((continuous_const.mul (hu.comp (continuous_id.prodMk continuous_const))).continuousOn)
      (hgc.comp (continuous_id.prodMk continuous_const).continuousOn
        fun r hr => ⟨hr, mem_univ _⟩)
      fun s hs => (hb s hs (toPhaseL x)).const_mul c
  have hdw : ∀ x : Phase1, ∀ s ∈ Icc 0 t,
      derivWithin (fun r => phaseMark c u r x) (Icc 0 t) s = c * g s (toPhaseL x) :=
    fun x s hs => (hder x s hs).derivWithin (uniqueDiffOn_Icc ht s hs)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, fun s hs z => ⟨(h1 s hs z).fderiv, hF2 s hs z⟩⟩
  · exact (continuous_const.mul (hu.comp hFc)).continuousOn
  · intro s hs x _; rw [(h1 s hs x).fderiv]; exact h1 s hs x
  · intro s hs x _; rw [hF1 s hs, (h2 s hs x).fderiv]; exact h2 s hs x
  · exact ((pullL c).continuous.comp_continuousOn hDu').congr fun p hp => (h1 p.1 hp.1 p.2).fderiv
  · exact ((pullL2 c).continuous.comp_continuousOn hD2u').congr fun p hp => hF2 p.1 hp.1 p.2
  · intro x _ s hs; rw [hdw x s hs]; exact hder x s hs
  · exact hgc.congr fun p hp => hdw p.2 p.1 hp.1
  · intro s hs z
    have hs' : s ∈ Icc 0 t := Ioo_subset_Icc_self hs
    rw [(h1 s hs' z).fderiv, hF2 s hs' z, pullL_apply]
    simp only [pullL2_apply]
    refine ((hb s hs (toPhaseL z)).const_mul c).congr_deriv ?_
    show c * -(Du s (toPhaseL z) (phase (toPhaseL z).vel (E s (toPhaseL z).pos)) +
      ν * ∑ i, D2u s (toPhaseL z) (velE i) (velE i)) =
      -(c * Du s (toPhaseL z) (phase (toPhaseL z).vel (E s (toPhaseL z).pos)) +
        ν * ∑ i, c * D2u s (toPhaseL z) (velE i) (velE i))
    rw [← Finset.mul_sum]
    ring

end TerminalFieldCoulomb.Hierarchy
