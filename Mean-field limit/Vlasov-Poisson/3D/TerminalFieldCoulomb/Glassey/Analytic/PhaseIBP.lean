import Mathlib
import TerminalFieldCoulomb.Frozen.Space
import TerminalFieldCoulomb.Frozen.Phase
import TerminalFieldCoulomb.Frozen.PhasePoint
import TerminalFieldCoulomb.Frozen.PhasePos
import TerminalFieldCoulomb.Frozen.PhaseVel
import TerminalFieldCoulomb.Glassey.Analytic.FieldC1
import TerminalFieldCoulomb.Glassey.Analytic.EnergyBounds

/-!
# Integration by parts on phase space `ℝ³ × ℝ³` (supporting estimate `g_energy`, (4.11) support)

For `g ∈ C¹_c(Phase)`, `ψ ∈ C¹(Phase)` and a continuous field `E : ℝ³ → ℝ³` we prove
`∫ ψ · dg(v, E(x)) = - ∫ g · dψ(v, E(x))`, i.e. the divergence-free vector field `(v, E(x))`
integrates by parts without boundary terms.  This is the justification (missing in the source)
of the "formal integration" in Glassey (4.11), (4.14).  The proof integrates by parts slice-wise
in `x` (direction `v`, fixed `v`) and in `v` (direction `E x`, fixed `x`); no regularity of `E`
beyond continuity is used.
-/

namespace TerminalFieldCoulomb.Glassey.Analytic

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open TerminalFieldCoulomb

local instance : ContinuousSMul ℝ Phase := IsBoundedSMul.continuousSMul

/-- Derivative of `v ↦ phase x v`. -/
noncomputable def phaseDv : Space →L[ℝ] Phase :=
  (phaseEquiv : (Space × Space) →L[ℝ] Phase).comp (ContinuousLinearMap.inr ℝ Space Space)

theorem phaseDx_apply (w : Space) : phaseDx w = phase w 0 := rfl

theorem phaseDv_apply (w : Space) : phaseDv w = phase 0 w := rfl

theorem hasFDerivAt_phase_snd (x v : Space) : HasFDerivAt (fun v => phase x v) phaseDv v :=
  (phaseEquiv : (Space × Space) →L[ℝ] Phase).hasFDerivAt.comp v
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) x v)

theorem phase_split (a b : Space) : phase a b = phase a 0 + phase 0 b := by
  simp [phase, ← WithLp.toLp_add]

theorem continuous_vel : Continuous (fun z : Phase => Phase.vel z) :=
  continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ Space Space).continuous

theorem continuous_pos : Continuous (fun z : Phase => Phase.pos z) :=
  continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ Space Space).continuous

@[simp] theorem vel_phase (x v : Space) : Phase.vel (phase x v) = v := rfl

@[simp] theorem pos_phase (x v : Space) : Phase.pos (phase x v) = x := rfl

theorem continuous_phase_of {a b : Phase → Space} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun z => phase (a z) (b z)) :=
  phaseEquiv.continuous.comp (ha.prodMk hb)

/-- Compact support of an `x`-slice. -/
theorem hasCompactSupport_slice_x {H : Phase → ℝ} (hH : HasCompactSupport H) (v : Space) :
    HasCompactSupport (fun x : Space => H (phase x v)) := by
  obtain ⟨R, hR⟩ := hH.isBounded.subset_closedBall (0 : Phase)
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Space) R) (fun x hx => ?_)
  by_contra hne
  have h1 : phase x v ∈ tsupport H := subset_tsupport _ hne
  have h2 := hR h1
  rw [mem_closedBall_zero_iff] at h2 hx
  exact hx (le_trans (norm_le_norm_phase_fst x v) h2)

/-- Compact support of a `v`-slice. -/
theorem hasCompactSupport_slice_v {H : Phase → ℝ} (hH : HasCompactSupport H) (x : Space) :
    HasCompactSupport (fun v : Space => H (phase x v)) := by
  obtain ⟨R, hR⟩ := hH.isBounded.subset_closedBall (0 : Phase)
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Space) R) (fun v hv => ?_)
  by_contra hne
  have h1 : phase x v ∈ tsupport H := subset_tsupport _ hne
  have h2 := hR h1
  rw [mem_closedBall_zero_iff] at h2 hv
  exact hv (le_trans (norm_le_norm_phase_snd x v) h2)

/-- `z ↦ dg_z(d z)` has compact support when `g` does. -/
theorem hasCompactSupport_apply_fderiv {g : Phase → ℝ} (hgc : HasCompactSupport g)
    (d : Phase → Phase) : HasCompactSupport (fun z => fderiv ℝ g z (d z)) := by
  refine HasCompactSupport.intro (hgc.fderiv (𝕜 := ℝ)).isCompact (fun z hz => ?_)
  rw [image_eq_zero_of_notMem_tsupport hz]; simp

theorem fderiv_phase_fst {f : Phase → ℝ} (hf : Differentiable ℝ f) (v x w : Space) :
    fderiv ℝ (fun x => f (phase x v)) x w = fderiv ℝ f (phase x v) (phase w 0) := by
  have h : HasFDerivAt (fun x => f (phase x v)) ((fderiv ℝ f (phase x v)).comp phaseDx) x :=
    (hf (phase x v)).hasFDerivAt.comp x (hasFDerivAt_phase_fst v x)
  rw [h.fderiv]; rfl

theorem fderiv_phase_snd {f : Phase → ℝ} (hf : Differentiable ℝ f) (x v w : Space) :
    fderiv ℝ (fun v => f (phase x v)) v w = fderiv ℝ f (phase x v) (phase 0 w) := by
  have h : HasFDerivAt (fun v => f (phase x v)) ((fderiv ℝ f (phase x v)).comp phaseDv) v :=
    (hf (phase x v)).hasFDerivAt.comp v (hasFDerivAt_phase_snd x v)
  rw [h.fderiv]; rfl

theorem differentiable_slice_x {f : Phase → ℝ} (hf : Differentiable ℝ f) (v : Space) :
    Differentiable ℝ (fun x : Space => f (phase x v)) :=
  fun x => ((hf (phase x v)).hasFDerivAt.comp x (hasFDerivAt_phase_fst v x)).differentiableAt

theorem differentiable_slice_v {f : Phase → ℝ} (hf : Differentiable ℝ f) (x : Space) :
    Differentiable ℝ (fun v : Space => f (phase x v)) :=
  fun v => ((hf (phase x v)).hasFDerivAt.comp v (hasFDerivAt_phase_snd x v)).differentiableAt

/-- Slice IBP in `x` in the constant direction `w`, at fixed `v`. -/
theorem ibp_phase_x {f g : Phase → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (w v : Space) :
    ∫ x : Space, f (phase x v) * fderiv ℝ g (phase x v) (phase w 0) =
      -∫ x : Space, fderiv ℝ f (phase x v) (phase w 0) * g (phase x v) := by
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hgd : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hf' : Continuous (fun z => fderiv ℝ f z (phase w 0)) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hg' : Continuous (fun z => fderiv ℝ g z (phase w 0)) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcx : Continuous (fun x : Space => phase x v) := continuous_phase_fst v
  have hgs : HasCompactSupport (fun x : Space => g (phase x v)) := hasCompactSupport_slice_x hgc v
  have hg's : HasCompactSupport (fun x : Space => fderiv ℝ g (phase x v) (phase w 0)) :=
    hasCompactSupport_slice_x (hasCompactSupport_apply_fderiv hgc (fun _ => phase w 0)) v
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Space))
    (f := fun x : Space => f (phase x v)) (g := fun x : Space => g (phase x v)) (v := w)
    ?_ ?_ ?_ (fun x _ => (differentiable_slice_x hfd v) x) (fun x _ => (differentiable_slice_x hgd v) x)
  · simp only [fderiv_phase_fst hfd, fderiv_phase_fst hgd] at key
    exact key
  · simp only [fderiv_phase_fst hfd]
    exact ((hf'.comp hcx).mul (hg.continuous.comp hcx)).integrable_of_hasCompactSupport
      (hgs.mul_left)
  · simp only [fderiv_phase_fst hgd]
    exact ((hf.continuous.comp hcx).mul (hg'.comp hcx)).integrable_of_hasCompactSupport
      (hg's.mul_left)
  · exact ((hf.continuous.comp hcx).mul (hg.continuous.comp hcx)).integrable_of_hasCompactSupport
      (hgs.mul_left)

/-- Slice IBP in `v` in the constant direction `w`, at fixed `x`. -/
theorem ibp_phase_v {f g : Phase → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (w x : Space) :
    ∫ v : Space, f (phase x v) * fderiv ℝ g (phase x v) (phase 0 w) =
      -∫ v : Space, fderiv ℝ f (phase x v) (phase 0 w) * g (phase x v) := by
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hgd : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hf' : Continuous (fun z => fderiv ℝ f z (phase 0 w)) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hg' : Continuous (fun z => fderiv ℝ g z (phase 0 w)) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcx : Continuous (fun v : Space => phase x v) := continuous_phase_snd x
  have hgs : HasCompactSupport (fun v : Space => g (phase x v)) := hasCompactSupport_slice_v hgc x
  have hg's : HasCompactSupport (fun v : Space => fderiv ℝ g (phase x v) (phase 0 w)) :=
    hasCompactSupport_slice_v (hasCompactSupport_apply_fderiv hgc (fun _ => phase 0 w)) x
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Space))
    (f := fun v : Space => f (phase x v)) (g := fun v : Space => g (phase x v)) (v := w)
    ?_ ?_ ?_ (fun v _ => (differentiable_slice_v hfd x) v) (fun v _ => (differentiable_slice_v hgd x) v)
  · simp only [fderiv_phase_snd hfd, fderiv_phase_snd hgd] at key
    exact key
  · simp only [fderiv_phase_snd hfd]
    exact ((hf'.comp hcx).mul (hg.continuous.comp hcx)).integrable_of_hasCompactSupport
      (hgs.mul_left)
  · simp only [fderiv_phase_snd hgd]
    exact ((hf.continuous.comp hcx).mul (hg'.comp hcx)).integrable_of_hasCompactSupport
      (hg's.mul_left)
  · exact ((hf.continuous.comp hcx).mul (hg.continuous.comp hcx)).integrable_of_hasCompactSupport
      (hgs.mul_left)

/-- Fubini for a continuous compactly supported function on phase space, both orders. -/
theorem integral_phase_swap {H : Phase → ℝ} (hH : Continuous H) (hc : HasCompactSupport H) :
    ∫ x : Space, ∫ v : Space, H (phase x v) = ∫ v : Space, ∫ x : Space, H (phase x v) := by
  have hint : Integrable H (volume : Measure Phase) := hH.integrable_of_hasCompactSupport (μ := volume) hc
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Space × Space)) :=
    WithLp.volume_preserving_toLp Space Space
  have hint' : Integrable (fun p : Space × Space => H (WithLp.toLp 2 p)) :=
    (hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Space × Space)).measurableEmbedding).mpr hint
  exact integral_integral_swap (f := fun x v => H (WithLp.toLp 2 (x, v)))
    (by rw [← Measure.volume_eq_prod]; exact hint')

/-- **IBP on phase space for the divergence-free field `(v, E(x))`.** -/
theorem phase_ibp {ψ g : Phase → ℝ} {E : Space → Space} (hψ : ContDiff ℝ 1 ψ)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (hE : Continuous E) :
    ∫ z : Phase, ψ z * fderiv ℝ g z (phase (Phase.vel z) (E (Phase.pos z))) =
      -∫ z : Phase, fderiv ℝ ψ z (phase (Phase.vel z) (E (Phase.pos z))) * g z := by
  have hψc := hψ.continuous
  have hgc' := hg.continuous
  have hψ' := hψ.continuous_fderiv one_ne_zero
  have hg' := hg.continuous_fderiv one_ne_zero
  have c1 : Continuous (fun z : Phase => phase (Phase.vel z) 0) :=
    continuous_phase_of continuous_vel continuous_const
  have c2 : Continuous (fun z : Phase => phase 0 (E (Phase.pos z))) :=
    continuous_phase_of continuous_const (hE.comp continuous_pos)
  -- the two pieces
  set A : Phase → ℝ := fun z => ψ z * fderiv ℝ g z (phase (Phase.vel z) 0) with hA
  set B : Phase → ℝ := fun z => ψ z * fderiv ℝ g z (phase 0 (E (Phase.pos z))) with hB
  set A' : Phase → ℝ := fun z => fderiv ℝ ψ z (phase (Phase.vel z) 0) * g z with hA'
  set B' : Phase → ℝ := fun z => fderiv ℝ ψ z (phase 0 (E (Phase.pos z))) * g z with hB'
  have hAc : Continuous A := hψc.mul (hg'.clm_apply c1)
  have hBc : Continuous B := hψc.mul (hg'.clm_apply c2)
  have hA'c : Continuous A' := (hψ'.clm_apply c1).mul hgc'
  have hB'c : Continuous B' := (hψ'.clm_apply c2).mul hgc'
  have hAs : HasCompactSupport A :=
    (hasCompactSupport_apply_fderiv hgc (fun z => phase (Phase.vel z) 0)).mul_left
  have hBs : HasCompactSupport B :=
    (hasCompactSupport_apply_fderiv hgc (fun z => phase 0 (E (Phase.pos z)))).mul_left
  have hA's : HasCompactSupport A' := hgc.mul_left
  have hB's : HasCompactSupport B' := hgc.mul_left
  have hint : ∀ {H : Phase → ℝ}, Continuous H → HasCompactSupport H → Integrable H :=
    fun hH hc => hH.integrable_of_hasCompactSupport (μ := volume) hc
  have eA : ∫ z, A z = -∫ z, A' z := by
    obtain ⟨-, -, e1⟩ := integral_phase_eq hAc hAs
    obtain ⟨-, -, e2⟩ := integral_phase_eq hA'c hA's
    rw [e1, e2, integral_phase_swap hAc hAs, integral_phase_swap hA'c hA's, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun v => ?_))
    simp only [hA, hA', vel_phase]
    exact ibp_phase_x hψ hg hgc v v
  have eB : ∫ z, B z = -∫ z, B' z := by
    obtain ⟨-, -, e1⟩ := integral_phase_eq hBc hBs
    obtain ⟨-, -, e2⟩ := integral_phase_eq hB'c hB's
    rw [e1, e2, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    simp only [hB, hB', pos_phase]
    exact ibp_phase_v hψ hg hgc (E x) x
  have l1 : ∫ z, ψ z * fderiv ℝ g z (phase (Phase.vel z) (E (Phase.pos z))) = (∫ z, A z) + ∫ z, B z := by
    rw [← integral_add (hint hAc hAs) (hint hBc hBs)]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
    simp only [hA, hB]
    rw [phase_split (Phase.vel z) (E (Phase.pos z)), map_add, mul_add]
  have l2 : ∫ z, fderiv ℝ ψ z (phase (Phase.vel z) (E (Phase.pos z))) * g z = (∫ z, A' z) + ∫ z, B' z := by
    rw [← integral_add (hint hA'c hA's) (hint hB'c hB's)]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
    simp only [hA', hB']
    rw [phase_split (Phase.vel z) (E (Phase.pos z)), map_add, add_mul]
  rw [l1, l2, eA, eB]; ring

end TerminalFieldCoulomb.Glassey.Analytic
