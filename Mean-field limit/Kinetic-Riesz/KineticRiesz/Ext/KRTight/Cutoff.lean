module
public import KineticRiesz.Ext.KRTight.Schwartz
public import KineticRiesz.Ext.KRTight.PairContinuity
public import KineticRiesz.Ext.KRTag.Observe
public import KineticRiesz.Ext.KRTag.Star

/-! The frozen cutoff family defines a continuous map of a label and a field path.
For each fixed label it is real linear in the field path. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology SchwartzMap
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct KineticRiesz.Pro.Tagged
variable {d m : ℕ} {q : ℝ} {T : ℝ≥0}
  {ψ : Phase d → ℝ} {K : Pos d → Pos d} {χ : Pos d → ℝ}
  {Kl : ℕ → Pos d → Pos d} {φ : ℕ → ℝ → Pos d → Fin d → 𝓢(PhaseE d, ℂ)}


variable {Zf : (Icc (0:ℝ) T) → (Icc (0:ℝ) T) → Phase d → Phase d}
variable (hc : Continuous fun p : (Icc (0:ℝ) T) × (Icc (0:ℝ) T) × Phase d => Zf p.1 p.2.1 p.2.2)
  (hψ : IsPhaseCutoff ψ) (hl : IsSmoothTruncation K χ Kl) (hφ : IsTestFamily ψ Kl φ)
  (n : ℕ) {R : ℝ} (hR : 0 < R)

def taggedCutForce (hc : Continuous fun p : (Icc (0:ℝ) T) × (Icc (0:ℝ) T) × Phase d => Zf p.1 p.2.1 p.2.2)
    (hψ : IsPhaseCutoff ψ) (hl : IsSmoothTruncation K χ Kl) (hφ : IsTestFamily ψ Kl φ)
    (n : ℕ) {R : ℝ} (hR : 0 < R) : C(Phase d × C(Icc (0:ℝ) T, Hq d q), C((Icc (0:ℝ) T),Pos d)) :=
  ContinuousMap.curry ⟨fun p => WithLp.toLp 2 fun c =>
    KineticRiesz.Fluct.pairing ((p.1.2 p.2 : Hq d q) : 𝓢'(PhaseE d,ℂ))
      (φ n R (Zf p.2 ⟨0, le_rfl, T.2⟩ p.1.1).1 c), by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun c => ?_)
    have he : Continuous (fun p : (Phase d × C(Icc (0:ℝ) T, Hq d q)) × (Icc (0:ℝ) T) => p.1.2 p.2) := by fun_prop
    have hz : Continuous (fun p : (Phase d × C(Icc (0:ℝ) T, Hq d q)) × (Icc (0:ℝ) T) => Zf p.2 ⟨0,le_rfl,T.2⟩ p.1.1) :=
      hc.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_fst.fst))
    exact (tag_pairing_continuous d q).comp
      (he.prodMk ((tag_test_continuous hψ hl hφ n hR c).comp hz.fst))⟩

include hc hψ hl hφ hR in
theorem tag_cutoff_integrable (z : Phase d) (ζ : C(Icc (0:ℝ) T, Hq d q)) :
    IntervalIntegrable (fun u => (WithLp.toLp 2 (fun c =>
      KineticRiesz.Fluct.pairing ((ζ (clampT T u) : Hq d q) : 𝓢'(PhaseE d, ℂ))
        (φ n R (Zf (clampT T u) ⟨0, le_rfl, T.2⟩ z).1 c)) : Pos d)) volume 0 T :=
  (((taggedCutForce hc hψ hl hφ n hR) (z,ζ)).continuous.comp
    (show Continuous (clampT T) from continuous_projIcc (h := T.2))).intervalIntegrable _ _

def taggedImpulse (hc : Continuous fun p : (Icc (0:ℝ) T) × (Icc (0:ℝ) T) × Phase d => Zf p.1 p.2.1 p.2.2)
    (hψ : IsPhaseCutoff ψ) (hl : IsSmoothTruncation K χ Kl) (hφ : IsTestFamily ψ Kl φ)
    (n : ℕ) {R : ℝ} (hR : 0 < R) (tν : Fin m → ℝ) : C(Phase d × C(Icc (0:ℝ) T, Hq d q), VelSpace d T m) :=
  ⟨fun p => velRecord tν (impulsePrimL d m T (velRecord tν (taggedCutForce hc hψ hl hφ n hR p))),
    (velRecord_cont tν).comp ((impulsePrimL d m T).continuous.comp
      ((velRecord_cont tν).comp (taggedCutForce hc hψ hl hφ n hR).continuous))⟩

def taggedCutForceL (hc : Continuous fun p : (Icc (0:ℝ) T) × (Icc (0:ℝ) T) × Phase d => Zf p.1 p.2.1 p.2.2)
    (hψ : IsPhaseCutoff ψ) (hl : IsSmoothTruncation K χ Kl) (hφ : IsTestFamily ψ Kl φ)
    (n : ℕ) {R : ℝ} (hR : 0 < R) (z : Phase d) : C(Icc (0:ℝ) T, Hq d q) →L[ℝ] C((Icc (0:ℝ) T),Pos d) where
  toFun ζ := taggedCutForce hc hψ hl hφ n hR (z,ζ)
  map_add' ζ η := by
    ext t c
    let L := Complex.reCLM.comp ((test q (φ n R (Zf t ⟨0, le_rfl, T.2⟩ z).1 c)).restrictScalars ℝ)
    exact L.map_add (ζ t) (η t)
  map_smul' a ζ := by
    ext t c
    let L := Complex.reCLM.comp ((test q (φ n R (Zf t ⟨0, le_rfl, T.2⟩ z).1 c)).restrictScalars ℝ)
    exact L.map_smul a (ζ t)
  cont := (taggedCutForce hc hψ hl hφ n hR).continuous.comp (continuous_const.prodMk continuous_id)

def taggedImpulseL (hc : Continuous fun p : (Icc (0:ℝ) T) × (Icc (0:ℝ) T) × Phase d => Zf p.1 p.2.1 p.2.2)
    (hψ : IsPhaseCutoff ψ) (hl : IsSmoothTruncation K χ Kl) (hφ : IsTestFamily ψ Kl φ)
    (n : ℕ) {R : ℝ} (hR : 0 < R) (tν : Fin m → ℝ) (z : Phase d) : C(Icc (0:ℝ) T, Hq d q) →L[ℝ] VelSpace d T m :=
  let V : C((Icc (0:ℝ) T),Pos d) →L[ℝ] VelSpace d T m := {
    toFun := velRecord tν
    map_add' := velRecord_add tν
    map_smul' := velRecord_smul tν
    cont := velRecord_cont tν }
  V ∘L (impulsePrimL d m T) ∘L V ∘L taggedCutForceL hc hψ hl hφ n hR z

theorem taggedImpulseL_apply (tν : Fin m → ℝ) (z : Phase d) (ζ : C(Icc (0:ℝ) T, Hq d q)) :
    taggedImpulseL hc hψ hl hφ n hR tν z ζ =
      taggedImpulse hc hψ hl hφ n hR tν (z,ζ) := rfl

#print axioms taggedImpulseL_apply

include hc hψ hl hφ hR in
theorem taggedImpulse_star (tν : Fin m → ℝ) (htν : ∀ ν, tν ν ∈ (Icc (0:ℝ) T))
    (z : Phase d) (ζ : C(Icc (0:ℝ) T, Hq d q)) (W : VelSpace d T m) :
    let V := taggedImpulse hc hψ hl hφ n hR tν (z,ζ)
    let Y := fun t => ∫ u in (0:ℝ)..t, (WithLp.toLp 2 (fun c =>
      KineticRiesz.Fluct.pairing ((ζ (clampT T u) : Hq d q) : 𝓢'(PhaseE d, ℂ))
        (φ n R (Zf (clampT T u) ⟨0, le_rfl, T.2⟩ z).1 c)) : Pos d)
    ‖V-W‖ₑ ≤ starDist tν Y W ∧ starDist tν Y W ≤ (m+1:ℝ≥0∞) * ‖V-W‖ₑ := by
  intro V Y
  let F := taggedCutForce hc hψ hl hφ n hR (z,ζ)
  let v := impulsePrimL d m T (velRecord tν F)
  have he (t : ℝ) (ht : t ∈ (Icc (0:ℝ) T)) : v (clampT T t) = Y t := by
    rw [show clampT T t = ⟨t,ht⟩ from projIcc_of_mem T.2 ht]
    exact intervalIntegral.integral_congr_ae_restrict
      ((velRecord_ae tν F).filter_mono (ae_mono (short_mono ⟨t,ht⟩)))
  apply starDist_bounds
  · filter_upwards [velRecord_ae tν v,ae_restrict_mem measurableSet_Icc] with t ht ht'
    exact ht.trans (he t ht')
  · exact fun ν => (he (tν ν) (htν ν)).symm

#print axioms tag_cutoff_integrable
#print axioms taggedImpulse_star
end KineticRiesz.Pro.Fluct
