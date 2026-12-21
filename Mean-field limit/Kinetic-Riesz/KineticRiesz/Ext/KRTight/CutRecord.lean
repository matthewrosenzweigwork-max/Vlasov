module
public import KineticRiesz.Ext.KRTight.CutPair
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology SchwartzMap
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Pro.Fluct
variable {d m N : ℕ} {q : ℝ} {T : ℝ≥0}
  {ψ : Phase d → ℝ} {K : Pos d → Pos d} {χ : Pos d → ℝ}
  {Kl : ℕ → Pos d → Pos d} {φ : ℕ → ℝ → Pos d → Fin d → 𝓢(PhaseE d, ℂ)}
  {f : ℝ → Phase d → ℝ}

def impulseL (d : ℕ) (T : ℝ≥0) (tν : Fin m → ℝ) :
    C(Icc (0:ℝ) T,Pos d) →L[ℝ] VelSpace d T m :=
  let V : C(Icc (0:ℝ) T,Pos d) →L[ℝ] VelSpace d T m := {
    toFun := velRecord tν
    map_add' := velRecord_add tν
    map_smul' := velRecord_smul tν
    cont := velRecord_cont tν }
  V ∘L (impulsePrimL d m T) ∘L V

theorem JCutN_eq {Kt : Pos d → Pos d} (tν : Fin m → ℝ) (R : ℝ)
    (Z : Config d N) (i : Fin N)
    (hZ : SurvivesUniquelyOn (newtonField K) T Z)
    (V : C(Icc (0:ℝ) T,Pos d))
    (he : ∀ u, cutForce K Kt ψ R f T Z i u = V (clampT T u)) :
    JCutN K Kt ψ R f T tν Z i = impulseL d T tν V := by
  classical
  let W := impulsePrimL d m T (velRecord tν V)
  have hj : (fun t : Icc (0:ℝ) T => JCut K Kt ψ R f T Z i t) = W := by
    funext t
    simp only [JCut, ite_eq_left hZ, he]
    exact intervalIntegral.integral_congr_ae_restrict
      ((velRecord_ae tν V).symm.filter_mono (ae_mono (short_mono t)))
  have hh : ContinuousOn (JCut K Kt ψ R f T Z i) (Icc (0:ℝ) T) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun t : Icc (0:ℝ) T => JCut K Kt ψ R f T Z i t)
    rw [hj]
    exact W.continuous
  have heq : JCutPath K Kt ψ R f T Z i = W := by
    unfold JCutPath
    rw [dite_eq_left hh]
    exact ContinuousMap.ext (fun t => congrFun hj t)
  rw [JCutN, heq]
  rfl

theorem path_survival_cont (Z : Config d N)
    (hZ : SurvivesUniquelyOn (newtonField K) T Z) :
    Continuous (particlePath (newtonField K) T Z) := by
  classical
  simp only [particlePath,dite_eq_left hZ]
  exact continuousOn_iff_continuous_domRestrict.mp
    (KineticRiesz.Impl.LaneE.Criterion.IsCFSolution.continuousOn hZ.choose_spec.1)

theorem cutCorrection_cont (hψ : IsPhaseCutoff ψ) {Kt : Pos d → Pos d}
    (ht : Continuous Kt) (R : ℝ) (i : Fin N) :
    Continuous fun Z : Config d N => cutCorrection Kt ψ R Z i := by
  have hc := hψ.1.continuous
  unfold cutCorrection cutKernel
  fun_prop

theorem cutForce_pair (hψ : IsPhaseCutoff ψ) (hl : IsSmoothTruncation K χ Kl)
    (hφ : IsTestFamily ψ Kl φ) (n : ℕ) {R : ℝ} (hR : 0 < R)
    (hf : ∀ t : Icc (0:ℝ) T, IsProbDensity (f t)) (hN : 2 ≤ N)
    (Z : Config d N) (i : Fin N) (hZ : SurvivesUniquelyOn (newtonField K) T Z)
    (ζ : C(Icc (0:ℝ) T,Hq d q))
    (hζ : ∀ t ξ, ((ζ t : Hq d q) : 𝓢'(PhaseE d,ℂ)) ξ = empFluct K f T N Z t ξ)
    (t : Icc (0:ℝ) T) :
    cutCentered (Kl n) ψ R (f t) (particlePath (newtonField K) T Z t) i =
      cutValue φ n R (ζ t) (particlePath (newtonField K) T Z t i).1 +
      cutCorrection (Kl n) ψ R (particlePath (newtonField K) T Z t) i := by
  classical
  rw [cutCentered_eq _ _ _ _ hN, cutValue_eq hψ hl hφ n hR (hf t) (particlePath (newtonField K) T Z t) (ζ t)]
  intro ξ
  rw [hζ,empFluct, ite_eq_left hZ]

theorem cutCentered_cont (hψ : IsPhaseCutoff ψ) (hl : IsSmoothTruncation K χ Kl)
    (hφ : IsTestFamily ψ Kl φ) (n : ℕ) {R : ℝ} (hR : 0 < R)
    (hf : ∀ t : Icc (0:ℝ) T, IsProbDensity (f t)) (hN : 2 ≤ N)
    (Z : Config d N) (i : Fin N) (hZ : SurvivesUniquelyOn (newtonField K) T Z)
    (ζ : C(Icc (0:ℝ) T,Hq d q))
    (hζ : ∀ t ξ, ((ζ t : Hq d q) : 𝓢'(PhaseE d,ℂ)) ξ = empFluct K f T N Z t ξ) :
    Continuous (fun t : Icc (0:ℝ) T => cutCentered (Kl n) ψ R
      (f t) (particlePath (newtonField K) T Z t) i) := by
  simp_rw [cutForce_pair hψ hl hφ n hR hf hN Z i hZ ζ hζ]
  have hp := path_survival_cont Z hZ
  exact ((cutValue_continuous hψ hl hφ n hR).comp
    (ζ.continuous.prodMk ((continuous_apply i).comp hp).fst)).add
    ((cutCorrection_cont hψ (hl n).1.continuous R i).comp hp)

theorem cutForce_cont (hψ : IsPhaseCutoff ψ) (hl : IsSmoothTruncation K χ Kl)
    (hφ : IsTestFamily ψ Kl φ) (n : ℕ) {R : ℝ} (hR : 0 < R)
    (hf : ∀ t : Icc (0:ℝ) T, IsProbDensity (f t)) (hN : 2 ≤ N)
    (Z : Config d N) (i : Fin N) (hZ : SurvivesUniquelyOn (newtonField K) T Z)
    (ζ : C(Icc (0:ℝ) T,Hq d q))
    (hζ : ∀ t ξ, ((ζ t : Hq d q) : 𝓢'(PhaseE d,ℂ)) ξ = empFluct K f T N Z t ξ) :
    Continuous (cutForce K (Kl n) ψ R f T Z i) :=
  (cutCentered_cont hψ hl hφ n hR hf hN Z i hZ ζ hζ).comp
    (show Continuous (clampT T) from continuous_projIcc (h := T.2))

#print axioms JCutN_eq
#print axioms cutForce_cont
end KineticRiesz.Pro.Tagged
