module
public import KineticRiesz.Ext.KRTight.PositionFinite
public import KineticRiesz.Ext.KRTight.PositionClosed

/-! The first response identity of the tagged theorem is closed in the frozen product metric. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct
variable {d k m N : ℕ} {T : ℝ≥0} {K : Pos d → Pos d}
  {f : ℝ → Phase d → ℝ} {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}


theorem tag_position_limit (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    {q : ℝ} {f₀ : Phase d → ℝ} [∀ n, IsProbabilityMeasure (prodLaw f₀ (k + n))]
    {ζN : (n : ℕ) → Config d (k+n) → C(Icc (0:ℝ) T, Hq d q)}
    {devN : (n : ℕ) → Config d (k+n) → Fin k → TagSpace d T m}
    (ha : ∀ n Z i (t : Icc (0:ℝ) T), (devN n Z i).1 t =
      open Classical in if SurvivesUniquelyOn (newtonField K) T Z then
        Real.sqrt (k+n:ℕ) • ((particlePath (newtonField K) T Z t (Fin.castAdd n i)).1 -
          (Zf t ⟨0, le_rfl, T.2⟩ (Z (Fin.castAdd n i))).1) else 0)
    (hb : ∀ n Z i, ((devN n Z i).2.1 : ℝ → Pos d) =ᵐ[volume.restrict (Icc (0:ℝ) T)]
      fun u => open Classical in if SurvivesUniquelyOn (newtonField K) T Z then
        Real.sqrt (k+n:ℕ) • ((particlePath (newtonField K) T Z (clampT T u) (Fin.castAdd n i)).2 -
          (Zf (clampT T u) ⟨0, le_rfl, T.2⟩ (Z (Fin.castAdd n i))).2) else 0)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z0 : Ω → Fin k → Phase d} {ζ : Ω → C(Icc (0:ℝ) T, Hq d q)}
    {ab : Ω → Fin k → TagSpace d T m}
    (h : TendstoInDistribution (fun n Z => ((fun i => Z (Fin.castAdd n i)), ζN n Z, devN n Z)) atTop
      (fun ω => (Z0 ω, ζ ω, ab ω)) (fun n => prodLaw f₀ (k+n)) P) :
    ∀ᵐ ω ∂P, ∀ i (t : Icc (0:ℝ) T),
      (ab ω i).1 t = ∫ u in (0:ℝ)..t, ((ab ω i).2.1 : ℝ → Pos d) u := by
  let X := (Fin k → Phase d) × C(Icc (0:ℝ) T, Hq d q) × (Fin k → TagSpace d T m)
  have hc := (closed_tag_position (d := d) (k := k) (T := T) (m := m)).preimage
    (show Continuous (fun p : X => p.2.2) from continuous_snd.snd)
  refine ae_of_closed_limit h hc (fun n Z i => ?_)
  exact tag_position_finite hZ Z (Fin.castAdd n i) (devN n Z i) (ha n Z i) (hb n Z i)

#print axioms tag_position_limit
end KineticRiesz.Pro.Fluct
