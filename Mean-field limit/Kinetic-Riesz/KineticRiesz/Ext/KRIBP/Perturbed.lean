module
public import KineticRiesz.Ext.KRIBP.Along
public import KineticRiesz.Ext.KRIBP.Integrate
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Interval
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct


theorem perturbed_flow {d : ℕ} {K : Pos d → Pos d} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
    {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun a => f a) Zf)
    {L : ℝ≥0} (hv : ∀ a ∈ Icc (0:ℝ) T, LipschitzWith L (phaseFieldAt K f a))
    (hz : Continuous fun p : Icc (0 : ℝ) T × Icc (0 : ℝ) T × Phase d => Zf p.1 p.2.1 p.2.2)
    (t : Icc (0:ℝ) T)
    (x : ℝ → Phase d) (E : ℝ → Pos d) (hE : ContinuousOn E (Icc (0:ℝ) t))
    (hx : ∀ a ∈ Icc (0:ℝ) t, HasDerivWithinAt x
      ((x a).2, vlasovForce K (f a) (x a).1 + E a) (Icc (0:ℝ) t) a) :
    let Y (r b : ℝ) := Zf (clampT T r) (clampT T b) (x b)
    ContinuousOn (Function.uncurry Y) ((Icc (0:ℝ) t) ×ˢ (Icc (0:ℝ) t)) ∧
      ∀ a ∈ Icc (0:ℝ) t, HasDerivWithinAt (fun b => Y a b) ((0,E a) : Phase d) (Icc 0 t) a := by
  intro Y
  let I := Icc (0:ℝ) (t:ℝ)
  let e (a : ℝ) : Phase d := (0,E a)
  have hI : I ⊆ Icc (0:ℝ) T := Icc_subset_Icc_right t.2.2
  have hxt : ContinuousOn x I := fun a ha => (hx a ha).continuousWithinAt
  have hct : Continuous (clampT T) := continuous_projIcc (h := T.2)
  have hY : ContinuousOn (Function.uncurry Y) (I ×ˢ I) := by
    have hx' := hxt.comp (continuous_snd.continuousOn (s := I ×ˢ I)) (fun _ h => h.2)
    exact hz.comp_continuousOn ((hct.comp continuous_fst).continuousOn.prodMk
      ((hct.comp continuous_snd).continuousOn.prodMk hx'))
  have hdiag (a : ℝ) (_ : a ∈ I) : Y a a = x a := (hZ _ _).1
  let V (r b : ℝ) := phaseFieldAt K f r (Y r b) - phaseFieldAt K f r (x r)
  have hdY (a : ℝ) (ha : a ∈ I) : HasDerivWithinAt (fun b => Y a b) (e a) I a := by
    refine moving_derivative (x := x) (Y := Y) (e := e) ha hY hxt (continuousOn_const.prodMk hE) hdiag
      (V := V) (L := (L : ℝ)) ?_ ?_
    · intro b _ r hr
      have hd := ((path_deriv hZ b (x b) r (hI hr)).mono hI).sub (hx r hr)
      have eq : ((x r).2, vlasovForce K (f r) (x r).1 + E r) =
          phaseFieldAt K f r (x r) + e r := by simp [phaseFieldAt,e,Prod.mk_add_mk]
      rw [eq,← sub_sub] at hd
      exact hd
    · intro b _ r hr
      exact (hv r (hI hr)).norm_sub_le _ _
  exact ⟨hY,hdY⟩

#print axioms perturbed_flow
end KineticRiesz.Pro.Fluct
