module
public import KineticRiesz.Ext.KRTag.FeedbackBounds
public import KineticRiesz.Ext.KRTag.Comparison
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct
variable {d N m : ℕ} {T : ℝ≥0} {K : Pos d → Pos d}
    {f : ℝ → Phase d → ℝ} {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
local notation "I" => Icc (0:ℝ) T

theorem finite_control {C : ℝ≥0} (hL : ∀ t ∈ I,
      ContDiff ℝ 1 (vlasovForce K (f t)) ∧
      (∀ x, ‖vlasovForce K (f t) x‖ ≤ C ∧ ‖fderiv ℝ (vlasovForce K (f t)) x‖ ≤ C) ∧
      LipschitzWith C (fderiv ℝ (vlasovForce K (f t))))
    (hc : Continuous fun p : I × I × Phase d => Zf p.1 p.2.1 p.2.2)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    (hK : ContinuousOn K {0}ᶜ)
    (hf : Continuous (fun p : ℝ × Pos d => vlasovForce K (f (clampT T p.1)) p.2))
    (hm : ∀ z, Measurable (tagCoeff K f Zf z))
    (hb : ∀ z u, ‖tagCoeff K f Zf z u‖ ≤ C)
    (tν : Fin m → ℝ) {k : ℕ} (n : ℕ) (Z : Config d (k+n)) (i : Fin k) :
    let a := Fin.castAdd n i
    let J₀ := JN K K f T tν Z a
    ‖devN K hc k tν n Z i - response tν (hm (Z a)) (hb (Z a)) J₀‖ ≤
      (max 1 (T:ℝ) * T * C * Real.exp (max 1 (C:ℝ) * T) ^ 3) * ‖J₀‖ ^ 2 /
        Real.sqrt (k+n:ℕ) := by
  intro a J₀
  let x := coordPath K hc Prod.fst continuous_fst Z a
  let v := coordPath K hc Prod.snd continuous_snd Z a
  let j := JPath K K f T Z a
  have hx : ∀ t : I, x t = impulsePrim (velRecord tν v) t :=
    KineticRiesz.Pro.Fluct.tag_position_finite hZ Z a (x,velRecord tν v) (fun _ => rfl)
      (velRecord_ae tν v)
  have h := comparison (hm (Z a)) (hb (Z a)) (div_nonneg C.2 (Real.sqrt_nonneg ((k+n:ℕ):ℝ)))
    tν j x v (feedback K f Zf Z a) (feedback_cont hf hc Z a) hx
    (feedback_increment hZ hf hc hK Z a)
    (fun u => (feedback_bounds hL hc Z a u).1)
    (fun u => (feedback_bounds hL hc Z a u).2)
  refine h.trans (le_of_eq ?_)
  change _ = _ * ‖velRecord tν j‖ ^ 2 / Real.sqrt (k+n:ℕ)
  ring!

#print axioms finite_control
end KineticRiesz.Pro.Tagged
