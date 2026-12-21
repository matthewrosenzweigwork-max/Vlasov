module
public import KineticRiesz.LaneE.SourceMeas
public import KineticRiesz.Ext.KRIBP.Compensate
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Interval
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct
variable {d : ℕ} {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {K : Pos d → Pos d}
    {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}

def phaseFieldAt (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ) (a : ℝ) (z : Phase d) : Phase d :=
  (z.2, vlasovForce K (f a) z.1)

theorem path_deriv (hZ : IsVlasovTwoTimeFlowOn K T (fun a => f a) Zf)
    (b : ℝ) (z : Phase d) (a : ℝ) (ha : a ∈ Icc (0:ℝ) T) :
    HasDerivWithinAt (fun r => Zf (clampT T r) (clampT T b) z)
      (phaseFieldAt K f a (Zf (clampT T a) (clampT T b) z)) (Icc 0 T) a := by
  have h : clampT T a = ⟨a,ha⟩ := projIcc_of_mem T.2 ha
  rw [h]
  exact (hZ (clampT T b) z).2 ⟨a,ha⟩

theorem flow_cocycle (hZ : IsVlasovTwoTimeFlowOn K T (fun a => f a) Zf)
    {L : ℝ≥0} (hL : ∀ a ∈ Icc (0:ℝ) T, LipschitzWith L (phaseFieldAt K f a))
    (a : ℝ) (ha : a ∈ Icc (0:ℝ) T) (b : ℝ) (z : Phase d) (r : ℝ) :
    Zf (clampT T r) (clampT T a) (Zf (clampT T a) (clampT T b) z) =
      Zf (clampT T r) (clampT T b) z := by
  have he := KineticRiesz.Impl.LaneB.Vacuum.Glaeser.ode_eqOn hL
    (path_deriv hZ a (Zf (clampT T a) (clampT T b) z)) (path_deriv hZ b z) ha
    ((hZ (clampT T a) _).1)
  have hc : clampT T (clampT T r) = clampT T r := projIcc_val T.2 _
  simpa only [hc] using he (clampT T r).2

/-- Duhamel along the characteristic passing through an arbitrary point at
time b. Its evaluation at a makes sense in either temporal order. -/
theorem backward_along (hZ : IsVlasovTwoTimeFlowOn K T (fun a => f a) Zf)
    {L : ℝ≥0} (hL : ∀ a ∈ Icc (0:ℝ) T, LipschitzWith L (phaseFieldAt K f a))
    {t : Icc (0:ℝ) T} {g : Phase d → ℝ} {G : Icc (0:ℝ) t → Phase d → ℝ}
    (hG : BackwardSolves K T (fun a => f a) Zf t g G) (b : ℝ) (z : Phase d)
    (a : ℝ) (ha : a ∈ Icc (0:ℝ) t) :
    let Y (u : ℝ) := Zf (clampT T u) (clampT T b) z
    let S (u : ℝ) := linSource K (f (clampT T u)) (G (clampSub t u)) (Y u)
    IntervalIntegrable S volume a t ∧ G (clampSub t a) (Y a) = g (Y t) + ∫ u in a..t, S u := by
  intro Y S
  have h := (hG.2.2.2 ⟨a,ha⟩ (Y a)).2
  have ht : t = clampT T t := (projIcc_val T.2 t).symm
  have hs : clampSub t a = ⟨a,ha⟩ := projIcc_of_mem t.2.1 ha
  have he (r : ℝ) : Zf (clampT T r) (clampT T a) (Y a) = Y r :=
    flow_cocycle hZ hL a ⟨ha.1,ha.2.trans t.2.2⟩ b z r
  have het : Zf t (clampT T a) (Y a) = Y t := by
    exact (congrArg (fun s => Zf s (clampT T a) (Y a)) ht).trans (he t)
  change IntervalIntegrable (fun u => linSource K (f (clampT T u)) (G (clampSub t u))
    (Zf (clampT T u) (clampT T a) (Y a))) volume a t ∧
    G ⟨a,ha⟩ (Y a) = g (Zf t (clampT T a) (Y a)) +
      ∫ u in a..t, linSource K (f (clampT T u)) (G (clampSub t u))
        (Zf (clampT T u) (clampT T a) (Y a)) at h
  rw [hs]
  simp only [het,he] at h
  exact h

#print axioms backward_along
end KineticRiesz.Pro.Fluct
