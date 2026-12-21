module
public import KineticRiesz.Ext.KRCycles.Pull
public import KineticRiesz.Ext.KRCycles.Cond
set_option autoImplicit false
public section
noncomputable section
namespace KRCycles
open KineticRiesz KineticRiesz.LaneG KineticRiesz.LaneH
open KineticRiesz.Impl.LaneG KineticRiesz.Impl.LaneG.Failure KineticRiesz.Pro.Round
open KineticRiesz.Impl.LaneG.Round
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal
variable {d n : ℕ} {δ : FailData d} {s : ℝ}


theorem branch_bound (hd : 2 ≤ d) (hδ : IsFailData d s δ)
    (hs : 0 < s ∧ s < d) {lam : ℝ} (hl : 0 < lam)
    {o V : Bool} {I : Finset (Fin d)} {u α ε : ℝ} {j : ℕ}
    {allowed : (Fin n → Param d) → Prop} (hE : MeasurableSet {q | allowed q})
    (he : ∀ q, allowed q → ∀ i, q i ∈ core δ j)
    {X : (Fin n → Param d) → Config d (2*n)}
    (hX : AEMeasurable X ((Measure.pi fun _ => params δ j)[|{q | allowed q}]))
    {z : (Fin n → Param d) → Fin n → KRObs.Duo d} (hz : Measurable z)
    (hzX : ∀ q, allowed q → endpoint s lam α o (X q) = pack (z q))
    {K : Set (KRObs.Active d)}
    (hp : ENNReal.ofReal (Real.exp (-(ε/2 * (2*n:ℕ)))) ≤
      Measure.pi (fun _ => params δ j) {q | allowed q})
    (hB : KRObs.outcome (Measure.pi (fun _ : Fin n => remLaw δ)) V I (activeWeight δ j o) K
      (ε/2) (stepH α (2*n)) u (coords o '' {q | allowed q}) (z ∘ back o)) :
    let J := KRObs.J V I u (stepH α (2*n)) (activeLaw δ j o) K
    ((endpointLaw s lam α (roundCentralLaw (params δ j) allowed X) o).map
        fun x i => KRObs.obs V I u (x i)) ≤ ENNReal.ofReal (Real.exp (ε * (2*n : ℕ))) •
          (Measure.pi (fun _ : Fin n => J)).map pack := by
  intro J
  let D := fun (x : Config d (2*n)) i => KRObs.obs V I u (x i)
  have mD : Measurable D := measurable_pi_iff.mpr fun i =>
    (KRObs.measurable_obs _ _ _).comp (measurable_pi_apply i)
  let g := fun (q : Joined d n) i => KRObs.observe V I u ((z ∘ back o) q i)
  have mg : Measurable g := measurable_pi_iff.mpr fun i => (KRObs.measurable_observe _ _ _).comp
    ((measurable_pi_apply i).comp (hz.comp (measurable_back o)))
  have e (q) (hq : allowed q) : (D ∘ endpoint s lam α o) (X q) = pack (g (coords o q)) := by
    rw [Function.comp_apply, hzX q hq]
    simp only [g,Function.comp_apply,back_coords o (he q hq)]
    exact pack_obs V I u (z q)
  have mF := endpoint_meas (n := n) α hs hl o
  rw [endpoint_map, Measure.map_map mD mF]
  unfold KRObs.outcome at hB
  rw [← (activeLaw_eq hd hδ j o).1] at hB
  have b := cond_bound (coords_preserving hd hδ j n o) hE
    (measurable_image hd hδ j o hE he) hX (mD.comp mF) mg measurable_pack e (inv_bound hp) hB
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add] at b
  have ex : ε/2 * ((2*n:ℕ):ℝ) + ε/2 * (2 * (n:ℝ)) = ε * (2*n:ℕ) := by push_cast; ring
  rw [ex] at b
  exact b
end KRCycles
end
