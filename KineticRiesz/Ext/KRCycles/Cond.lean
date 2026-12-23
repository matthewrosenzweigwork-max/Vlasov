module
public import KineticRiesz.Ext.KRCycles.Eventual
public import KineticRiesz.Ext.KRObs.Product
public import KineticRiesz.Impl.LaneG.FailEntLower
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


theorem cond_bound {Ω T Y Z U : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace U]
    {μ : Measure Ω} {ν : Measure T} {ρ : Measure Z}
    {π : Ω → T} (hπ : MeasurePreserving π μ ν)
    {E : Set Ω} (hE : MeasurableSet E) (hπE : MeasurableSet (π '' E))
    {X : Ω → U} (hX : AEMeasurable X (μ[|E])) {F : U → Y} (hF : Measurable F)
    {G : T → Z} (hG : Measurable G)
    {L : Z → Y} (hL : Measurable L)
    (he : ∀ ω ∈ E, F (X ω) = L (G (π ω)))
    {A B : ℝ≥0∞} (hA : (μ E)⁻¹ ≤ A) (hB : (ν.restrict (π '' E)).map G ≤ B • ρ) :
    ((μ[|E]).map X).map F ≤ (A*B) • (ρ.map L) := by
  refine Measure.le_iff.mpr fun S hS => ?_
  have hLS := hL hS
  have m := hG hLS
  have H := hB (L ⁻¹' S)
  rw [Measure.map_apply hG hLS, Measure.restrict_apply m, Measure.smul_apply, smul_eq_mul] at H
  rw [Measure.map_apply hF hS, Measure.map_apply_of_aemeasurable hX (hF hS), cond_apply hE,
    Measure.smul_apply, smul_eq_mul, Measure.map_apply hL hS, mul_assoc]
  refine mul_le_mul' hA (le_trans ?_ H)
  rw [← hπ.map_eq, Measure.map_apply hπ.measurable (m.inter hπE)]
  refine measure_mono fun ω hω => ⟨?_,mem_image_of_mem _ hω.1⟩
  change L (G (π ω)) ∈ S
  rw [← he _ hω.1]
  exact hω.2

theorem inv_bound {p : ℝ≥0∞} {ε : ℝ} (hp : ENNReal.ofReal (Real.exp (-ε)) ≤ p) :
    p⁻¹ ≤ ENNReal.ofReal (Real.exp ε) := by
  rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)] at hp
  exact (ENNReal.inv_le_inv.mpr hp).trans_eq (inv_inv _)

theorem pack_obs (V : Bool) (I : Finset (Fin d)) (u : ℝ)
    (z : Fin n → KRObs.Duo d) :
    (fun i => KRObs.obs V I u (pack z i)) = pack (fun j => KRObs.observe V I u (z j)) := by
  funext i
  unfold pack
  dsimp
  split <;> rfl

end KRCycles
end
