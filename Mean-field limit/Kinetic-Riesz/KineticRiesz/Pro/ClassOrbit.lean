module

public import KineticRiesz.Pro.ClassCorrectIdentity
public import KineticRiesz.Impl.LaneA.LemEstFlowMP

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst

variable {d n q : ℕ} {hq : 2*q ≤ d} {Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}

open KineticRiesz.Impl.LaneA.LemEstPicClass

theorem flow_move_law (hd : 1 ≤ d) (hs : 0 ≤ s) (hsd : s+1 < d)
    (hb : BumpWith q hq c₀ h f₀) (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i : Fin n)
    {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst) (hu : u ∈ Icc (0 : ℝ) Tst) :
    MeasurePreserving (Ψ i t u) (densMeas (compDens f₀ Ψ i t)) (densMeas (compDens f₀ Ψ i u)) := by
  have hmp := Impl.LaneA.LemEstFlowMP.compFlow_measurePreserving hd hs hsd hb hζ hΨ
  have hmp' := (hmp i u hu).1.comp (hmp i t ht).2.1
  rw [hΨ.flow_comp i t ht 0 ⟨le_rfl,ht.1.trans ht.2⟩ u hu] at hmp'
  refine ⟨hmp'.measurable, ?_⟩
  ext S hS
  rw [Measure.map_apply hmp'.measurable hS, densMeas, densMeas, withDensity_apply _ (hmp'.measurable hS),
    withDensity_apply _ hS, ← lintegral_indicator (hmp'.measurable hS), ← lintegral_indicator hS]
  obtain ⟨_,_,hreg⟩ := hΨ.regular
  have hm := (hreg i u hu).1.continuous.measurable.ennreal_ofReal.indicator hS
  rw [← hmp'.lintegral_comp hm]
  apply lintegral_congr
  intro z
  by_cases hz : Ψ i t u z ∈ S
  · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ Ψ i t u ⁻¹' S from hz), compDens_transport hΨ i ht hu]
  · rw [indicator_of_notMem hz, indicator_of_notMem (show z ∉ Ψ i t u ⁻¹' S from hz)]

/-- Use clamped orbits as a jointly measurable extension. -/
def movePair (Tst t : ℝ) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (i j : Fin n)
    (x : ℝ × Phase d × Phase d) : ℝ × Phase d × Phase d :=
  (clampT Tst (t+x.1), Ψ i t (clampT Tst (t+x.1)) x.2.1, Ψ j t (clampT Tst (t+x.1)) x.2.2)

theorem movePair_meas (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i j : Fin n)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst) : Measurable (movePair Tst t Ψ i j) := by
  have hm (k) : Measurable (fun p : ℝ × Phase d => Ψ k t (clampT Tst p.1) p.2) :=
    measurable_uncurry_of_continuous_of_measurable (u := fun u y => Ψ k t (clampT Tst u) y)
      (traj_clamp_cont hΨ k ht) (fun u =>
        (hΨ.flow_continuous k t ht _ (clampT_mem (ht.1.trans ht.2) u)).measurable)
  have hmi := (hm i).comp (by fun_prop :
      Measurable (fun p : ℝ × Phase d × Phase d => (t+p.1,p.2.1)))
  have hmj := (hm j).comp (by fun_prop :
      Measurable (fun p : ℝ × Phase d × Phase d => (t+p.1,p.2.2)))
  have hmc := (continuous_clampT Tst).measurable.comp
    (by fun_prop : Measurable (fun p : ℝ × Phase d × Phase d => t+p.1))
  exact hmc.prodMk (hmi.prodMk hmj)

theorem movePair_mem (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i j : Fin n)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst)
    {R : ℝ} (hR : ∀ k, ∀ v ∈ Icc (0 : ℝ) Tst, ∀ y, compDens f₀ Ψ k v y ≠ 0 → ‖y‖ ≤ R)
    {z z' : Phase d} (hz : compDens f₀ Ψ i t z ≠ 0) (hz' : compDens f₀ Ψ j t z' ≠ 0) (u : ℝ) :
    movePair Tst t Ψ i j (u,z,z') ∈ Icc 0 Tst ×ˢ Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R := by
  have hu := clampT_mem (ht.1.trans ht.2) (t+u)
  exact ⟨hu, mem_closedBall_zero_iff.mpr (hR i _ hu (Ψ i t (clampT Tst (t+u)) z) (by rw [compDens_transport hΨ i ht hu]; exact hz)),
    mem_closedBall_zero_iff.mpr (hR j _ hu (Ψ j t (clampT Tst (t+u)) z') (by rw [compDens_transport hΨ j ht hu]; exact hz'))⟩

end KineticRiesz.Pro.Class
