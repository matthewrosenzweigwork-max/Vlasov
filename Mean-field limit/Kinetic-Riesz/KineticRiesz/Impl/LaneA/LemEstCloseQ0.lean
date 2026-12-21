module

public import KineticRiesz.Impl.LaneA.LemEstCloseEv
public import KineticRiesz.Impl.LaneA.LemEstFlowMP

/-!
# lem:est LE-9b, part 1c (author A): conjunct (Q0) of TC-2

For `q = 0` the self-force vanishes, so `LemEstCloseRef.compFlow_close_ref` with `a = 0` gives
`Ψ_{i,0,t} = Φ_t` on `[0, T_*]`, and by phase-volume preservation of `Ψ_{i,t,0}` (`LemEstFlowMP`)
`densMeas μ_{i,t} = pushDensity f₀ Φ t` (source l.4038-4039, "For q = 0 take μ_{i,t} = f_t").
Constants (PRD-67 P-2): `N₀` only from the grid-weight normalisation (`gridWeight_sum_ev`); no per-`Ψ` constant.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace KineticRiesz.Impl.LaneA.LemEstCloseQ0

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

variable {d : ℕ}

/-- Density of a push-forward by a map with a measure-preserving right inverse. -/
theorem densMeas_comp_eq_map {f₀ : Phase d → ℝ} (hf : Measurable f₀) {P Q : Phase d → Phase d}
    (hQ : MeasurePreserving Q volume volume) (hP : Measurable P) (hPQ : ∀ y, P (Q y) = y) :
    densMeas (fun y => f₀ (Q y)) = (volume.withDensity (fun z => ENNReal.ofReal (f₀ z))).map P := by
  ext S hS
  rw [Measure.map_apply hP hS, densMeas, withDensity_apply _ hS, withDensity_apply _ (hP hS),
    ← lintegral_indicator hS, ← lintegral_indicator (hP hS)]
  have e : (S.indicator fun y => ENNReal.ofReal (f₀ (Q y))) =
      (fun z => (P ⁻¹' S).indicator (fun z => ENNReal.ofReal (f₀ z)) z) ∘ Q := by
    funext y
    have hy : (Q y ∈ P ⁻¹' S) = (y ∈ S) := by rw [Set.mem_preimage, hPQ]
    by_cases hyS : y ∈ S
    · have hyS' : Q y ∈ P ⁻¹' S := hy ▸ hyS
      simp only [Function.comp, Set.indicator_of_mem hyS, Set.indicator_of_mem hyS']
    · have hyS' : Q y ∉ P ⁻¹' S := hy ▸ hyS
      simp only [Function.comp, Set.indicator_of_notMem hyS, Set.indicator_of_notMem hyS']
  rw [e]
  exact hQ.lintegral_comp ((ENNReal.measurable_ofReal.comp hf).indicator (hP hS))

/-- **LE-9b (1c), conjunct (Q0) of TC-2.** For `q = 0`, eventually in `N`, every comparison flow has
`densMeas μ_{i,t} = pushDensity f₀ Φ t` on `[0, T_*]`. -/
theorem compDens_eq_push_of_q_eq_zero (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1)
    {q : ℕ} {hq : 2 * q ≤ d} (hq0 : q = 0) {c : ℝ} {h f₀ : Phase d → ℝ} (hbump : BumpWith q hq c h f₀)
    {Tst : ℝ} (hTst : ENNReal.ofReal Tst < rieszTMax s f₀) (hT : 0 ≤ Tst)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsRieszCharSol s f₀ Tst Φ)
    {ζ : Pos d → ℝ} (hζ : IsCompCutoff s q hq f₀ Tst ζ) (β η lam : ℝ) (nG : ℕ → ℕ)
    (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → ∃ m, IsGridFamily q β η lam nG m side) (hgrid0 : q = 0 → ∀ N, nG N = N) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst, densMeas (compDens f₀ Ψ i t) = pushDensity f₀ Φ t := by
  have hsd1 : s + 1 < d := by linarith
  have hd1 : 1 ≤ d := by omega
  obtain ⟨Ac, -, hclose⟩ := LemEstCloseRef.compFlow_close_ref hd hs0 hsd hbump hTst hT hΦ
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (LemEstCloseEv.gridWeight_sum_ev hgrid hgrid0)
  refine ⟨N₀, fun N hN Ψ hΨ i t ht => ?_⟩
  have hS : ∀ j x, ‖ζ x • selfForce s q hq N (side N j) x‖ ≤ 0 := fun j x => by
    rw [LemEstSelf.selfForce_eq_zero_of_q_eq_zero s q hq hq0 N (side N j), Pi.zero_apply, smul_zero,
      norm_zero]
  have hgap := hclose (nG N) ζ N (side N) Ψ hζ hΨ (hN₀ N hN) 0 le_rfl hS (by simp) i t ht
  have heq : ∀ z, Φ t z = Ψ i 0 t z := fun z => by
    have := hgap z
    simp only [zero_mul] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, hT⟩
  have hPQ : ∀ y, Φ t (Ψ i t 0 y) = y := fun y => by
    rw [heq]
    have := congrFun (hΨ.flow_comp i t ht 0 h0 t ht) y
    rw [hΨ.flow_id i t ht] at this
    exact this
  have hPm : Measurable (Φ t) := by
    have : Φ t = Ψ i 0 t := funext heq
    rw [this]
    exact (hΨ.flow_continuous i 0 h0 t ht).measurable
  have hMP := (LemEstFlowMP.compFlow_measurePreserving hd1 hs0 hsd1 hbump hζ hΨ i t ht).2.1
  have hf : Measurable f₀ := (LaneA.bumpWith_contDiff hbump (n := 0)).continuous.measurable
  exact densMeas_comp_eq_map hf hMP hPm hPQ

end KineticRiesz.Impl.LaneA.LemEstCloseQ0
