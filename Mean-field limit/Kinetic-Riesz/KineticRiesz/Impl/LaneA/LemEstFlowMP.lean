module

public import KineticRiesz.Impl.LaneA.LemEstForce
public import KineticRiesz.Impl.LaneA.LemEstBackFlow
public import KineticRiesz.Impl.IntFlow
public import KineticRiesz.Frozen.LaneF.BumpWith

/-!
# lem:est LE-9a, part 3 (author A): volume preservation and unit mass, (P)

For every comparison flow `Ψ` in `IsCompFlow` (l.3986-4004), with the bump datum `f₀` and the cutoff `ζ`:
`Ψ_{i,0,t}` and `Ψ_{i,t,0}` preserve Lebesgue measure on phase space for `t ∈ [0, T_*]`, and
`μ_{i,t} = f₀ ∘ Ψ_{i,t,0}` has unit mass ("The equations ... preserve phase volume", l.3978-3979;
TC-2 clause (P)).

Route. The force `E_{i,u} = ζ S_i + F_u` is uniformly Lipschitz and bounded (part 1). The time measurability
of `u ↦ F_u x` comes from the Carathéodory measurability of `(u, y) ↦ Ψ_{j,u,0} y` (part 2) and Fubini
measurability of parametric integrals. Then A's staged Liouville theorem `LaneA.charFlow_measurePreserving`
applies to `Ψ_{i,0,·}`, and `Ψ_{i,t,0}` is its two-sided inverse by `flow_comp` and `flow_id`.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneA.LemEstFlowMP

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

variable {d : ℕ}

/-- Time measurability of the mean field `u ↦ F_u x` on `[0, T_*]`. -/
theorem aestronglyMeasurable_compField {n : ℕ} {s : ℝ} {q : ℕ} {hq : 2 * q ≤ d}
    {f₀ : Phase d → ℝ} (hf₀ : Continuous f₀) {ζ : Pos d → ℝ} {N : ℕ} {side : Fin n → Fin q → ℕ}
    {Tst : ℝ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    {B : ℝ≥0} (hB : ∀ i, ∀ u ∈ Icc (0 : ℝ) Tst, ∀ x,
      ‖ζ x • selfForce s q hq N (side i) x + compField s f₀ (gridWeight N side) Ψ u x‖ ≤ B)
    (x : Pos d) :
    AEStronglyMeasurable (fun u => compField s f₀ (gridWeight N side) Ψ u x)
      (volume.restrict (Icc (0 : ℝ) Tst)) := by
  rcases lt_or_ge Tst 0 with hT | hT
  · rw [Icc_eq_empty (by linarith), Measure.restrict_empty]
    exact aestronglyMeasurable_zero_measure _
  have hmb : ∀ j, Measurable (Function.uncurry (LemEstBackFlow.backExt (Ψ j) Tst hT)) := fun j =>
    LemEstBackFlow.measurable_backExt (E := fun u x => ζ x • selfForce s q hq N (side j) x +
      compField s f₀ (gridWeight N side) Ψ u x) hT (hΨ.flow_id j) (hΨ.flow_comp j)
      (hΨ.flow_continuous j) (fun z t ht u hu => hΨ.flow_ode j z t ht u hu) (hB j)
  set G : Fin n → ℝ → Pos d := fun j u =>
    ∫ y : Phase d, max (f₀ (LemEstBackFlow.backExt (Ψ j) Tst hT u y)) 0 • rieszForce s (x - y.1)
    with hG
  have hGm : ∀ j, StronglyMeasurable (G j) := by
    intro j
    have hm : Measurable (fun p : ℝ × Phase d =>
        max (f₀ (Function.uncurry (LemEstBackFlow.backExt (Ψ j) Tst hT) p)) 0 •
          rieszForce s (x - p.2.1)) :=
      ((hf₀.measurable.comp (hmb j)).max measurable_const).smul
        ((IntFlow.measurable_rieszForce s).comp (measurable_const.sub (measurable_fst.comp measurable_snd)))
    exact hm.stronglyMeasurable.integral_prod_right'
  have hsum : StronglyMeasurable (fun u => ∑ j, gridWeight N side j • G j u) :=
    Finset.stronglyMeasurable_fun_sum (f := fun j u => gridWeight N side j • G j u) _
      fun j _ => by exact (hGm j).const_smul (gridWeight N side j)
  refine hsum.aestronglyMeasurable.congr ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  refine Eventually.of_forall fun u hu => ?_
  simp only [compField]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hcm : Measurable (compDens f₀ Ψ j u) :=
    (hf₀.comp ((hΨ.flow_continuous j u hu 0 ⟨le_rfl, hT⟩))).measurable
  rw [integral_densMeas_kernel hcm]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [compDens, LemEstBackFlow.backExt_of_mem hT hu]

/-- **LE-9a (3), (P).** Volume preservation of the comparison flows and unit mass of `μ_{i,t}`. -/
theorem compFlow_measurePreserving (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {n : ℕ}
    {q : ℕ} {hq : 2 * q ≤ d} {c : ℝ} {h f₀ : Phase d → ℝ} (hbump : BumpWith q hq c h f₀)
    {ζ : Pos d → ℝ} {N : ℕ} {side : Fin n → Fin q → ℕ} {Tst : ℝ}
    {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) :
    ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst, MeasurePreserving (Ψ i 0 t) volume volume ∧
      MeasurePreserving (Ψ i t 0) volume volume ∧
      IsProbabilityMeasure (densMeas (compDens f₀ Ψ i t)) := by
  intro i t ht
  have hT : 0 ≤ Tst := ht.1.trans ht.2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, hT⟩
  have hf₀ : Continuous f₀ := (bump_contDiff hbump (n := 0)).continuous
  obtain ⟨L, B, hLB⟩ := LemEstForce.compForce_bound_lipschitz hd hs0 hsd hζ hΨ
  have hB' : ∀ i, ∀ u ∈ Icc (0 : ℝ) Tst, ∀ x,
      ‖ζ x • selfForce s q hq N (side i) x + compField s f₀ (gridWeight N side) Ψ u x‖ ≤
        B.toNNReal := fun i u hu x => ((hLB i u hu).2 x).trans (Real.le_coe_toNNReal B)
  have hmeas : ∀ x, AEStronglyMeasurable (fun u => ζ x • selfForce s q hq N (side i) x +
      compField s f₀ (gridWeight N side) Ψ u x) (volume.restrict (Icc (0 : ℝ) Tst)) := fun x =>
    aestronglyMeasurable_const.add (aestronglyMeasurable_compField hf₀ hΨ hB' x)
  have hMP := LaneA.charFlow_measurePreserving (Φ := Ψ i 0)
    (F := fun u x => ζ x • selfForce s q hq N (side i) x + compField s f₀ (gridWeight N side) Ψ u x)
    (fun u hu => (hLB i u hu).1) (hB' i) hmeas
    (fun z => by rw [hΨ.flow_id i 0 h0]; rfl)
    (fun z u hu => hΨ.flow_ode i z 0 h0 u hu) t ht
  have hfwd : MeasurePreserving (Ψ i 0 t) volume volume := hMP.2.2
  have hbm : Measurable (Ψ i t 0) := (hΨ.flow_continuous i t ht 0 h0).measurable
  have hinv : Ψ i t 0 ∘ Ψ i 0 t = id := by rw [hΨ.flow_comp i 0 h0 t ht 0 h0, hΨ.flow_id i 0 h0]
  have hback : MeasurePreserving (Ψ i t 0) volume volume := by
    refine ⟨hbm, ?_⟩
    conv_lhs => rw [← hfwd.map_eq]
    rw [Measure.map_map hbm hfwd.measurable, hinv, Measure.map_id]
  refine ⟨hfwd, hback, ⟨?_⟩⟩
  unfold densMeas
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have := hback.lintegral_comp (f := fun z => ENNReal.ofReal (f₀ z))
    (hf₀.measurable.ennreal_ofReal)
  simp only [compDens]
  rw [this]
  exact hbump.2.2.2.2.2.2

end KineticRiesz.Impl.LaneA.LemEstFlowMP
