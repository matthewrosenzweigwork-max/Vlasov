module

public import KineticRiesz.Impl.LaneA.RieszTMaxExists
public import KineticRiesz.Impl.LaneA.BumpIdent
public import KineticRiesz.Frozen.LaneF.BumpForm

/-!
# X4: the `T < T_max` conjunct of the frozen consumers (rieszTMax block, lane E)

For every real `T` with `ENNReal.ofReal T < rieszTMax s f₀`, there is a solution of the rough class on `[0,T]`, and
it is unique on `Icc 0 T`. Two forms:
* `IsRotationAdmissible` data, from A's `rieszTMax_spec_exists` and `rieszTMax_spec_unique`;
* `BumpForm` data, from A's `rieszCharSol_eqOn_of_bump`.

`T ≤ 0` is allowed (then `Icc 0 T` has at most one point; the case `T < 0` uses the identity flow).
Consumers: the providers of th:main, cor:cov, cor:equal, th:class, pr:continuum (2nd conjunct) and lem:est.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneE.TMax

variable {d : ℕ}

/-- For `T < 0` every flow lies in the class, since all its fields quantify over the empty `Icc 0 T`. -/
theorem isRieszCharSol_of_neg {s : ℝ} {f₀ : Phase d → ℝ} {T : ℝ} (hT : T < 0)
    (Φ : ℝ → Phase d → Phase d) : IsRieszCharSol s f₀ T Φ := by
  have hE : Icc (0 : ℝ) T = ∅ := Icc_eq_empty (not_le.2 hT)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hE, empty_prod]; exact continuousOn_empty _
  · intro t ht; rw [hE] at ht; exact absurd ht (notMem_empty t)
  · intro z t ht; rw [hE] at ht; exact absurd ht (notMem_empty t)
  · intro z t ht; rw [hE] at ht; exact absurd ht (notMem_empty t)
  · exact ⟨0, fun t ht => by rw [hE] at ht; exact absurd ht (notMem_empty t)⟩
  · intro _; exact ⟨0, fun t ht => by rw [hE] at ht; exact absurd ht (notMem_empty t)⟩

/-- Existence below `T_max` for any real `T` (no hypothesis on `f₀` is needed). -/
theorem exists_of_lt_rieszTMax {s : ℝ} {f₀ : Phase d → ℝ} {T : ℝ}
    (hT : ENNReal.ofReal T < rieszTMax s f₀) : ∃ Φ, IsRieszCharSol s f₀ T Φ := by
  rcases lt_or_ge T 0 with hneg | hnn
  · exact ⟨fun _ => id, isRieszCharSol_of_neg hneg _⟩
  · unfold rieszTMax at hT
    obtain ⟨T', hT'⟩ := lt_iSup_iff.1 hT
    obtain ⟨⟨Φ, hΦ⟩, hlt⟩ := lt_iSup_iff.1 hT'
    refine ⟨Φ, KineticRiesz.LaneA.rieszCharSol_mono hΦ ?_⟩
    have h1 : ENNReal.ofReal T < ((T' : ℝ≥0) : ℝ≥0∞) := hlt
    have h2 := (ENNReal.ofReal_lt_iff_lt_toReal hnn ENNReal.coe_ne_top).1 h1
    simpa using h2.le

/-- X4 for `IsRotationAdmissible` data: the consumers' conjunct, for every real `T`. -/
theorem exists_unique_of_lt_rieszTMax (hd : 2 ≤ d) (s : ℝ) (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1)
    (q : ℕ) (hq : 2 * q ≤ d) (f₀ : Phase d → ℝ) (hf₀ : IsRotationAdmissible s q hq f₀) (T : ℝ)
    (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    ∃ Φ : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ T Φ ∧
      ∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ T Φ' → ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t := by
  obtain ⟨Φ, hΦ⟩ := exists_of_lt_rieszTMax hT
  exact ⟨Φ, hΦ, fun Φ' hΦ' t ht =>
    KineticRiesz.LaneA.rieszTMax_spec_unique hd s hs0 hsd q hq f₀ hf₀ T Φ' Φ hΦ' hΦ t ht⟩

/-- X4 for `BumpForm` data (th:class, cor:equal). -/
theorem exists_unique_of_lt_rieszTMax_bump (hd : 2 ≤ d) (s : ℝ) (hs0 : 0 ≤ s)
    (hsd : s < (d : ℝ) - 1) (q : ℕ) (hq : 2 * q ≤ d) (μ : Phase d → ℝ)
    (hμ : KineticRiesz.LaneF.BumpForm q hq μ) (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s μ) :
    ∃ Φ : ℝ → Phase d → Phase d, IsRieszCharSol s μ T Φ ∧
      ∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s μ T Φ' → ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t := by
  obtain ⟨c, h, hb⟩ := hμ
  obtain ⟨Φ, hΦ⟩ := exists_of_lt_rieszTMax hT
  exact ⟨Φ, hΦ, fun Φ' hΦ' t ht =>
    KineticRiesz.LaneA.rieszCharSol_eqOn_of_bump (c := c) (h := h) hd hs0 hsd hb hΦ' hΦ t ht⟩

end KineticRiesz.Impl.LaneE.TMax
