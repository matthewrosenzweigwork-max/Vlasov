module

public import KineticRiesz.Impl.LaneA.LemEstPicFlow
public import KineticRiesz.Impl.LaneA.LemEstPicGap
public import KineticRiesz.Impl.LaneA.LemEstPicClass
public import KineticRiesz.Frozen.LaneF.CompField
public import KineticRiesz.Frozen.LaneF.CompDens

/-!
# lem:est LE-8h-2c (author A): the Picard map of the global LE-8 step

Definitions for 8h-2 (Workers/A/notes/LE8H_PLAN.txt):
- `picG ζ S F i r x = ζ x • S i x + F r x`, the full position field of species `i` (route decision D3);
- `picY T G`, the two-sided flows of `G` given by 8c `picFlow_exists` when its hypotheses hold (`PicFlowHyp`), and the
  identity otherwise; `picY_spec` states the flow clauses used later;
- `picT s f₀ ω ζ S T F r = compField s f₀ ω (picY T (picG ζ S F)) (clampT T r)`, the Picard map (frozen `compField`,
  clamped in time).
`isFlowOf_congr` transfers `IsFlowOf` between fields that agree on `[0,T]`. `pic_supp` is the support radius
`Rf + 1` of `f₀ ∘ Y(t,0)` for flows of fields within `a e^{bt}` of the reference field (8f argument; used by 8g, 8e-t, 8i).
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace KineticRiesz.Impl.LaneA.LemEstPicMap

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.Holtsmark KineticRiesz.Impl.LaneA.LemEstPicClass

variable {d n : ℕ}

/-- The full position field `ζ S_i + F`. -/
@[expose] def picG (ζ : Pos d → ℝ) (S : Fin n → Pos d → Pos d) (F : ℝ → Pos d → Pos d) :
    Fin n → ℝ → Pos d → Pos d :=
  fun i r x => ζ x • S i x + F r x

/-- Hypotheses of 8c `picFlow_exists` for a field family `G` with derivative bound `C`. -/
@[expose] def PicFlowHyp (T : ℝ) (G : Fin n → ℝ → Pos d → Pos d) (C : ℝ≥0) : Prop :=
  0 ≤ T ∧ (∀ i r, ContDiff ℝ 1 (G i r)) ∧ (∀ i r x, ‖fderiv ℝ (G i r) x‖ ≤ C) ∧
    ∀ i x, ContinuousOn (fun r => G i r x) (Icc 0 T)

/-- The flow clauses used by the Picard step (the first four `IsCompFlow` clauses and Holtsmark flow data). -/
@[expose] def PicFlowSpec (T : ℝ) (G : Fin n → ℝ → Pos d → Pos d) (Y : Fin n → ℝ → ℝ → Phase d → Phase d) : Prop :=
  (∀ i, ∀ t ∈ Icc (0 : ℝ) T, Y i t t = id) ∧
  (∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T, ∀ w ∈ Icc (0 : ℝ) T, Y i u w ∘ Y i t u = Y i t w) ∧
  (∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T, Continuous (Y i t u)) ∧
  (∀ i z, ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T,
    HasDerivWithinAt (fun u' => Y i t u' z) ((Y i t u z).2, G i u (Y i t u z).1) (Icc 0 T) u) ∧
  ∀ i, ∃ H : ℝ → Phase d → Phase d, IsFlowOf H T (Y i) ∧ ∀ r ∈ Icc (0 : ℝ) T, ∀ p, H r p = (p.2, G i r p.1)

theorem exists_picFlowSpec {T : ℝ} {G : Fin n → ℝ → Pos d → Pos d} {C : ℝ≥0} (h : PicFlowHyp T G C) :
    ∃ Y, PicFlowSpec T G Y := by
  obtain ⟨Y, h1, h2, h3, h4, h5⟩ := LemEstPicFlow.picFlow_exists h.1 G C h.2.1 h.2.2.1 h.2.2.2
  exact ⟨Y, h1, h2, h3, h4, fun i => by
    obtain ⟨H, D, -, hF, hH⟩ := h5 i
    exact ⟨H, hF, hH⟩⟩

open Classical in
/-- The flows of `G` (8c) when its hypotheses hold, the identity otherwise. -/
@[expose] noncomputable def picY (T : ℝ) (G : Fin n → ℝ → Pos d → Pos d) : Fin n → ℝ → ℝ → Phase d → Phase d :=
  if h : ∃ C, PicFlowHyp T G C then Classical.choose (exists_picFlowSpec (Classical.choose_spec h))
  else fun _ _ _ => id

theorem picY_spec {T : ℝ} {G : Fin n → ℝ → Pos d → Pos d} {C : ℝ≥0} (h : PicFlowHyp T G C) :
    PicFlowSpec T G (picY T G) := by
  have h' : ∃ C, PicFlowHyp T G C := ⟨C, h⟩
  unfold picY
  split_ifs
  exact Classical.choose_spec (exists_picFlowSpec (Classical.choose_spec h'))

/-- The Picard map: the frozen `compField` of the flows of `ζ S + F`, clamped to `[0,T]`. -/
@[expose] noncomputable def picT (s : ℝ) (f₀ : Phase d → ℝ) (ω : Fin n → ℝ) (ζ : Pos d → ℝ)
    (S : Fin n → Pos d → Pos d) (T : ℝ) (F : ℝ → Pos d → Pos d) : ℝ → Pos d → Pos d :=
  fun r x => compField s f₀ ω (picY T (picG ζ S F)) (clampT T r) x

/-- `IsFlowOf` only reads the field on `[0,T]`. -/
theorem isFlowOf_congr {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {H H' : ℝ → B → B} {T : ℝ}
    {Y : ℝ → ℝ → B → B} (hY : IsFlowOf H T Y) (hHH : ∀ r ∈ Icc (0 : ℝ) T, H r = H' r) : IsFlowOf H' T Y := by
  intro s hs z
  refine ⟨(hY s hs z).1, fun t ht => ?_⟩
  rw [(hY s hs z).2 t ht]
  congr 1
  refine intervalIntegral.integral_congr fun r hr => ?_
  have hr' : r ∈ Icc (0 : ℝ) T := by
    rcases le_total s t with hst | hst
    · rw [uIcc_of_le hst] at hr; exact ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
    · rw [uIcc_of_ge hst] at hr; exact ⟨ht.1.trans hr.1, hr.2.trans hs.2⟩
  simp only [hHH r hr']

/-- Support radius `Rf + 1` of `f₀ ∘ Y(t,0)` for flows of fields within `a e^{bt}` of the reference field. -/
theorem pic_supp {f₀ : Phase d → ℝ} {T AE a b Rf : ℝ} {Y : Fin n → ℝ → ℝ → Phase d → Phase d}
    {G : Fin n → ℝ → Pos d → Pos d} {Φ : ℝ → Phase d → Phase d} {E : ℝ → Pos d → Pos d}
    {ft : ℝ → Phase d → ℝ} (hAE : 0 ≤ AE) (ha : 0 ≤ a) (hb : 2 + AE ≤ b) (hsmall : a * Real.exp (b * T) ≤ 1)
    (hid : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, Y i t t = id)
    (hcomp : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T, ∀ w ∈ Icc (0 : ℝ) T, Y i u w ∘ Y i t u = Y i t w)
    (hode : ∀ i z, ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u' => Y i t u' z) ((Y i t u z).2, G i u (Y i t u z).1) (Icc 0 T) u)
    (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, E t (Φ t z).1) (Icc 0 T) t)
    (hEL : ∀ t ∈ Icc (0 : ℝ) T, ∀ x x', ‖E t x - E t x'‖ ≤ AE * ‖x - x'‖)
    (hW0 : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖G i t x - E t x‖ ≤ a * Real.exp (b * t))
    (hftR : ∀ t ∈ Icc (0 : ℝ) T, ∀ y, ft t y ≠ 0 → ‖y‖ ≤ Rf)
    (hY : ∀ t ∈ Icc (0 : ℝ) T, ∀ w, ft t (Φ t w) = f₀ w) :
    ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ y, f₀ (Y i t 0 y) ≠ 0 → ‖y‖ ≤ Rf + 1 := by
  intro i t ht y hy
  have hT : 0 ≤ T := ht.1.trans ht.2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hb0 : 0 < b := by linarith
  have hfg : ‖Y i 0 t (Y i t 0 y) - Φ t (Y i t 0 y)‖ ≤ a * Real.exp (b * t) / (b - (1 + AE)) :=
    LemEstPicGap.fwd_gap (P := fun u => Y i 0 u) (Q := Φ) (G := G i) (E := E) hAE ha (by linarith)
      (fun z => by simp only [hid i 0 h0, id]) hΦ0 (fun z u hu => hode i z 0 h0 u hu) hΦ hEL (hW0 i) t ht _
  have hinv : Y i 0 t (Y i t 0 y) = y := by
    have := congrFun (hcomp i t ht 0 h0 t ht) y
    simp only [Function.comp_apply, hid i t ht, id] at this
    exact this
  rw [hinv] at hfg
  have hg1 : a * Real.exp (b * t) / (b - (1 + AE)) ≤ 1 := by
    have h1 : a * Real.exp (b * t) / (b - (1 + AE)) ≤ a * Real.exp (b * t) :=
      div_le_self (mul_nonneg ha (Real.exp_pos _).le) (by linarith)
    exact h1.trans ((mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hb0.le)) ha).trans hsmall)
  have hR : ‖Φ t (Y i t 0 y)‖ ≤ Rf := hftR t ht _ (by rw [hY t ht]; exact hy)
  have h3 : ‖y‖ ≤ ‖y - Φ t (Y i t 0 y)‖ + ‖Φ t (Y i t 0 y)‖ := by
    have := norm_add_le (y - Φ t (Y i t 0 y)) (Φ t (Y i t 0 y)); simpa using this
  linarith

end KineticRiesz.Impl.LaneA.LemEstPicMap
