module

public import KineticRiesz.Impl.LaneA.CharFlow

/-!
# lem:est LE-9a, part 2 (author A): time regularity of a two-time characteristic flow

Generic facts for a two-time flow `Ψ t u` on `I = [0, T_*]` with `Ψ t t = id`, `Ψ u w ∘ Ψ t u = Ψ t w`,
`Ψ t u` continuous, and `∂_u Ψ t u z = ((Ψ t u z).2, E u (Ψ t u z).1)` within `I`, with `‖E u x‖ ≤ B`.
These are exactly the clauses `flow_id`, `flow_comp`, `flow_continuous`, `flow_ode` of `IsCompFlow`
(l.3986-4004), with `E u = ζ S_i + F_u` bounded by LE-9a part 1.

- `vel_norm_le`: `‖(Ψ t w z).2‖ ≤ ‖z.2‖ + B |w - t|`.
- `time_lip`: `‖Ψ t b z - Ψ t a z‖ ≤ (‖z.2‖ + B T_* + B) |b - a|`.
- `continuousOn_back`: `u ↦ Ψ u 0 z` is continuous on `I` (via `Ψ u' 0 = Ψ u 0 ∘ Ψ u' u`).
- `measurable_back`: `(u, z) ↦ Ψ (proj_I u) 0 z` is measurable (Carathéodory).

These give the time measurability of the mean field `u ↦ F_u x` needed for the Liouville theorem
`LaneA.charFlow_measurePreserving` (source "phase-volume preserving", l.3978-3979).
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace KineticRiesz.Impl.LaneA.LemEstBackFlow

open KineticRiesz

variable {d : ℕ} {Tst : ℝ} {Ψ : ℝ → ℝ → Phase d → Phase d} {E : ℝ → Pos d → Pos d} {B : ℝ≥0}

theorem vel_norm_le (hid : ∀ t ∈ Icc (0 : ℝ) Tst, Ψ t t = id)
    (hode : ∀ z, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u ∈ Icc (0 : ℝ) Tst,
      HasDerivWithinAt (fun u' => Ψ t u' z) ((Ψ t u z).2, E u (Ψ t u z).1) (Icc 0 Tst) u)
    (hB : ∀ u ∈ Icc (0 : ℝ) Tst, ∀ x, ‖E u x‖ ≤ B)
    (z : Phase d) {t w : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst) (hw : w ∈ Icc (0 : ℝ) Tst) :
    ‖(Ψ t w z).2‖ ≤ ‖z.2‖ + B * |w - t| := by
  have hd : ∀ u ∈ Icc (0 : ℝ) Tst,
      HasDerivWithinAt (fun u' => (Ψ t u' z).2) (E u (Ψ t u z).1) (Icc 0 Tst) u := fun u hu =>
    LaneA.charFlow_hasDeriv_snd (Φ := Ψ t) (F := E) (fun z' u' hu' => hode z' t ht u' hu') z hu
  have h := (convex_Icc (0 : ℝ) Tst).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun u hu => hB u hu _) ht hw
  rw [hid t ht, id, Real.norm_eq_abs] at h
  have : ‖(Ψ t w z).2‖ ≤ ‖z.2‖ + ‖(Ψ t w z).2 - z.2‖ := by
    have := norm_add_le z.2 ((Ψ t w z).2 - z.2); simpa using this
  linarith

theorem time_lip (hid : ∀ t ∈ Icc (0 : ℝ) Tst, Ψ t t = id)
    (hode : ∀ z, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u ∈ Icc (0 : ℝ) Tst,
      HasDerivWithinAt (fun u' => Ψ t u' z) ((Ψ t u z).2, E u (Ψ t u z).1) (Icc 0 Tst) u)
    (hB : ∀ u ∈ Icc (0 : ℝ) Tst, ∀ x, ‖E u x‖ ≤ B)
    (z : Phase d) {t a b : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst) (ha : a ∈ Icc (0 : ℝ) Tst)
    (hb : b ∈ Icc (0 : ℝ) Tst) :
    ‖Ψ t b z - Ψ t a z‖ ≤ (‖z.2‖ + B * Tst + B) * |b - a| := by
  have hB0 : (0 : ℝ) ≤ B := B.2
  have hbound : ∀ w ∈ Icc (0 : ℝ) Tst,
      ‖((Ψ t w z).2, E w (Ψ t w z).1)‖ ≤ ‖z.2‖ + B * Tst + B := by
    intro w hw
    have h1 := vel_norm_le hid hode hB z ht hw
    have h2 : |w - t| ≤ Tst := abs_sub_le_iff.2 ⟨by linarith [hw.2, ht.1], by linarith [hw.1, ht.2]⟩
    have h3 : (B : ℝ) * |w - t| ≤ B * Tst := mul_le_mul_of_nonneg_left h2 hB0
    have h4 := hB w hw (Ψ t w z).1
    rw [Prod.norm_def, max_le_iff]
    exact ⟨by linarith, by linarith [norm_nonneg z.2, mul_nonneg hB0 (abs_nonneg (w - t))]⟩
  have h := (convex_Icc (0 : ℝ) Tst).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => hode z t ht u hu) hbound ha hb
  rwa [Real.norm_eq_abs] at h

theorem continuousOn_back (hid : ∀ t ∈ Icc (0 : ℝ) Tst, Ψ t t = id)
    (hcomp : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u ∈ Icc (0 : ℝ) Tst, ∀ w ∈ Icc (0 : ℝ) Tst,
      Ψ u w ∘ Ψ t u = Ψ t w)
    (hcont : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u ∈ Icc (0 : ℝ) Tst, Continuous (Ψ t u))
    (hode : ∀ z, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u ∈ Icc (0 : ℝ) Tst,
      HasDerivWithinAt (fun u' => Ψ t u' z) ((Ψ t u z).2, E u (Ψ t u z).1) (Icc 0 Tst) u)
    (hB : ∀ u ∈ Icc (0 : ℝ) Tst, ∀ x, ‖E u x‖ ≤ B) (z : Phase d) :
    ContinuousOn (fun u => Ψ u 0 z) (Icc (0 : ℝ) Tst) := by
  intro u hu
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, hu.1.trans hu.2⟩
  set C : ℝ := ‖z.2‖ + B * Tst + B with hC
  -- `Ψ u' u z → z` as `u' → u` within `I`
  have hlim : Tendsto (fun u' => Ψ u' u z) (𝓝[Icc (0 : ℝ) Tst] u) (𝓝 z) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hc : Tendsto (fun u' : ℝ => C * |u - u'|) (𝓝[Icc (0 : ℝ) Tst] u) (𝓝 (C * |u - u|)) :=
      ((continuous_const.sub continuous_id).abs.const_mul C).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    rw [sub_self, abs_zero, mul_zero] at hc
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hc
    filter_upwards [self_mem_nhdsWithin] with u' hu'
    have h := time_lip hid hode hB z hu' hu' hu
    rw [hid u' hu', id] at h
    exact h
  have hk : Tendsto (fun u' => Ψ u 0 (Ψ u' u z)) (𝓝[Icc (0 : ℝ) Tst] u) (𝓝 (Ψ u 0 z)) :=
    ((hcont u hu 0 h0).tendsto z).comp hlim
  refine hk.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u' hu'
  exact congrFun (hcomp u' hu' u hu 0 h0) z

/-- The backward flow extended by `projIcc`, `(u, z) ↦ Ψ (proj u) 0 z`. -/
@[expose] noncomputable def backExt (Ψ : ℝ → ℝ → Phase d → Phase d) (Tst : ℝ) (hT : 0 ≤ Tst)
    (u : ℝ) (z : Phase d) : Phase d :=
  Ψ (projIcc 0 Tst hT u) 0 z

theorem backExt_of_mem (hT : 0 ≤ Tst) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) Tst) (z : Phase d) :
    backExt Ψ Tst hT u z = Ψ u 0 z := by
  simp only [backExt, projIcc_of_mem hT hu]

theorem measurable_backExt (hT : 0 ≤ Tst) (hid : ∀ t ∈ Icc (0 : ℝ) Tst, Ψ t t = id)
    (hcomp : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u ∈ Icc (0 : ℝ) Tst, ∀ w ∈ Icc (0 : ℝ) Tst,
      Ψ u w ∘ Ψ t u = Ψ t w)
    (hcont : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u ∈ Icc (0 : ℝ) Tst, Continuous (Ψ t u))
    (hode : ∀ z, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u ∈ Icc (0 : ℝ) Tst,
      HasDerivWithinAt (fun u' => Ψ t u' z) ((Ψ t u z).2, E u (Ψ t u z).1) (Icc 0 Tst) u)
    (hB : ∀ u ∈ Icc (0 : ℝ) Tst, ∀ x, ‖E u x‖ ≤ B) :
    Measurable (Function.uncurry (backExt Ψ Tst hT)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, hT⟩
  refine measurable_uncurry_of_continuous_of_measurable (fun z => ?_) (fun u => ?_)
  · have hc := continuousOn_back hid hcomp hcont hode hB z
    exact hc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun u => (projIcc 0 Tst hT u).2
  · exact (hcont _ (projIcc 0 Tst hT u).2 0 h0).measurable

end KineticRiesz.Impl.LaneA.LemEstBackFlow
