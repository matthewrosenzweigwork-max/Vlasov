module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import KineticRiesz.Frozen.Shared.IsSmoothRieszSol
public import KineticRiesz.Frozen.Shared.Phase

/-!
# lem:local L7 (continuation), basic operations on `IsSmoothRieszSol`

The datum `g` enters `IsSmoothRieszSol s κ g a b f` only through `f 0 = g`. So
`IsSmoothRieszSol s κ (f 0) a b f` says "`f` solves the equation on `[a,b]`", also when `0 ∉ [a,b]`.
This file proves four operations on that class:
- changing the datum;
- restricting to a subinterval;
- shifting in time;
- gluing two solutions that agree on a nondegenerate overlap.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneD.LocalCont

open MeasureTheory Set Filter Topology
open KineticRiesz

variable {d : ℕ} {s κ : ℝ}

theorem sol_change_data {g g' : Phase d → ℝ} {a b : ℝ} {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s κ g a b f) (h0 : f 0 = g') : IsSmoothRieszSol s κ g' a b f := by
  unfold IsSmoothRieszSol at *
  exact ⟨hf.smooth, h0, hf.decay, hf.density_integrable, hf.force_integrable, hf.equation⟩

theorem sol_mono {g : Phase d → ℝ} {a b a' b' : ℝ} {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s κ g a b f) (ha : a ≤ a') (hb : b' ≤ b) :
    IsSmoothRieszSol s κ g a' b' f := by
  unfold IsSmoothRieszSol at *
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  refine ⟨hf.smooth.mono (prod_mono hsub subset_rfl), hf.initial, fun k L => ?_,
    fun t ht => hf.density_integrable t (hsub ht), fun t ht => hf.force_integrable t (hsub ht),
    fun t ht z => (hf.equation t (hsub ht) z).mono hsub⟩
  obtain ⟨C, hC⟩ := hf.decay k L
  exact ⟨C, fun t ht => hC t (hsub ht)⟩

/-- Time shift: `t ↦ f (t - δ)` solves on `[a + δ, b + δ]`. -/
theorem sol_shift {g : Phase d → ℝ} {a b : ℝ} (δ : ℝ) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s κ g a b f) :
    IsSmoothRieszSol s κ (f (0 - δ)) (a + δ) (b + δ) (fun t => f (t - δ)) := by
  unfold IsSmoothRieszSol at *
  have hmem : ∀ t ∈ Icc (a + δ) (b + δ), t - δ ∈ Icc a b := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨?_, rfl, fun k L => ?_, fun t ht => hf.density_integrable _ (hmem t ht),
    fun t ht => hf.force_integrable _ (hmem t ht), fun t ht z => ?_⟩
  · have hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × Phase d => (p.1 - δ, p.2)) :=
      by fun_prop
    exact ContDiffOn.comp (t := Icc a b ×ˢ univ) hf.smooth hm.contDiffOn
      (fun p hp => ⟨hmem p.1 hp.1, mem_univ _⟩)
  · obtain ⟨C, hC⟩ := hf.decay k L
    exact ⟨C, fun t ht => hC _ (hmem t ht)⟩
  · have h1 := hf.equation (t - δ) (hmem t ht) z
    have h2 : HasDerivWithinAt (fun u : ℝ => u - δ) 1 (Icc (a + δ) (b + δ)) t :=
      ((hasDerivAt_id t).sub_const δ).hasDerivWithinAt
    have h3 := h1.scomp t h2 (fun u hu => hmem u hu)
    rw [one_smul] at h3
    exact h3

/-- Gluing: `f` on `[a,b]` and `k` on `[c,e]` agree on `[c,b]`, with `c < b`. Then any `F` equal to `f` up
to `b` and to `k` after `b` solves on `[a,e]`. -/
theorem sol_glue {g₁ g₂ : Phase d → ℝ} {a b c e : ℝ} {f k F : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s κ g₁ a b f) (hk : IsSmoothRieszSol s κ g₂ c e k)
    (hcb : c < b) (hfk : ∀ t ∈ Icc c b, f t = k t)
    (hF1 : ∀ t, t ≤ b → F t = f t) (hF2 : ∀ t, b < t → F t = k t) :
    IsSmoothRieszSol s κ (F 0) a e F := by
  have hF2' : ∀ t, c ≤ t → F t = k t := by
    intro t hct
    by_cases htb : t ≤ b
    · rw [hF1 t htb]; exact hfk t ⟨hct, htb⟩
    · exact hF2 t (lt_of_not_ge htb)
  unfold IsSmoothRieszSol at *
  refine ⟨?_, rfl, fun j L => ?_, fun t ht x => ?_, fun t ht x => ?_, fun t ht z => ?_⟩
  · refine contDiffOn_of_locally_contDiffOn fun p hp => ?_
    by_cases hpb : p.1 < b
    · refine ⟨Iio b ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨hpb, mem_univ _⟩, ?_⟩
      refine (hf.smooth.mono ?_).congr ?_
      · rintro q ⟨⟨hq1, -⟩, hq2, -⟩
        exact ⟨⟨hq1.1, le_of_lt hq2⟩, mem_univ _⟩
      · rintro q ⟨-, hq2, -⟩
        show F q.1 q.2 = f q.1 q.2
        rw [hF1 q.1 (le_of_lt hq2)]
    · have hpc : c < p.1 := lt_of_lt_of_le hcb (not_lt.1 hpb)
      refine ⟨Ioi c ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨hpc, mem_univ _⟩, ?_⟩
      refine (hk.smooth.mono ?_).congr ?_
      · rintro q ⟨⟨hq1, -⟩, hq2, -⟩
        exact ⟨⟨le_of_lt hq2, hq1.2⟩, mem_univ _⟩
      · rintro q ⟨-, hq2, -⟩
        show F q.1 q.2 = k q.1 q.2
        rw [hF2' q.1 (le_of_lt hq2)]
  · obtain ⟨C₁, hC₁⟩ := hf.decay j L
    obtain ⟨C₂, hC₂⟩ := hk.decay j L
    refine ⟨max C₁ C₂, fun t ht z i hi => ?_⟩
    by_cases htb : t ≤ b
    · rw [hF1 t htb]
      exact (hC₁ t ⟨ht.1, htb⟩ z i hi).trans (le_max_left _ _)
    · have hct : c ≤ t := le_of_lt (lt_of_lt_of_le hcb (le_of_lt (not_le.1 htb)))
      rw [hF2' t hct]
      exact (hC₂ t ⟨hct, ht.2⟩ z i hi).trans (le_max_right _ _)
  · by_cases htb : t ≤ b
    · rw [hF1 t htb]; exact hf.density_integrable t ⟨ht.1, htb⟩ x
    · have hct : c ≤ t := le_of_lt (lt_of_lt_of_le hcb (le_of_lt (not_le.1 htb)))
      rw [hF2' t hct]; exact hk.density_integrable t ⟨hct, ht.2⟩ x
  · by_cases htb : t ≤ b
    · rw [hF1 t htb]; exact hf.force_integrable t ⟨ht.1, htb⟩ x
    · have hct : c ≤ t := le_of_lt (lt_of_lt_of_le hcb (le_of_lt (not_le.1 htb)))
      rw [hF2' t hct]; exact hk.force_integrable t ⟨hct, ht.2⟩ x
  · by_cases htb : t < b
    · have hnhds : Icc a b ∈ 𝓝[Icc a e] t :=
        mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, htb, fun q hq => ⟨hq.2.1, le_of_lt hq.1⟩⟩
      have h := (hf.equation t ⟨ht.1, le_of_lt htb⟩ z).mono_of_mem_nhdsWithin hnhds
      have hev : (fun u => F u z) =ᶠ[𝓝[Icc a e] t] (fun u => f u z) := by
        filter_upwards [mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, htb, fun q hq => hq.1⟩] with u hu
        rw [hF1 u (le_of_lt hu)]
      rw [hF1 t (le_of_lt htb)]
      exact h.congr_of_eventuallyEq hev (by rw [hF1 t (le_of_lt htb)])
    · have hct : c < t := lt_of_lt_of_le hcb (not_lt.1 htb)
      have hnhds : Icc c e ∈ 𝓝[Icc a e] t :=
        mem_nhdsWithin.2 ⟨Ioi c, isOpen_Ioi, hct, fun q hq => ⟨le_of_lt hq.1, hq.2.2⟩⟩
      have h := (hk.equation t ⟨le_of_lt hct, ht.2⟩ z).mono_of_mem_nhdsWithin hnhds
      have hev : (fun u => F u z) =ᶠ[𝓝[Icc a e] t] (fun u => k u z) := by
        filter_upwards [mem_nhdsWithin.2 ⟨Ioi c, isOpen_Ioi, hct, fun q hq => hq.1⟩] with u hu
        rw [hF2' u (le_of_lt hu)]
      rw [hF2' t (le_of_lt hct)]
      exact h.congr_of_eventuallyEq hev (by rw [hF2' t (le_of_lt hct)])

/-- Each time slice of a solution is a smooth function. -/
theorem sol_slice_contDiff {g : Phase d → ℝ} {a b : ℝ} {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s κ g a b f) {t : ℝ} (ht : t ∈ Icc a b) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f t) := by
  unfold IsSmoothRieszSol at hf
  have hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : Phase d => (t, z)) :=
    by fun_prop
  have := ContDiffOn.comp (s := (univ : Set (Phase d))) (t := Icc a b ×ˢ univ) hf.smooth hm.contDiffOn
    (fun z _ => ⟨ht, mem_univ _⟩)
  exact contDiffOn_univ.1 this

end KineticRiesz.Impl.LaneD.LocalCont
