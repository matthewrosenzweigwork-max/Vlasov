module

public import Mathlib.Analysis.ODE.Gronwall
public import KineticRiesz.Frozen.Shared.IsSmoothCharFlow

/-!
# th:main approximation chain, C4.2 node H2.lip: Lipschitz bounds for the flow and its inverse (source l.5362-5364)

"The flow and inverse flow have uniformly bounded first derivatives on this interval." In Lipschitz form: for a `K`-Lipschitz
phase field `(v, E_u(x))` on `[0,b]`, `Φ_t` and every right inverse `Yi_t` are `e^{Kt}`-Lipschitz (Mathlib's
`dist_le_of_trajectories_ODE_of_mem`, forward and on the time-reflected backward characteristics). Under the H2 bootstrap
`‖∇(E^B - E)‖ ≤ 1` the constant `K` is uniform in the cut.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open MeasureTheory Set Metric Filter
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Gronwall for two trajectories of one `K`-Lipschitz field on `[0,t]`, in the `Icc`-derivative form. -/
theorem traj_lip {V : ℝ → E → E} {K : ℝ≥0} {t : ℝ} {φ ψ : ℝ → E}
    (hV : ∀ u ∈ Icc 0 t, LipschitzWith K (V u))
    (hφ : ∀ u ∈ Icc 0 t, HasDerivWithinAt φ (V u (φ u)) (Icc 0 t) u)
    (hψ : ∀ u ∈ Icc 0 t, HasDerivWithinAt ψ (V u (ψ u)) (Icc 0 t) u) (ht : 0 ≤ t) :
    ‖φ t - ψ t‖ ≤ ‖φ 0 - ψ 0‖ * Real.exp (K * t) := by
  have hIci : ∀ {χ : ℝ → E}, (∀ u ∈ Icc 0 t, HasDerivWithinAt χ (V u (χ u)) (Icc 0 t) u) →
      ∀ u ∈ Ico 0 t, HasDerivWithinAt χ (V u (χ u)) (Ici u) u := fun hχ u hu =>
    (hχ u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hu.2) (Icc_subset_Icc_left hu.1))
  have hc : ∀ {χ : ℝ → E}, (∀ u ∈ Icc 0 t, HasDerivWithinAt χ (V u (χ u)) (Icc 0 t) u) →
      ContinuousOn χ (Icc 0 t) := fun hχ u hu => (hχ u hu).continuousWithinAt
  have h := dist_le_of_trajectories_ODE_of_mem (v := V) (s := fun _ => univ) (K := K)
    (fun u hu => (hV u (Ico_subset_Icc_self hu)).lipschitzOnWith) (hc hφ) (hIci hφ)
    (fun _ _ => mem_univ _) (hc hψ) (hIci hψ) (fun _ _ => mem_univ _) le_rfl t ⟨ht, le_rfl⟩
  simpa only [dist_eq_norm, sub_zero] using h

end KineticRiesz.Impl.LaneE.C4

namespace KineticRiesz.Impl.LaneE.C4

open MeasureTheory Set Metric
open scoped NNReal

variable {d : ℕ}

/-- H2.lip, forward flow: `‖Φ_t z - Φ_t z'‖ ≤ e^{Kt} ‖z - z'‖` for a `K`-Lipschitz phase field. -/
theorem flow_lip {s b : ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {K : ℝ≥0}
    (hV : ∀ u ∈ Icc (0 : ℝ) b,
      LipschitzWith K (fun z : Phase d => (z.2, rieszFieldSmooth s (f u) z.1))) :
    ∀ t ∈ Icc (0 : ℝ) b, ∀ z z', ‖Φ t z - Φ t z'‖ ≤ ‖z - z'‖ * Real.exp (K * t) := by
  have hΦ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) f 0 b Φ := hΦ
  intro t ht z z'
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 b := Icc_subset_Icc le_rfl ht.2
  have hder : ∀ y, ∀ u ∈ Icc (0 : ℝ) t, HasDerivWithinAt (fun r => Φ r y)
      ((fun u (w : Phase d) => (w.2, rieszFieldSmooth s (f u) w.1)) u (Φ u y)) (Icc 0 t) u :=
    fun y u hu => by simpa only [one_smul, add_zero] using (hΦ'.2 y u (hsub hu)).mono hsub
  have h := traj_lip (V := fun u (w : Phase d) => (w.2, rieszFieldSmooth s (f u) w.1)) (K := K)
    (fun u hu => hV u (hsub hu)) (hder z) (hder z') ht.1
  simpa only [hΦ'.1] using h

/-- H2.lip, inverse flow: any right inverse `Yi_t` of `Φ_t` is `e^{Kt}`-Lipschitz (backward characteristics). -/
theorem invflow_lip {s b : ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {K : ℝ≥0}
    (hV : ∀ u ∈ Icc (0 : ℝ) b,
      LipschitzWith K (fun z : Phase d => (z.2, rieszFieldSmooth s (f u) z.1)))
    {Yi : ℝ → Phase d → Phase d} (hYi : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, Φ t (Yi t w) = w) :
    ∀ t ∈ Icc (0 : ℝ) b, ∀ w w', ‖Yi t w - Yi t w'‖ ≤ ‖w - w'‖ * Real.exp (K * t) := by
  have hΦ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) f 0 b Φ := hΦ
  intro t ht w w'
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 b := Icc_subset_Icc le_rfl ht.2
  have hmap : MapsTo (fun σ : ℝ => t - σ) (Icc 0 t) (Icc 0 t) := fun σ hσ =>
    ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  have hder : ∀ y, ∀ σ ∈ Icc (0 : ℝ) t, HasDerivWithinAt (fun σ => Φ (t - σ) y)
      ((fun σ (w : Phase d) => -((w.2, rieszFieldSmooth s (f (t - σ)) w.1) : Phase d)) σ
        (Φ (t - σ) y)) (Icc 0 t) σ := fun y σ hσ => by
    have h0 : HasDerivWithinAt (fun r => Φ r y)
        (((Φ (t - σ) y).2, rieszFieldSmooth s (f (t - σ)) (Φ (t - σ) y).1) : Phase d)
        (Icc 0 t) (t - σ) := by
      simpa only [one_smul, add_zero] using (hΦ'.2 y (t - σ) (hsub (hmap hσ))).mono hsub
    have h1 := h0.scomp σ (((hasDerivAt_id σ).const_sub t).hasDerivWithinAt) hmap
    simpa [Function.comp_def] using h1
  have hV' : ∀ σ ∈ Icc (0 : ℝ) t, LipschitzWith K
      ((fun σ (w : Phase d) => -((w.2, rieszFieldSmooth s (f (t - σ)) w.1) : Phase d)) σ) :=
    fun σ hσ => LipschitzWith.of_dist_le_mul fun x y => by
      simp only [dist_neg_neg]; exact (hV (t - σ) (hsub (hmap hσ))).dist_le_mul x y
  have h := traj_lip hV' (hder (Yi t w)) (hder (Yi t w')) ht.1
  simpa only [sub_self, sub_zero, hΦ'.1, hYi t ht] using h

end KineticRiesz.Impl.LaneE.C4
