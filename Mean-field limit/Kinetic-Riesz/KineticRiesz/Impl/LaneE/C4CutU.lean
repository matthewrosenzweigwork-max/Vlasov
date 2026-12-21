module

public import KineticRiesz.Impl.LaneE.C4Traj
public import KineticRiesz.Frozen.Shared.IsSmoothCharFlow

/-!
# th:main approximation chain, C4.1 node H1.b: eq:cutU (source l.5323-5326)

`‖U_t - F_t‖_∞ ≤ C_T ∫₀ᵗ ‖E^B_u - E_u‖_∞ du`: with `F_t = F₀ ∘ Yi_t` and `U_t = F₀ ∘ Zi_t` (C4Cut.flow_rep / cut_transport),
the two backward characteristics from `(t, w)` are compared by the integral Gronwall bound C4Traj.traj_dist_int_bwd
(`K` = Lipschitz constant of the reference phase field `(v, E_u(x))`), and `F₀` is Lipschitz.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open Set MeasureTheory
open scoped NNReal

variable {d : ℕ}

/-- eq:cutU, flow part: the backward characteristics of two smooth characteristic flows from the same point at time `t`
differ at time `0` by at most `e^{Kt} ∫₀ᵗ δ`, where `K` is a Lipschitz constant of the first phase field and `δ` bounds the
field difference along the second backward characteristic (e.g. its sup over a ball containing it). `Yi`, `Zi` are any right inverses of `Φ_t`, `Ψ_t` on `[0,b]` (e.g. those of `flow_rep`). -/
theorem cutU_flow {s : ℝ} {b : ℝ} {f g : ℝ → Phase d → ℝ} {Φ Ψ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) (hΨ : IsSmoothCharFlow s 1 g 0 b Ψ)
    {Yi Zi : ℝ → Phase d → Phase d} (hYi : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, Φ t (Yi t w) = w)
    (hZi : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, Ψ t (Zi t w) = w) {K : ℝ≥0} {δ : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) b) (hδc : Continuous δ)
    (hV : ∀ u ∈ Icc (0 : ℝ) t,
      LipschitzWith K (fun z : Phase d => (z.2, rieszFieldSmooth s (f u) z.1)))
    (w : Phase d)
    (hδ : ∀ u ∈ Icc (0 : ℝ) t, ‖rieszFieldSmooth s (g u) (Ψ u (Zi t w)).1 -
      rieszFieldSmooth s (f u) (Ψ u (Zi t w)).1‖ ≤ δ u) :
    ‖Zi t w - Yi t w‖ ≤ Real.exp (K * t) * ∫ u in (0 : ℝ)..t, δ u := by
  have hΦ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) f 0 b Φ := hΦ
  have hΨ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) g 0 b Ψ := hΨ
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 b := Icc_subset_Icc le_rfl ht.2
  have hder : ∀ {h : ℝ → Phase d → ℝ} {Θ : ℝ → Phase d → Phase d},
      IsSmoothCharFlowExt s 1 (fun _ _ => 0) h 0 b Θ → ∀ z, ∀ u ∈ Icc (0 : ℝ) t,
      HasDerivWithinAt (fun r => Θ r z) ((fun u (y : Phase d) => (y.2, rieszFieldSmooth s (h u) y.1)) u (Θ u z))
        (Icc 0 t) u := by
    intro h Θ hΘ z u hu
    have := (hΘ.2 z u (hsub hu)).mono hsub
    simpa only [one_smul, add_zero] using this
  have key := traj_dist_int_bwd (V := fun u (y : Phase d) => (y.2, rieszFieldSmooth s (f u) y.1))
    (W := fun u (y : Phase d) => (y.2, rieszFieldSmooth s (g u) y.1)) (K := K) (t := t)
    (φ := fun r => Φ r (Yi t w)) (ψ := fun r => Ψ r (Zi t w)) (δ := δ) ht.1 hδc hV
    (hder hΦ' (Yi t w)) (hder hΨ' (Zi t w))
    (fun u hu => by
      have e : ((Ψ u (Zi t w)).2, rieszFieldSmooth s (g u) (Ψ u (Zi t w)).1) -
          ((Ψ u (Zi t w)).2, rieszFieldSmooth s (f u) (Ψ u (Zi t w)).1) =
          ((0 : Pos d), rieszFieldSmooth s (g u) (Ψ u (Zi t w)).1 -
            rieszFieldSmooth s (f u) (Ψ u (Zi t w)).1) := by
        ext <;> simp
      rw [e, Prod.norm_def, norm_zero]
      exact max_le ((norm_nonneg _).trans (hδ u hu)) (hδ u hu))
    (by simp only [hYi t ht w, hZi t ht w])
  simpa only [hΦ'.1, hΨ'.1] using key

/-- eq:cutU: `|F₀(Zi_t w) - F₀(Yi_t w)| ≤ Lip(F₀) e^{Kt} ∫₀ᵗ δ`, i.e. `‖U_t - F_t‖_∞ ≤ C_T ∫₀ᵗ ‖E^B_u - E_u‖_∞ du`
with `U_t = F₀ ∘ Zi_t` and `F_t = F₀ ∘ Yi_t` (`flow_rep`, `cut_transport`). -/
theorem cutU_le {s : ℝ} {b : ℝ} {f g : ℝ → Phase d → ℝ} {Φ Ψ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) (hΨ : IsSmoothCharFlow s 1 g 0 b Ψ)
    {Yi Zi : ℝ → Phase d → Phase d} (hYi : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, Φ t (Yi t w) = w)
    (hZi : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, Ψ t (Zi t w) = w) {F₀ : Phase d → ℝ} {L : ℝ≥0}
    (hF₀ : LipschitzWith L F₀) {K : ℝ≥0} {δ : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) b) (hδc : Continuous δ)
    (hV : ∀ u ∈ Icc (0 : ℝ) t,
      LipschitzWith K (fun z : Phase d => (z.2, rieszFieldSmooth s (f u) z.1)))
    (w : Phase d)
    (hδ : ∀ u ∈ Icc (0 : ℝ) t, ‖rieszFieldSmooth s (g u) (Ψ u (Zi t w)).1 -
      rieszFieldSmooth s (f u) (Ψ u (Zi t w)).1‖ ≤ δ u) :
    |F₀ (Zi t w) - F₀ (Yi t w)| ≤ L * (Real.exp (K * t) * ∫ u in (0 : ℝ)..t, δ u) := by
  have h1 := hF₀.dist_le_mul (Zi t w) (Yi t w)
  rw [Real.dist_eq, dist_eq_norm] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (cutU_flow hΦ hΨ hYi hZi ht hδc hV w hδ) L.2)

end KineticRiesz.Impl.LaneE.C4
