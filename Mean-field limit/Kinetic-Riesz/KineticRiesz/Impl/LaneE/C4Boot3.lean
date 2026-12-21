module

public import KineticRiesz.Impl.LaneE.C4Boot2
public import KineticRiesz.Impl.LaneE.C4CutU
public import KineticRiesz.Impl.LaneE.C4FlowLip
public import KineticRiesz.Impl.LaneH.G4b.ExitBasic

/-!
# th:main approximation chain, C4.2 node H2.boot B2 (time part): flow gaps at time `t` (source l.5362-5366)

All hypotheses are on `[0,t]` only (G's Q4 condition C5: the caller supplies them on the bootstrap interval
`[0,(k+1)ρ] ∩ [0,b]` under `gap ≤ 1` there). With the reference phase field `K`-Lipschitz, the cut phase field `K'`-Lipschitz
(`K' = K + 1` under the bootstrap), the field gap `≤ δ(u)` and `ω(u)`-Lipschitz, and second differences of the reference field
`≤ M`, `invFlow_gaps_at` gives `ζ = e^{Kt} ∫₀ᵗ δ` for `‖Zi_t - Yi_t‖` and for the backward characteristics (`bwd_char_gap`),
and `‖DZi_t - DYi_t‖ ≤ e^{Kt} Λ (∫₀ᵗ ω + Mζt)`, `Λ = e^{K't} e^{K't}` (`bwd_cut_lip`; `diff_flow_int_bwd` = the integral form of
C4DiffC1.diff_flow_lip_bwd with time-dependent `ω(r)`, via C4Traj.traj_dist_int_bwd; `norm_fderiv_invFlow_sub_le_int`).
These are the `ζ`, `κ`, `Λ` inputs of C4Boot2.field_gap_c1_static.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open MeasureTheory Set Metric
open scoped NNReal

section Core

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integral form of `diff_flow_lip_bwd` with a time-dependent continuous Lipschitz bound `ω(r)` of the field difference:
`‖(γ_{w'} 0 - γ_w 0) - (η_{w'} 0 - η_w 0)‖ ≤ e^{Lt} ∫₀ᵗ Λ ‖w' - w‖ (ω(u) + Mζ) du` (C4Traj.traj_dist_int_bwd applied to the
first difference against the zero trajectory of `p ↦ V₂(η_{w'} + p) - V₂(η_{w'})`). -/
theorem diff_flow_int_bwd {t : ℝ} (ht : 0 ≤ t) {V₁ V₂ : ℝ → E → E} {L : ℝ≥0} {M Λ ζ : ℝ} {ω : ℝ → ℝ}
    (hωc : Continuous ω) {γ η : E → ℝ → E}
    (hγ : ∀ w, ∀ r ∈ Icc 0 t, HasDerivWithinAt (γ w) (V₁ r (γ w r)) (Icc 0 t) r)
    (hη : ∀ w, ∀ r ∈ Icc 0 t, HasDerivWithinAt (η w) (V₂ r (η w r)) (Icc 0 t) r)
    (hγt : ∀ w, γ w t = w) (hηt : ∀ w, η w t = w)
    (hW : ∀ r ∈ Icc 0 t, ∀ p p', ‖(V₁ r p - V₂ r p) - (V₁ r p' - V₂ r p')‖ ≤ ω r * ‖p - p'‖)
    (hL : ∀ r ∈ Icc 0 t, ∀ p p', ‖V₂ r p - V₂ r p'‖ ≤ L * ‖p - p'‖)
    (hM : ∀ r ∈ Icc 0 t, ∀ p x x', ‖V₂ r (p + x + x') - V₂ r (p + x) - V₂ r (p + x') + V₂ r p‖ ≤ M * ‖x‖ * ‖x'‖)
    (hΛ : ∀ r ∈ Icc 0 t, ∀ w w', ‖γ w r - γ w' r‖ ≤ Λ * ‖w - w'‖)
    (hζ : ∀ r ∈ Icc 0 t, ∀ w, ‖γ w r - η w r‖ ≤ ζ)
    (hM0 : 0 ≤ M) (hω0 : ∀ r ∈ Icc 0 t, 0 ≤ ω r) (w w' : E) :
    ‖(γ w' 0 - γ w 0) - (η w' 0 - η w 0)‖ ≤
      Real.exp (L * t) * ∫ u in (0 : ℝ)..t, Λ * ‖w' - w‖ * (ω u + M * ζ) := by
  set f : ℝ → E := fun r => (γ w' r - γ w r) - (η w' r - η w r) with hf
  have hfd : ∀ r ∈ Icc 0 t, HasDerivWithinAt f
      ((V₁ r (γ w' r) - V₁ r (γ w r)) - (V₂ r (η w' r) - V₂ r (η w r))) (Icc 0 t) r := fun r hr =>
    ((hγ w' r hr).sub (hγ w r hr)).sub ((hη w' r hr).sub (hη w r hr))
  have hV : ∀ r ∈ Icc 0 t, LipschitzWith L (fun p => V₂ r (η w' r + p) - V₂ r (η w' r)) := fun r hr =>
    LipschitzWith.of_dist_le_mul fun p p' => by
      rw [dist_eq_norm, dist_eq_norm]
      have := hL r hr (η w' r + p) (η w' r + p')
      calc ‖(V₂ r (η w' r + p) - V₂ r (η w' r)) - (V₂ r (η w' r + p') - V₂ r (η w' r))‖
          = ‖V₂ r (η w' r + p) - V₂ r (η w' r + p')‖ := by congr 1; abel
        _ ≤ L * ‖(η w' r + p) - (η w' r + p')‖ := this
        _ = L * ‖p - p'‖ := by congr 2; abel
  have h0d : ∀ r ∈ Icc 0 t, HasDerivWithinAt (fun _ : ℝ => (0 : E))
      ((fun r p => V₂ r (η w' r + p) - V₂ r (η w' r)) r ((fun _ : ℝ => (0 : E)) r)) (Icc 0 t) r :=
    fun r _ => by simpa using (hasDerivWithinAt_const r (Icc 0 t) (0 : E))
  have key := traj_dist_int_bwd (V := fun r p => V₂ r (η w' r + p) - V₂ r (η w' r))
    (W := fun r _ => (V₁ r (γ w' r) - V₁ r (γ w r)) - (V₂ r (η w' r) - V₂ r (η w r))) (K := L) (t := t)
    (φ := fun _ => (0 : E)) (ψ := f) (δ := fun u => Λ * ‖w' - w‖ * (ω u + M * ζ)) ht
    (by fun_prop) hV h0d hfd
    (fun r hr => by
      set Z := γ w r
      set Z' := γ w' r
      set Y := η w r
      set Y' := η w' r
      have hX : ‖Z' - Z‖ ≤ Λ * ‖w' - w‖ := hΛ r hr w' w
      have hzy : ‖Z - Y‖ ≤ ζ := hζ r hr w
      have hfr : f r = (Z' - Z) - (Y' - Y) := rfl
      have e : ((V₁ r Z' - V₁ r Z) - (V₂ r Y' - V₂ r Y)) - (V₂ r (Y' + f r) - V₂ r Y') =
          ((V₁ r Z' - V₂ r Z') - (V₁ r Z - V₂ r Z)) +
          (V₂ r (Y + (Z - Y) + (Z' - Z)) - V₂ r (Y + (Z - Y)) - V₂ r (Y + (Z' - Z)) + V₂ r Y) := by
        have h1 : Y + (Z - Y) + (Z' - Z) = Z' := by abel
        have h2 : Y + (Z - Y) = Z := by abel
        have h3 : Y' + f r = Y + (Z' - Z) := by rw [hfr]; abel
        rw [h1, h2, h3]; abel
      show ‖((V₁ r Z' - V₁ r Z) - (V₂ r Y' - V₂ r Y)) - (V₂ r (Y' + f r) - V₂ r Y')‖ ≤
        Λ * ‖w' - w‖ * (ω r + M * ζ)
      rw [e]
      have t1 : ‖(V₁ r Z' - V₂ r Z') - (V₁ r Z - V₂ r Z)‖ ≤ ω r * (Λ * ‖w' - w‖) :=
        (hW r hr Z' Z).trans (mul_le_mul_of_nonneg_left hX (hω0 r hr))
      have t2 : ‖V₂ r (Y + (Z - Y) + (Z' - Z)) - V₂ r (Y + (Z - Y)) - V₂ r (Y + (Z' - Z)) + V₂ r Y‖ ≤
          M * ζ * (Λ * ‖w' - w‖) := by
        refine (hM r hr Y (Z - Y) (Z' - Z)).trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left hzy hM0) hX (norm_nonneg _) (mul_nonneg hM0 ((norm_nonneg _).trans hzy))
      calc _ ≤ ω r * (Λ * ‖w' - w‖) + M * ζ * (Λ * ‖w' - w‖) := (norm_add_le _ _).trans (add_le_add t1 t2)
        _ = Λ * ‖w' - w‖ * (ω r + M * ζ) := by ring)
    (by simp only [hf, hγt, hηt, sub_self])
  simpa [hf] using key

/-- Derivative form: `‖DZi w - DYi w‖ ≤ e^{Lt} Λ (∫₀ᵗ ω + M ζ t)` for `Zi w = γ w 0`, `Yi w = η w 0`. -/
theorem norm_fderiv_invFlow_sub_le_int {t : ℝ} (ht : 0 ≤ t) {V₁ V₂ : ℝ → E → E} {L : ℝ≥0} {M Λ ζ : ℝ}
    {ω : ℝ → ℝ} (hωc : Continuous ω) {γ η : E → ℝ → E}
    (hγ : ∀ w, ∀ r ∈ Icc 0 t, HasDerivWithinAt (γ w) (V₁ r (γ w r)) (Icc 0 t) r)
    (hη : ∀ w, ∀ r ∈ Icc 0 t, HasDerivWithinAt (η w) (V₂ r (η w r)) (Icc 0 t) r)
    (hγt : ∀ w, γ w t = w) (hηt : ∀ w, η w t = w)
    (hW : ∀ r ∈ Icc 0 t, ∀ p p', ‖(V₁ r p - V₂ r p) - (V₁ r p' - V₂ r p')‖ ≤ ω r * ‖p - p'‖)
    (hL : ∀ r ∈ Icc 0 t, ∀ p p', ‖V₂ r p - V₂ r p'‖ ≤ L * ‖p - p'‖)
    (hM : ∀ r ∈ Icc 0 t, ∀ p x x', ‖V₂ r (p + x + x') - V₂ r (p + x) - V₂ r (p + x') + V₂ r p‖ ≤ M * ‖x‖ * ‖x'‖)
    (hΛ : ∀ r ∈ Icc 0 t, ∀ w w', ‖γ w r - γ w' r‖ ≤ Λ * ‖w - w'‖)
    (hζ : ∀ r ∈ Icc 0 t, ∀ w, ‖γ w r - η w r‖ ≤ ζ)
    (hM0 : 0 ≤ M) (hΛ0 : 0 ≤ Λ) (hζ0 : 0 ≤ ζ) (hω0 : ∀ r ∈ Icc 0 t, 0 ≤ ω r) {Zi Yi : E → E}
    (hZi : ∀ w, Zi w = γ w 0) (hYi : ∀ w, Yi w = η w 0) {w : E} (hZd : DifferentiableAt ℝ Zi w)
    (hYd : DifferentiableAt ℝ Yi w) :
    ‖fderiv ℝ Zi w - fderiv ℝ Yi w‖ ≤
      Real.exp (L * t) * (Λ * ((∫ u in (0 : ℝ)..t, ω u) + M * ζ * t)) := by
  have hI0 : 0 ≤ ∫ u in (0 : ℝ)..t, ω u := intervalIntegral.integral_nonneg ht hω0
  refine norm_fderiv_sub_le_of_lip hZd hYd (by positivity) fun w' => ?_
  rw [hZi, hZi, hYi, hYi]
  refine (diff_flow_int_bwd ht hωc hγ hη hγt hηt hW hL hM hΛ hζ hM0 hω0 w w').trans_eq ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hωc.intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
  ring

end Core

variable {d : ℕ}

/-- Phase-field difference `(v, E₁ x) - (v, E₂ x)` inherits the Lipschitz bound of the field gap. -/
theorem phaseField_diff_lip {E₁ E₂ : Pos d → Pos d} {ω : ℝ} (hω0 : 0 ≤ ω)
    (hω : ∀ x x', ‖(E₁ x - E₂ x) - (E₁ x' - E₂ x')‖ ≤ ω * ‖x - x'‖) (p p' : Phase d) :
    ‖((p.2, E₁ p.1) - (p.2, E₂ p.1)) - ((p'.2, E₁ p'.1) - (p'.2, E₂ p'.1))‖ ≤ ω * ‖p - p'‖ := by
  have e : ((p.2, E₁ p.1) - (p.2, E₂ p.1)) - ((p'.2, E₁ p'.1) - (p'.2, E₂ p'.1)) =
      ((0 : Pos d), (E₁ p.1 - E₂ p.1) - (E₁ p'.1 - E₂ p'.1)) := by
    ext <;> simp
  rw [e, Prod.norm_def, norm_zero]
  have h1 : ‖p.1 - p'.1‖ ≤ ‖p - p'‖ := by simpa only [Prod.fst_sub] using norm_fst_le (p - p')
  have := (hω p.1 p'.1).trans (mul_le_mul_of_nonneg_left h1 hω0)
  exact max_le ((norm_nonneg _).trans this) this

/-- Second differences of the phase field `(v, E x)` are those of `E` (the velocity part is linear). -/
theorem phaseField_second_diff {E₂ : Pos d → Pos d} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y a a' : Pos d, ‖E₂ (y + a + a') - E₂ (y + a) - E₂ (y + a') + E₂ y‖ ≤ M * ‖a‖ * ‖a'‖)
    (p x x' : Phase d) :
    ‖((p + x + x').2, E₂ (p + x + x').1) - ((p + x).2, E₂ (p + x).1) - ((p + x').2, E₂ (p + x').1) +
      (p.2, E₂ p.1)‖ ≤ M * ‖x‖ * ‖x'‖ := by
  have e : ((p + x + x').2, E₂ (p + x + x').1) - ((p + x).2, E₂ (p + x).1) - ((p + x').2, E₂ (p + x').1) +
      (p.2, E₂ p.1) =
      ((0 : Pos d), E₂ (p.1 + x.1 + x'.1) - E₂ (p.1 + x.1) - E₂ (p.1 + x'.1) + E₂ p.1) := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.fst_sub, Prod.snd_add]; abel
    · simp only [Prod.snd_add, Prod.snd_sub, Prod.fst_add]
  rw [e, Prod.norm_def, norm_zero]
  have := (hM p.1 x.1 x'.1).trans (mul_le_mul (mul_le_mul_of_nonneg_left (norm_fst_le x) hM0)
    (norm_fst_le x') (norm_nonneg _) (by positivity))
  exact max_le ((norm_nonneg _).trans this) this

/-- Gap of the backward characteristics from `(t, w)` at every intermediate time `r ≤ t`:
`‖Ψ_r(Zi_t w) - Φ_r(Yi_t w)‖ ≤ e^{Kt} ∫₀ᵗ δ` (C4Traj.traj_dist_int_mid; `δ ≥ 0` from the gap bound). -/
theorem bwd_char_gap {s b : ℝ} {f g : ℝ → Phase d → ℝ} {Φ Ψ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) (hΨ : IsSmoothCharFlow s 1 g 0 b Ψ)
    {Yi Zi : ℝ → Phase d → Phase d} (hYi : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, Φ t (Yi t w) = w)
    (hZi : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, Ψ t (Zi t w) = w) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b)
    {K : ℝ≥0} {δ : ℝ → ℝ} (hδc : Continuous δ)
    (hV : ∀ u ∈ Icc (0 : ℝ) t, LipschitzWith K (fun z : Phase d => (z.2, rieszFieldSmooth s (f u) z.1)))
    (hδ : ∀ u ∈ Icc (0 : ℝ) t, ∀ x, ‖rieszFieldSmooth s (g u) x - rieszFieldSmooth s (f u) x‖ ≤ δ u) :
    (∀ r ∈ Icc (0 : ℝ) t, ∀ w, ‖Ψ r (Zi t w) - Φ r (Yi t w)‖ ≤ Real.exp (K * t) * ∫ u in (0 : ℝ)..t, δ u) := by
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
  have hδ0 : ∀ u ∈ Icc (0 : ℝ) t, 0 ≤ δ u := fun u hu => (norm_nonneg _).trans (hδ u hu 0)
  set ζ := Real.exp (K * t) * ∫ u in (0 : ℝ)..t, δ u with hζdef
  have hint : ∀ r ∈ Icc (0 : ℝ) t, 0 ≤ ∫ u in r..t, δ u := fun r hr =>
    intervalIntegral.integral_nonneg hr.2 fun u hu => hδ0 u ⟨hr.1.trans hu.1, hu.2⟩
  have hζ0 : 0 ≤ ζ := mul_nonneg (Real.exp_pos _).le (hint 0 ⟨le_rfl, ht.1⟩)
  -- gap of the backward characteristics at every intermediate time
  have hmid : ∀ r ∈ Icc (0 : ℝ) t, ∀ w, ‖Ψ r (Zi t w) - Φ r (Yi t w)‖ ≤ ζ := by
    intro r hr w
    have key := traj_dist_int_mid (V := fun u (y : Phase d) => (y.2, rieszFieldSmooth s (f u) y.1))
      (W := fun u (y : Phase d) => (y.2, rieszFieldSmooth s (g u) y.1)) (K := K)
      (φ := fun r => Φ r (Yi t w)) (ψ := fun r => Ψ r (Zi t w)) (δ := δ) hr hδc hV
      (hder hΦ' (Yi t w)) (hder hΨ' (Zi t w))
      (fun u hu => by
        have e : ((Ψ u (Zi t w)).2, rieszFieldSmooth s (g u) (Ψ u (Zi t w)).1) -
            ((Ψ u (Zi t w)).2, rieszFieldSmooth s (f u) (Ψ u (Zi t w)).1) =
            ((0 : Pos d), rieszFieldSmooth s (g u) (Ψ u (Zi t w)).1 -
              rieszFieldSmooth s (f u) (Ψ u (Zi t w)).1) := by
          ext <;> simp
        rw [e, Prod.norm_def, norm_zero]
        exact max_le (hδ0 u hu) (hδ u hu (Ψ u (Zi t w)).1))
      (by simp only [hYi t ht w, hZi t ht w])
    refine key.trans ?_
    have hsplit : ∫ u in (0 : ℝ)..t, δ u = (∫ u in (0 : ℝ)..r, δ u) + ∫ u in r..t, δ u :=
      (intervalIntegral.integral_add_adjacent_intervals (hδc.intervalIntegrable _ _)
        (hδc.intervalIntegrable _ _)).symm
    have h0r : 0 ≤ ∫ u in (0 : ℝ)..r, δ u :=
      intervalIntegral.integral_nonneg hr.1 fun u hu => hδ0 u ⟨hu.1, hu.2.trans hr.2⟩
    rw [hζdef, hsplit]
    have hK0 : (0 : ℝ) ≤ K := K.2
    have hexp : Real.exp (K * (t - r)) ≤ Real.exp (K * t) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hr.1]) hK0)
    calc Real.exp (K * (t - r)) * ∫ u in r..t, δ u ≤ Real.exp (K * t) * ∫ u in r..t, δ u :=
          mul_le_mul_of_nonneg_right hexp (hint r hr)
      _ ≤ Real.exp (K * t) * ((∫ u in (0 : ℝ)..r, δ u) + ∫ u in r..t, δ u) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  exact hmid


/-- Backward cut characteristics `w ↦ Ψ r (Zi t w)` are `e^{K't} e^{K't}`-Lipschitz for `r ≤ t` (C4FlowLip). -/
theorem bwd_cut_lip {s b : ℝ} {g : ℝ → Phase d → ℝ} {Ψ : ℝ → Phase d → Phase d}
    (hΨ : IsSmoothCharFlow s 1 g 0 b Ψ) {Zi : ℝ → Phase d → Phase d}
    (hZi : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, Ψ t (Zi t w) = w) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) {K' : ℝ≥0}
    (hV' : ∀ u ∈ Icc (0 : ℝ) t, LipschitzWith K' (fun z : Phase d => (z.2, rieszFieldSmooth s (g u) z.1))) :
    ∀ r ∈ Icc (0 : ℝ) t, ∀ w w', ‖Ψ r (Zi t w) - Ψ r (Zi t w')‖ ≤
      Real.exp (K' * t) * Real.exp (K' * t) * ‖w - w'‖ := by
  have hΨt : IsSmoothCharFlow s 1 g 0 t Ψ := LaneH.G4b.IsSmoothCharFlow.restrict hΨ le_rfl ht.2
  have hZit : ∀ u ∈ Icc (0 : ℝ) t, ∀ w, Ψ u (Zi u w) = w := fun u hu =>
    hZi u (Icc_subset_Icc le_rfl ht.2 hu)
  intro r hr w w'
  have h1 := flow_lip hΨt hV' r hr (Zi t w) (Zi t w')
  have h2 := invflow_lip hΨt hV' hZit t ⟨ht.1, le_rfl⟩ w w'
  have hK0 : (0 : ℝ) ≤ K' := K'.2
  have hr' : Real.exp (K' * r) ≤ Real.exp (K' * t) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hr.2 hK0)
  calc ‖Ψ r (Zi t w) - Ψ r (Zi t w')‖ ≤ ‖Zi t w - Zi t w'‖ * Real.exp (K' * r) := h1
    _ ≤ (‖w - w'‖ * Real.exp (K' * t)) * Real.exp (K' * t) :=
        mul_le_mul h2 hr' (Real.exp_pos _).le (by positivity)
    _ = Real.exp (K' * t) * Real.exp (K' * t) * ‖w - w'‖ := by ring

/-- H2.boot B2, time part (source l.5362-5366): at a time `t ∈ [0,b]`, with all hypotheses on `[0,t]` only (Q4 C5):
reference phase field `K`-Lipschitz, cut phase field `K'`-Lipschitz, field gap `≤ δ(u)` and `ω(u)`-Lipschitz (`ω` continuous),
reference field second differences `≤ M`. Then `ζ = e^{Kt} ∫₀ᵗ δ` bounds `‖Zi_t - Yi_t‖` and the gap of the backward
characteristics at every `r ≤ t`, and `‖DZi_t - DYi_t‖ ≤ e^{Kt} Λ (∫₀ᵗ ω + M ζ t)`, `Λ = e^{K't} e^{K't}` (integral form, as
needed by the Gronwall step B3). -/
theorem invFlow_gaps_at {s b : ℝ} {f g : ℝ → Phase d → ℝ} {Φ Ψ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) (hΨ : IsSmoothCharFlow s 1 g 0 b Ψ)
    {Yi Zi : ℝ → Phase d → Phase d} (hYi : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, Φ t (Yi t w) = w)
    (hZi : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, Ψ t (Zi t w) = w) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b)
    {K K' : ℝ≥0} {δ ω : ℝ → ℝ} {M : ℝ} (hδc : Continuous δ) (hωc : Continuous ω)
    (hω0 : ∀ u ∈ Icc (0 : ℝ) t, 0 ≤ ω u) (hM0 : 0 ≤ M)
    (hV : ∀ u ∈ Icc (0 : ℝ) t, LipschitzWith K (fun z : Phase d => (z.2, rieszFieldSmooth s (f u) z.1)))
    (hV' : ∀ u ∈ Icc (0 : ℝ) t, LipschitzWith K' (fun z : Phase d => (z.2, rieszFieldSmooth s (g u) z.1)))
    (hδ : ∀ u ∈ Icc (0 : ℝ) t, ∀ x, ‖rieszFieldSmooth s (g u) x - rieszFieldSmooth s (f u) x‖ ≤ δ u)
    (hω : ∀ u ∈ Icc (0 : ℝ) t, ∀ x x', ‖(rieszFieldSmooth s (g u) x - rieszFieldSmooth s (f u) x) -
      (rieszFieldSmooth s (g u) x' - rieszFieldSmooth s (f u) x')‖ ≤ ω u * ‖x - x'‖)
    (hM : ∀ u ∈ Icc (0 : ℝ) t, ∀ y a a' : Pos d, ‖rieszFieldSmooth s (f u) (y + a + a') -
      rieszFieldSmooth s (f u) (y + a) - rieszFieldSmooth s (f u) (y + a') + rieszFieldSmooth s (f u) y‖ ≤
        M * ‖a‖ * ‖a'‖) :
    (∀ r ∈ Icc (0 : ℝ) t, ∀ w, ‖Ψ r (Zi t w) - Φ r (Yi t w)‖ ≤ Real.exp (K * t) * ∫ u in (0 : ℝ)..t, δ u) ∧
      (∀ w, ‖Zi t w - Yi t w‖ ≤ Real.exp (K * t) * ∫ u in (0 : ℝ)..t, δ u) ∧
      ∀ w, DifferentiableAt ℝ (Zi t) w → DifferentiableAt ℝ (Yi t) w →
        ‖fderiv ℝ (Zi t) w - fderiv ℝ (Yi t) w‖ ≤
          Real.exp (K * t) * (Real.exp (K' * t) * Real.exp (K' * t) *
            ((∫ u in (0 : ℝ)..t, ω u) + M * (Real.exp (K * t) * ∫ u in (0 : ℝ)..t, δ u) * t)) := by
  have hΦ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) f 0 b Φ := hΦ
  have hΨ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) g 0 b Ψ := hΨ
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 b := Icc_subset_Icc le_rfl ht.2
  have hder : ∀ {h : ℝ → Phase d → ℝ} {Θ : ℝ → Phase d → Phase d},
      IsSmoothCharFlowExt s 1 (fun _ _ => 0) h 0 b Θ → ∀ z, ∀ u ∈ Icc (0 : ℝ) t,
      HasDerivWithinAt (fun r => Θ r z) ((Θ u z).2, rieszFieldSmooth s (h u) (Θ u z).1) (Icc 0 t) u := by
    intro h Θ hΘ z u hu
    have := (hΘ.2 z u (hsub hu)).mono hsub
    simpa only [one_smul, add_zero] using this
  have hmid := bwd_char_gap hΦ hΨ hYi hZi ht hδc hV hδ
  have hδ0 : ∀ u ∈ Icc (0 : ℝ) t, 0 ≤ δ u := fun u hu => (norm_nonneg _).trans (hδ u hu 0)
  have hζ0 : 0 ≤ Real.exp (K * t) * ∫ u in (0 : ℝ)..t, δ u :=
    mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg ht.1 hδ0)
  refine ⟨hmid, fun w => ?_, fun w hZd hYd => ?_⟩
  · have h := hmid 0 ⟨le_rfl, ht.1⟩ w
    rwa [hΦ'.1, hΨ'.1] at h
  have hW : ∀ r ∈ Icc (0 : ℝ) t, ∀ p p' : Phase d,
      ‖((p.2, rieszFieldSmooth s (g r) p.1) - (p.2, rieszFieldSmooth s (f r) p.1)) -
        ((p'.2, rieszFieldSmooth s (g r) p'.1) - (p'.2, rieszFieldSmooth s (f r) p'.1))‖ ≤ ω r * ‖p - p'‖ :=
    fun r hr p p' => phaseField_diff_lip (hω0 r hr) (hω r hr) p p'
  have hL : ∀ r ∈ Icc (0 : ℝ) t, ∀ p p' : Phase d,
      ‖(p.2, rieszFieldSmooth s (f r) p.1) - (p'.2, rieszFieldSmooth s (f r) p'.1)‖ ≤ (K : ℝ) * ‖p - p'‖ :=
    fun r hr p p' => by simpa only [dist_eq_norm] using (hV r hr).dist_le_mul p p'
  have hM' : ∀ r ∈ Icc (0 : ℝ) t, ∀ p x x' : Phase d,
      ‖((p + x + x').2, rieszFieldSmooth s (f r) (p + x + x').1) - ((p + x).2, rieszFieldSmooth s (f r) (p + x).1) -
        ((p + x').2, rieszFieldSmooth s (f r) (p + x').1) + (p.2, rieszFieldSmooth s (f r) p.1)‖ ≤
          M * ‖x‖ * ‖x'‖ :=
    fun r hr p x x' => phaseField_second_diff hM0 (hM r hr) p x x'
  exact norm_fderiv_invFlow_sub_le_int (E := Phase d) (t := t)
    (V₁ := fun u (y : Phase d) => (y.2, rieszFieldSmooth s (g u) y.1))
    (V₂ := fun u (y : Phase d) => (y.2, rieszFieldSmooth s (f u) y.1))
    (L := K) (M := M) (Λ := Real.exp (K' * t) * Real.exp (K' * t)) (ω := ω)
    (ζ := Real.exp (K * t) * ∫ u in (0 : ℝ)..t, δ u)
    (γ := fun w r => Ψ r (Zi t w)) (η := fun w r => Φ r (Yi t w)) ht.1 hωc
    (fun w => hder hΨ' (Zi t w)) (fun w => hder hΦ' (Yi t w))
    (fun w => hZi t ht w) (fun w => hYi t ht w) hW hL hM' (bwd_cut_lip hΨ hZi ht hV') hmid hM0
    (by positivity) hζ0 hω0 (Zi := Zi t) (Yi := Yi t) (fun w => (hΨ'.1 _).symm) (fun w => (hΦ'.1 _).symm) hZd hYd

end KineticRiesz.Impl.LaneE.C4
