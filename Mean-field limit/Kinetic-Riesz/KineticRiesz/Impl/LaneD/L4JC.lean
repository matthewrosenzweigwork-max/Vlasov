module

public import KineticRiesz.Impl.LaneD.ABound
public import KineticRiesz.Impl.LaneD.L4Wt
public import KineticRiesz.Impl.LaneD.SpatialDecay
public import KineticRiesz.Impl.LaneD.LocalLimitJC
public import KineticRiesz.Impl.LaneD.LocalLimitTransport
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# lem:local, node L4 (L4JC): uniform decay and joint continuity of a transported density (lane D)

Source: proof of lem:local, l.9700-9706. The bootstrap and the Gronwall closure need `t ↦ wq(ρ_t)` to be continuous
(`L4Mol.continuousOn_wq`), so `(t, x) ↦ D^m ρ_t(x)` must be jointly continuous. Here `ρ_t` is the density of
`f_t = f₀ ∘ Yi_t`. `flow_smooth` gives joint continuity of `D^j Y`, but not of `D^j Yi`.
Route: let `f₀` be smooth and rapidly decreasing, with `‖D^j Yi_t‖` bounded on `[0, T]` and backward weight
`1 + ‖z‖ ≤ W (1 + ‖Yi_t z‖)`. Then
- `transport_decay`: `f_t` has the frozen decay form uniformly in `t ∈ [0, T]` (ABound);
- `jc_transport`: `f_t` is Lipschitz in time (`∂_t f = -D f · H` along the flow, LocalLimitTransport). The clamped
  family `f_{proj t}` therefore has jointly continuous state derivatives (`continuous_iteratedFDeriv_of_lip`).
Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz

namespace KineticRiesz.Impl.LaneD.L4JC

open KineticRiesz.Impl.LaneD.ABound KineticRiesz.Impl.LaneD.SpatialDecay
  KineticRiesz.Impl.LaneD.L4Wt KineticRiesz.Impl.LaneD.LocalLimit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The frozen decay form gives the weighted form `‖D^i f y‖ ≤ A₀ (1 + ‖y‖)^{-L}` for `i ≤ n`. -/
theorem weighted_of_decay {f : E → ℝ}
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f z‖ ≤ C) (n L : ℕ) :
    ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ i, i ≤ n → ∀ y,
      ‖iteratedFDeriv ℝ i f y‖ ≤ A₀ * (1 + ‖y‖) ^ (-(L : ℝ)) := by
  choose C hC using hdec
  set A₀ : ℝ := ∑ i ∈ Finset.range (n + 1), 2 ^ L * (|C i 0| + |C i L|) with hA₀
  have hA₀0 : 0 ≤ A₀ := Finset.sum_nonneg fun i _ => by positivity
  refine ⟨A₀, hA₀0, fun i hi y => ?_⟩
  have hp : 0 < 1 + ‖y‖ := by positivity
  have h0 : ‖iteratedFDeriv ℝ i f y‖ ≤ |C i 0| := by
    have := hC i 0 y; simp only [pow_zero, one_mul] at this; exact this.trans (le_abs_self _)
  have hL : ‖y‖ ^ L * ‖iteratedFDeriv ℝ i f y‖ ≤ |C i L| := (hC i L y).trans (le_abs_self _)
  have hw : (1 + ‖y‖) ^ L * ‖iteratedFDeriv ℝ i f y‖ ≤ A₀ := by
    calc (1 + ‖y‖) ^ L * ‖iteratedFDeriv ℝ i f y‖
        ≤ 2 ^ L * (1 + ‖y‖ ^ L) * ‖iteratedFDeriv ℝ i f y‖ :=
          mul_le_mul_of_nonneg_right (one_add_pow_le L (norm_nonneg y)) (norm_nonneg _)
      _ = 2 ^ L * (‖iteratedFDeriv ℝ i f y‖ + ‖y‖ ^ L * ‖iteratedFDeriv ℝ i f y‖) := by ring
      _ ≤ 2 ^ L * (|C i 0| + |C i L|) := by gcongr
      _ ≤ A₀ := Finset.single_le_sum (f := fun i => 2 ^ L * (|C i 0| + |C i L|))
          (fun j _ => by positivity) (Finset.mem_range.2 (by omega))
  have hpow : 0 < (1 + ‖y‖) ^ L := pow_pos hp L
  rw [Real.rpow_neg hp.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpow, mul_comm]
  exact hw

omit [NormedSpace ℝ E] in
theorem norm_pow_mul_rpow_neg_le (z : E) (L : ℕ) : ‖z‖ ^ L * (1 + ‖z‖) ^ (-(L : ℝ)) ≤ 1 := by
  have hp : 0 < 1 + ‖z‖ := by positivity
  rw [Real.rpow_neg hp.le, Real.rpow_natCast, ← div_eq_mul_inv, div_le_one (pow_pos hp L)]
  exact pow_le_pow_left₀ (norm_nonneg z) (by linarith) L

variable {d : ℕ}

/-- Uniform decay of `f₀ ∘ Yi_t` on `[0, T]` in the frozen form. -/
theorem transport_decay {f₀ : Phase d → ℝ} (hf₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀)
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f₀ z‖ ≤ C)
    {Yi : ℝ → Phase d → Phase d} {T W : ℝ} (hW : 0 < W)
    (hYis : ∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Yi t))
    (hYib : ∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ z, ‖iteratedFDeriv ℝ j (Yi t) z‖ ≤ C)
    (hwt : ∀ t ∈ Icc 0 T, ∀ z, 1 + ‖z‖ ≤ W * (1 + ‖Yi t z‖)) :
    ∀ k L : ℕ, ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f₀ ∘ Yi t) z‖ ≤ C := by
  intro k L
  obtain ⟨A₀, hA₀, hf⟩ := weighted_of_decay hdec k L
  have hb : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      (1 ≤ j → ∀ t ∈ Icc 0 T, ∀ z, ‖iteratedFDeriv ℝ j (Yi t) z‖ ≤ C) := by
    intro j
    by_cases hj : 1 ≤ j
    · obtain ⟨C, hC⟩ := hYib j hj
      exact ⟨|C|, abs_nonneg _, fun _ t ht z => (hC t ht z).trans (le_abs_self _)⟩
    · exact ⟨0, le_rfl, fun h => absurd h hj⟩
  choose C hC0 hC using hb
  set D : ℝ := 1 + ∑ l ∈ Finset.range (k + 1), C l with hDdef
  have hS0 : 0 ≤ ∑ l ∈ Finset.range (k + 1), C l := Finset.sum_nonneg fun l _ => hC0 l
  have hD1 : 1 ≤ D := by linarith
  refine ⟨k.factorial * (A₀ * W ^ (L : ℝ)) * D ^ k, fun t ht z => ?_⟩
  have hD : ∀ l, 1 ≤ l → l ≤ k → ∀ z, ‖iteratedFDeriv ℝ l (Yi t) z‖ ≤ D ^ l := by
    intro l h1 h2 z
    refine (hC l h1 t ht z).trans ?_
    have hl : C l ≤ D := by
      have := Finset.single_le_sum (f := C) (fun j _ => hC0 j) (Finset.mem_range.2 (by omega : l < k + 1))
      linarith
    exact hl.trans (le_self_pow₀ hD1 (by omega))
  have h := norm_iteratedFDeriv_transport_le hf₀ (hYis t) hA₀ hW (Nat.cast_nonneg L) hf hD
    (hwt t ht) z
  have hw1 := norm_pow_mul_rpow_neg_le z L
  have hc0 : 0 ≤ (k.factorial : ℝ) * (A₀ * W ^ (L : ℝ)) * D ^ k := by positivity
  calc ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f₀ ∘ Yi t) z‖
      ≤ ‖z‖ ^ L * (k.factorial * (A₀ * W ^ (L : ℝ) * (1 + ‖z‖) ^ (-(L : ℝ))) * D ^ k) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = ((k.factorial : ℝ) * (A₀ * W ^ (L : ℝ)) * D ^ k) * (‖z‖ ^ L * (1 + ‖z‖) ^ (-(L : ℝ))) := by
        ring
    _ ≤ (k.factorial : ℝ) * (A₀ * W ^ (L : ℝ)) * D ^ k * 1 := mul_le_mul_of_nonneg_left hw1 hc0
    _ = _ := mul_one _

/-- Time-Lipschitz bound for `f₀ ∘ Yi_t` on `[0, T]`, along the kinetic flow. -/
theorem lip_transport {f₀ : Phase d → ℝ} (hf₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀)
    {Y Yi H : ℝ → Phase d → Phase d} {G : ℝ → Pos d → Pos d} {T a C₀ C₁ : ℝ}
    (hY : ∀ t z, Y t z = z + ∫ r in (0 : ℝ)..t, H r (Y r z))
    (hYc : Continuous (fun p : ℝ × Phase d => Y p.1 p.2))
    (hHc : Continuous (fun p : ℝ × Phase d => H p.1 p.2))
    (hYic : Continuous (fun p : ℝ × Phase d => Yi p.1 p.2))
    (hinv : ∀ t, LeftInverse (Yi t) (Y t) ∧ RightInverse (Yi t) (Y t))
    (hYis : ∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Yi t))
    (hHG : ∀ r p, H r p = (p.2, G r p.1)) (ha : ∀ r ∈ Icc 0 T, ∀ x, ‖G r x‖ ≤ a)
    (h0 : ∀ t ∈ Icc 0 T, ∀ z, ‖iteratedFDeriv ℝ 1 (f₀ ∘ Yi t) z‖ ≤ C₀)
    (h1 : ∀ t ∈ Icc 0 T, ∀ z, ‖z‖ ^ 1 * ‖iteratedFDeriv ℝ 1 (f₀ ∘ Yi t) z‖ ≤ C₁) :
    ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, ∀ z, |f₀ (Yi t z) - f₀ (Yi t' z)| ≤ (C₁ + a * C₀) * |t - t'| := by
  intro t ht t' ht' z
  set u : ℝ → Phase d → ℝ := fun s => f₀ ∘ Yi s with hu
  have hu' : ∀ s w, u s (Y s w) = f₀ w := fun s w => by
    simp only [hu, Function.comp_apply, (hinv s).1 w]
  have hder : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s => u s z)
      (-(fderiv ℝ (u s) z (H s z))) (Icc 0 T) s := fun s _ =>
    (hasDerivAt_of_transport hY hYc hHc hYic (fun s y => (hinv s).2 y) hu'
      (((hf₀.comp (hYis s)).differentiable (by simp)) z)).hasDerivWithinAt
  have hbd : ∀ s ∈ Icc 0 T, ‖-(fderiv ℝ (u s) z (H s z))‖ ≤ C₁ + a * C₀ := by
    intro s hs
    rw [norm_neg]
    have hH : ‖H s z‖ ≤ ‖z‖ + a := by
      rw [hHG, Prod.norm_def]
      refine max_le ?_ ?_
      · linarith [norm_snd_le z, (norm_nonneg _).trans (ha s hs z.1)]
      · linarith [ha s hs z.1, norm_nonneg z]
    have hD : ‖fderiv ℝ (u s) z‖ = ‖iteratedFDeriv ℝ 1 (f₀ ∘ Yi s) z‖ :=
      (norm_iteratedFDeriv_one (𝕜 := ℝ) (f := f₀ ∘ Yi s) (x := z)).symm
    have hD0 := h0 s hs z
    have hD1 := h1 s hs z
    rw [pow_one] at hD1
    have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha s hs z.1)
    calc ‖fderiv ℝ (u s) z (H s z)‖ ≤ ‖fderiv ℝ (u s) z‖ * ‖H s z‖ := (fderiv ℝ (u s) z).le_opNorm _
      _ ≤ ‖fderiv ℝ (u s) z‖ * (‖z‖ + a) := mul_le_mul_of_nonneg_left hH (norm_nonneg _)
      _ = ‖z‖ * ‖fderiv ℝ (u s) z‖ + a * ‖fderiv ℝ (u s) z‖ := by ring
      _ ≤ C₁ + a * C₀ := by rw [hD]; nlinarith
  have h := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd ht' ht
  simpa [Real.norm_eq_abs, hu] using h

/-- Joint continuity on `[0, T] × Phase` of every state derivative of `f₀ ∘ Yi_t`. -/
theorem jc_transport {f₀ : Phase d → ℝ} (hf₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀)
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f₀ z‖ ≤ C)
    {Y Yi H : ℝ → Phase d → Phase d} {G : ℝ → Pos d → Pos d} {T W a : ℝ} (hT : 0 ≤ T) (hW : 0 < W)
    (hY : ∀ t z, Y t z = z + ∫ r in (0 : ℝ)..t, H r (Y r z))
    (hYc : Continuous (fun p : ℝ × Phase d => Y p.1 p.2))
    (hHc : Continuous (fun p : ℝ × Phase d => H p.1 p.2))
    (hYic : Continuous (fun p : ℝ × Phase d => Yi p.1 p.2))
    (hinv : ∀ t, LeftInverse (Yi t) (Y t) ∧ RightInverse (Yi t) (Y t))
    (hYis : ∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Yi t))
    (hYib : ∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ z, ‖iteratedFDeriv ℝ j (Yi t) z‖ ≤ C)
    (hwt : ∀ t ∈ Icc 0 T, ∀ z, 1 + ‖z‖ ≤ W * (1 + ‖Yi t z‖))
    (hHG : ∀ r p, H r p = (p.2, G r p.1)) (ha : ∀ r ∈ Icc 0 T, ∀ x, ‖G r x‖ ≤ a) (j : ℕ) :
    ContinuousOn (fun p : ℝ × Phase d => iteratedFDeriv ℝ j (f₀ ∘ Yi p.1) p.2) (Icc 0 T ×ˢ univ) := by
  have hD := transport_decay hf₀ hdec hW hYis hYib hwt
  obtain ⟨C₀, hC₀⟩ := hD 1 0
  obtain ⟨C₁, hC₁⟩ := hD 1 1
  have hT0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have h0 : ∀ t ∈ Icc 0 T, ∀ z, ‖iteratedFDeriv ℝ 1 (f₀ ∘ Yi t) z‖ ≤ C₀ := fun t ht z => by
    simpa only [pow_zero, one_mul] using hC₀ t ht z
  have hlip := lip_transport hf₀ hY hYc hHc hYic hinv hYis hHG ha h0 hC₁
  have hC₀0 : 0 ≤ C₀ := (norm_nonneg _).trans (h0 0 hT0 0)
  have hC₁0 : 0 ≤ C₁ := le_trans (by simp) (hC₁ 0 hT0 0)
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 0 hT0 0)
  set w : ℝ → Phase d → ℝ := fun t => f₀ ∘ Yi (projIcc 0 T hT t) with hw
  have hs : ∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (w t) := fun t => hf₀.comp (hYis _)
  have hb : ∀ j : ℕ, ∃ C : ℝ, ∀ t z, ‖iteratedFDeriv ℝ j (w t) z‖ ≤ C := fun j => by
    obtain ⟨C, hC⟩ := hD j 0
    exact ⟨C, fun t z => by simpa only [pow_zero, one_mul] using hC _ (projIcc 0 T hT t).2 z⟩
  have hL : ∀ t t' z, |w t z - w t' z| ≤ (C₁ + a * C₀) * |t - t'| := by
    intro t t' z
    refine (hlip _ (projIcc 0 T hT t).2 _ (projIcc 0 T hT t').2 z).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have := (LipschitzWith.projIcc hT).dist_le_mul t t'
    simpa [Subtype.dist_eq, Real.dist_eq] using this
  have hc := continuous_iteratedFDeriv_of_lip hs hb hL j
  refine hc.continuousOn.congr fun p hp => ?_
  have hpr : (projIcc 0 T hT p.1 : ℝ) = p.1 := by rw [projIcc_of_mem hT hp.1]
  simp only [hw, hpr]

end KineticRiesz.Impl.LaneD.L4JC
