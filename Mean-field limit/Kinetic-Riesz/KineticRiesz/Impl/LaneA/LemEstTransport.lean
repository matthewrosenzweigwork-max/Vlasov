module

public import KineticRiesz.Impl.LaneA.LemEstFlowC1
public import KineticRiesz.Impl.LaneA.BumpIdent

/-!
# lem:est LE-9a, clause (D) (author A): transport of `h_{i,t} = h ∘ Ψ_{i,t,0}`

For a comparison flow `Ψ` in `IsCompFlow` (l.3986-4004), bump data `BumpWith q hq c h f₀` (l.3737-3741) and a
cutoff in `IsCompCutoff`, the map `(t, z) ↦ h (Ψ_{i,t,0} z)` has, at every `(t, z)` with `t ∈ [0, T_*]`, the
Fréchet derivative within `[0, T_*] × Phase d`
`(τ, ξ) ↦ D h_{i,t}(z) ξ - τ D h_{i,t}(z) (v, ζ S_i + F_t)`,
i.e. `∂_t h_{i,t} = -D h_{i,t} · (v, ζ S_i + F_t)` jointly in `(t, z)` (TC-2 (D), interface 691c2ce7).

Route (no time regularity of the field is used).
- `disp_lip`: for a flow with `K`-Lipschitz velocity fields and `L`-Lipschitz maps, the displacement
  `a ↦ Φ_{s,r} a - a` is `K L |r - s|`-Lipschitz (mean value inequality on `u ↦ Φ_{s,u} a - Φ_{s,u} b`).
- `time_isLittleO`: `Φ_{t',t} z - z + (t' - t) V_t z = o(t' - t)`. With `a = Φ_{t',t} z` one has
  `Φ_{t,t'} a = z` (`flow_comp`, `flow_id`), so this is `-(Φ_{t,t'} z - z - (t'-t) V_t z)` (the ODE at `u = t`)
  minus a displacement difference of size `K L |a - z| |t' - t| = O((t' - t)²)`.
- `hasFDerivWithinAt_back`: joint derivative of `(t', z') ↦ Φ_{t',t} z'` at `(t, z)`.
- `compFlow_transport`: `h ∘ Ψ_{i,t',0} = (h ∘ Ψ_{i,t,0}) ∘ Ψ_{i,t',t}` on `[0,T_*]` and the chain rule, with
  `Ψ_{i,t,0}` `C¹` (`LemEstFlowC1.compFlow_C1`) and `h` smooth.
-/

set_option autoImplicit false

public section

open Set Filter Topology Asymptotics
open scoped NNReal

namespace KineticRiesz.Impl.LaneA.LemEstTransport

open KineticRiesz KineticRiesz.LaneF

section Generic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Tst : ℝ} {Φ : ℝ → ℝ → X → X}
  {V : ℝ → X → X}

/-- The displacement `a ↦ Φ_{s,r} a - a` of a flow with Lipschitz fields is `K L |r - s|`-Lipschitz. -/
theorem disp_lip (hid : ∀ t ∈ Icc (0 : ℝ) Tst, Φ t t = id)
    (hode : ∀ z, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u ∈ Icc (0 : ℝ) Tst,
      HasDerivWithinAt (fun u' => Φ t u' z) (V u (Φ t u z)) (Icc 0 Tst) u)
    {K L : ℝ} (hK : 0 ≤ K)
    (hVL : ∀ u ∈ Icc (0 : ℝ) Tst, ∀ a b, ‖V u a - V u b‖ ≤ K * ‖a - b‖)
    (hΦL : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u ∈ Icc (0 : ℝ) Tst, ∀ a b, ‖Φ t u a - Φ t u b‖ ≤ L * ‖a - b‖)
    {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) Tst) (hr : r ∈ Icc (0 : ℝ) Tst) (a b : X) :
    ‖(Φ s r a - a) - (Φ s r b - b)‖ ≤ K * L * ‖a - b‖ * |r - s| := by
  have hf : ∀ u ∈ Icc (0 : ℝ) Tst, HasDerivWithinAt (fun u' => Φ s u' a - Φ s u' b)
      ((fun u => V u (Φ s u a) - V u (Φ s u b)) u) (Icc 0 Tst) u := fun u hu =>
    (hode a s hs u hu).sub (hode b s hs u hu)
  have hb : ∀ u ∈ Icc (0 : ℝ) Tst, ‖(fun u => V u (Φ s u a) - V u (Φ s u b)) u‖ ≤ K * L * ‖a - b‖ :=
    fun u hu => by
      refine (hVL u hu _ _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hΦL s hs u hu a b) hK
  have h := (convex_Icc (0 : ℝ) Tst).norm_image_sub_le_of_norm_hasDerivWithin_le hf hb hs hr
  rw [hid s hs, Real.norm_eq_abs] at h
  have e : (Φ s r a - a) - (Φ s r b - b) = (Φ s r a - Φ s r b) - (id a - id b) := by
    simp only [id]; abel
  rw [e]
  exact h

/-- Time derivative of the backward map at the base time: `Φ_{t',t} z - z + (t' - t) V_t z = o(t' - t)`. -/
theorem time_isLittleO (hid : ∀ t ∈ Icc (0 : ℝ) Tst, Φ t t = id)
    (hcomp : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u ∈ Icc (0 : ℝ) Tst, ∀ w ∈ Icc (0 : ℝ) Tst,
      Φ u w ∘ Φ t u = Φ t w)
    (hode : ∀ z, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u ∈ Icc (0 : ℝ) Tst,
      HasDerivWithinAt (fun u' => Φ t u' z) (V u (Φ t u z)) (Icc 0 Tst) u)
    {K L C : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hVL : ∀ u ∈ Icc (0 : ℝ) Tst, ∀ a b, ‖V u a - V u b‖ ≤ K * ‖a - b‖)
    (hΦL : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u ∈ Icc (0 : ℝ) Tst, ∀ a b, ‖Φ t u a - Φ t u b‖ ≤ L * ‖a - b‖)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst) (z : X)
    (htime : ∀ t' ∈ Icc (0 : ℝ) Tst, ‖Φ t' t z - z‖ ≤ C * |t' - t|) :
    (fun t' => Φ t' t z - z + (t' - t) • V t z) =o[𝓝[Icc 0 Tst] t] (fun t' => t' - t) := by
  have h1 := (hode z t ht t ht).isLittleO
  rw [hid t ht] at h1
  simp only [id] at h1
  have h2 : (fun t' => (Φ t t' (Φ t' t z) - Φ t' t z) - (Φ t t' z - z)) =o[𝓝[Icc 0 Tst] t]
      (fun t' => t' - t) := by
    rw [isLittleO_iff]
    intro ε hε
    have hD : 0 < K * L * C + 1 := by positivity
    have hev : ∀ᶠ t' in 𝓝[Icc 0 Tst] t, t' ∈ Icc (0 : ℝ) Tst ∧ |t' - t| < ε / (K * L * C + 1) := by
      refine Filter.Eventually.and
        (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[Icc 0 Tst] t, x ∈ Icc (0 : ℝ) Tst) ?_
      refine nhdsWithin_le_nhds ?_
      have := Metric.ball_mem_nhds t (div_pos hε hD)
      filter_upwards [this] with t' ht'
      rwa [Metric.mem_ball, Real.dist_eq] at ht'
    filter_upwards [hev] with t' ⟨ht', hsm⟩
    have hdl := disp_lip hid hode hK hVL hΦL ht ht' (Φ t' t z) z
    have htl := htime t' ht'
    have hab : 0 ≤ |t' - t| := abs_nonneg _
    rw [Real.norm_eq_abs]
    calc ‖(Φ t t' (Φ t' t z) - Φ t' t z) - (Φ t t' z - z)‖
        ≤ K * L * ‖Φ t' t z - z‖ * |t' - t| := hdl
      _ ≤ K * L * (C * |t' - t|) * |t' - t| := by
          apply mul_le_mul_of_nonneg_right _ hab
          exact mul_le_mul_of_nonneg_left htl (mul_nonneg hK hL)
      _ = (K * L * C * |t' - t|) * |t' - t| := by ring
      _ ≤ ε * |t' - t| := by
          apply mul_le_mul_of_nonneg_right _ hab
          have : K * L * C * |t' - t| ≤ (K * L * C + 1) * (ε / (K * L * C + 1)) := by
            have hKLC : 0 ≤ K * L * C := by positivity
            nlinarith [hsm.le]
          rwa [mul_div_cancel₀ _ hD.ne'] at this
  have heq : (fun t' => Φ t' t z - z + (t' - t) • V t z) =ᶠ[𝓝[Icc 0 Tst] t]
      (fun t' => -(Φ t t' z - z - (t' - t) • V t z) -
        ((Φ t t' (Φ t' t z) - Φ t' t z) - (Φ t t' z - z))) := by
    filter_upwards [self_mem_nhdsWithin] with t' ht'
    have hz : Φ t t' (Φ t' t z) = z := by
      have := congrFun (hcomp t' ht' t ht t' ht') z
      rw [hid t' ht'] at this
      exact this
    rw [hz]
    abel
  exact (h1.neg_left.sub h2).congr' heq.symm EventuallyEq.rfl

/-- Joint derivative of `(t', z') ↦ Φ_{t',t} z'` at `(t, z)` within `[0, T_*] × X`. -/
theorem hasFDerivWithinAt_back (hid : ∀ t ∈ Icc (0 : ℝ) Tst, Φ t t = id)
    (hcomp : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u ∈ Icc (0 : ℝ) Tst, ∀ w ∈ Icc (0 : ℝ) Tst,
      Φ u w ∘ Φ t u = Φ t w)
    (hode : ∀ z, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u ∈ Icc (0 : ℝ) Tst,
      HasDerivWithinAt (fun u' => Φ t u' z) (V u (Φ t u z)) (Icc 0 Tst) u)
    {K L C : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hVL : ∀ u ∈ Icc (0 : ℝ) Tst, ∀ a b, ‖V u a - V u b‖ ≤ K * ‖a - b‖)
    (hΦL : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u ∈ Icc (0 : ℝ) Tst, ∀ a b, ‖Φ t u a - Φ t u b‖ ≤ L * ‖a - b‖)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst) (z : X)
    (htime : ∀ t' ∈ Icc (0 : ℝ) Tst, ‖Φ t' t z - z‖ ≤ C * |t' - t|) :
    HasFDerivWithinAt (fun p : ℝ × X => Φ p.1 t p.2)
      (ContinuousLinearMap.snd ℝ ℝ X - (ContinuousLinearMap.fst ℝ ℝ X).smulRight (V t z))
      (Icc (0 : ℝ) Tst ×ˢ univ) (t, z) := by
  rw [hasFDerivWithinAt_iff_isLittleO]
  set S : Set (ℝ × X) := Icc (0 : ℝ) Tst ×ˢ univ with hS
  -- time part
  have hfst : Tendsto Prod.fst (𝓝[S] (t, z)) (𝓝[Icc 0 Tst] t) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun p hp => hp.1
  have hB : (fun p : ℝ × X => Φ p.1 t z - z + (p.1 - t) • V t z) =o[𝓝[S] (t, z)]
      (fun p : ℝ × X => p - (t, z)) := by
    refine ((time_isLittleO hid hcomp hode hK hL hC hVL hΦL ht z htime).comp_tendsto hfst).trans_isBigO ?_
    refine IsBigO.of_bound 1 (Eventually.of_forall fun p => ?_)
    rw [one_mul]
    exact norm_fst_le (p - (t, z))
  -- space part
  have hA : (fun p : ℝ × X => (Φ p.1 t p.2 - p.2) - (Φ p.1 t z - z)) =o[𝓝[S] (t, z)]
      (fun p : ℝ × X => p - (t, z)) := by
    rw [isLittleO_iff]
    intro ε hε
    have hD : 0 < K * L + 1 := by positivity
    have hev : ∀ᶠ p in 𝓝[S] (t, z), p ∈ S ∧ ‖p - (t, z)‖ < ε / (K * L + 1) := by
      refine Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ p in 𝓝[S] (t, z), p ∈ S) ?_
      refine nhdsWithin_le_nhds ?_
      have := Metric.ball_mem_nhds (t, z) (div_pos hε hD)
      filter_upwards [this] with p hp
      rwa [Metric.mem_ball, dist_eq_norm] at hp
    filter_upwards [hev] with p ⟨hp, hsm⟩
    have hdl := disp_lip hid hode hK hVL hΦL hp.1 ht p.2 z
    have h1 : ‖p.2 - z‖ ≤ ‖p - (t, z)‖ := norm_snd_le (p - (t, z))
    have h2 : |t - p.1| ≤ ‖p - (t, z)‖ := by
      rw [abs_sub_comm, ← Real.norm_eq_abs]
      exact norm_fst_le (p - (t, z))
    have hn : 0 ≤ ‖p - (t, z)‖ := norm_nonneg _
    have hKL : 0 ≤ K * L := mul_nonneg hK hL
    calc ‖(Φ p.1 t p.2 - p.2) - (Φ p.1 t z - z)‖ ≤ K * L * ‖p.2 - z‖ * |t - p.1| := hdl
      _ ≤ K * L * ‖p - (t, z)‖ * ‖p - (t, z)‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hKL) h2 (abs_nonneg _) (mul_nonneg hKL hn)
      _ ≤ ε * ‖p - (t, z)‖ := by
          apply mul_le_mul_of_nonneg_right _ hn
          have : K * L * ‖p - (t, z)‖ ≤ (K * L + 1) * (ε / (K * L + 1)) := by
            nlinarith [hsm.le]
          rwa [mul_div_cancel₀ _ hD.ne'] at this
  refine (hA.add hB).congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun p => ?_
  have hz : Φ (t, z).1 t (t, z).2 = z := by
    show Φ t t z = z
    rw [hid t ht]; rfl
  simp only [hz, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', Prod.snd_sub, Prod.fst_sub]
  abel

end Generic

variable {d : ℕ}

/-- **LE-9a (D), TC-2 (D).** Transport of `h_{i,t} = h ∘ Ψ_{i,t,0}` along eq:multi, jointly in `(t, z)`:
`∂_t h_{i,t} = -D h_{i,t} · (v, ζ S_i + F_t)` as a Fréchet derivative within `[0, T_*] × Phase d`. -/
theorem compFlow_transport (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {n : ℕ}
    {q : ℕ} {hq : 2 * q ≤ d} {c : ℝ} {h f₀ : Phase d → ℝ} (hb : BumpWith q hq c h f₀)
    {ζ : Pos d → ℝ} {N : ℕ} {side : Fin n → Fin q → ℕ} {Tst : ℝ}
    {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
    (hζ : IsCompCutoff s q hq f₀ Tst ζ) (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    (i : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst) (z : Phase d) :
    HasFDerivWithinAt (fun p : ℝ × Phase d => h (Ψ i p.1 0 p.2))
      ((fderiv ℝ (fun z' => h (Ψ i t 0 z')) z).comp (ContinuousLinearMap.snd ℝ ℝ (Phase d)) -
        (ContinuousLinearMap.fst ℝ ℝ (Phase d)).smulRight
          (fderiv ℝ (fun z' => h (Ψ i t 0 z')) z
            (z.2, ζ z.1 • selfForce s q hq N (side i) z.1 +
              compField s f₀ (gridWeight N side) Ψ t z.1)))
      (Icc (0 : ℝ) Tst ×ˢ univ) (t, z) := by
  have hT : 0 ≤ Tst := ht.1.trans ht.2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, hT⟩
  have hf₀ : ∀ y, 0 ≤ f₀ y := LaneA.bumpWith_nonneg hb
  obtain ⟨Lf, B, hLB⟩ := LemEstForce.compForce_bound_lipschitz hd hs0 hsd hζ hΨ
  obtain ⟨L, M, hC1⟩ := LemEstFlowC1.compFlow_C1 hd hs0 hsd hf₀ hζ hΨ
  set E : ℝ → Pos d → Pos d := fun u x =>
    ζ x • selfForce s q hq N (side i) x + compField s f₀ (gridWeight N side) Ψ u x with hE
  set V : ℝ → Phase d → Phase d := fun u p => (p.2, E u p.1) with hV
  have hode : ∀ y, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u ∈ Icc (0 : ℝ) Tst,
      HasDerivWithinAt (fun u' => Ψ i t u' y) (V u (Ψ i t u y)) (Icc 0 Tst) u :=
    fun y t ht u hu => hΨ.flow_ode i y t ht u hu
  have hid : ∀ t ∈ Icc (0 : ℝ) Tst, Ψ i t t = id := hΨ.flow_id i
  have hcomp : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u ∈ Icc (0 : ℝ) Tst, ∀ w ∈ Icc (0 : ℝ) Tst,
      Ψ i u w ∘ Ψ i t u = Ψ i t w := hΨ.flow_comp i
  -- Lipschitz velocity field
  have hK : (0 : ℝ) ≤ 1 + Lf := by positivity
  have hVL : ∀ u ∈ Icc (0 : ℝ) Tst, ∀ a b, ‖V u a - V u b‖ ≤ (1 + Lf) * ‖a - b‖ := by
    intro u hu a b
    have hEL := ((hLB i u hu).1).norm_sub_le a.1 b.1
    have hn1 : ‖a.1 - b.1‖ ≤ ‖a - b‖ := norm_fst_le (a - b)
    have hn2 : ‖a.2 - b.2‖ ≤ ‖a - b‖ := norm_snd_le (a - b)
    have hab : 0 ≤ ‖a - b‖ := norm_nonneg _
    have hLf : (0 : ℝ) ≤ Lf := Lf.2
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · show ‖a.2 - b.2‖ ≤ (1 + Lf) * ‖a - b‖
      nlinarith
    · show ‖E u a.1 - E u b.1‖ ≤ (1 + Lf) * ‖a - b‖
      nlinarith
  -- Lipschitz flow maps
  have hL : 0 ≤ L := by
    obtain ⟨-, hb2, -⟩ := hC1 i 0 h0 0 h0
    exact (norm_nonneg _).trans (hb2 0)
  have hΦL : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u ∈ Icc (0 : ℝ) Tst, ∀ a b,
      ‖Ψ i t u a - Ψ i t u b‖ ≤ L * ‖a - b‖ := by
    intro t ht u hu a b
    obtain ⟨hc, hb2, -⟩ := hC1 i t ht u hu
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (hc.differentiable one_ne_zero).differentiableAt) (fun x _ => hb2 x)
      (mem_univ b) (mem_univ a)
  -- time Lipschitz bound at the fixed point z
  set B' : ℝ≥0 := B.toNNReal with hB'
  have hB : ∀ u ∈ Icc (0 : ℝ) Tst, ∀ x, ‖E u x‖ ≤ B' := fun u hu x =>
    ((hLB i u hu).2 x).trans (Real.le_coe_toNNReal B)
  set C : ℝ := ‖z.2‖ + B' * Tst + B' with hCdef
  have hC : 0 ≤ C := by
    have : (0 : ℝ) ≤ B' := B'.2
    positivity
  have htime : ∀ t' ∈ Icc (0 : ℝ) Tst, ‖Ψ i t' t z - z‖ ≤ C * |t' - t| := by
    intro t' ht'
    have := LemEstBackFlow.time_lip (Ψ := Ψ i) (E := E) hid hode hB z ht' ht' ht
    rw [hid t' ht', abs_sub_comm] at this
    exact this
  have hg := hasFDerivWithinAt_back hid hcomp hode hK hL hC hVL hΦL ht z htime
  -- chain rule through `h ∘ Ψ_{i,t,0}`
  have hdiff : DifferentiableAt ℝ (fun z' => h (Ψ i t 0 z')) z := by
    have hh : Differentiable ℝ h := hb.1.differentiable (by simp)
    exact (hh _).comp z (((hC1 i t ht 0 h0).1.differentiable one_ne_zero) z)
  have hH : HasFDerivAt (fun z' => h (Ψ i t 0 z'))
      (fderiv ℝ (fun z' => h (Ψ i t 0 z')) z) ((fun p : ℝ × Phase d => Ψ i p.1 t p.2) (t, z)) := by
    have hz : (fun p : ℝ × Phase d => Ψ i p.1 t p.2) (t, z) = z := by
      show Ψ i t t z = z
      rw [hid t ht]; rfl
    rw [hz]
    exact hdiff.hasFDerivAt
  have hcompd := hH.comp_hasFDerivWithinAt (t, z) hg
  have hcongr := hcompd.congr (f₁ := fun p : ℝ × Phase d => h (Ψ i p.1 0 p.2))
    (fun p hp => by
      show h (Ψ i p.1 0 p.2) = h (Ψ i t 0 (Ψ i p.1 t p.2))
      rw [← congrFun (hcomp p.1 hp.1 t ht 0 h0) p.2]
      rfl)
    (by
      show h (Ψ i t 0 z) = h (Ψ i t 0 (Ψ i t t z))
      rw [hid t ht]; rfl)
  convert hcongr using 1
  refine ContinuousLinearMap.ext fun p => ?_
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    map_sub, map_smul, hV, hE]

end KineticRiesz.Impl.LaneA.LemEstTransport
