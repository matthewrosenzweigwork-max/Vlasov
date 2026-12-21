module

public import KineticRiesz.Impl.LaneT.LemEst.UnifForce
public import KineticRiesz.Impl.LaneA.LemEstFlowC1
public import KineticRiesz.Impl.LaneA.LemEstTC2
public import KineticRiesz.Impl.LaneF.TwoTimeFlow

/-!
# lem:est LE-17b-flow (helper S2, author T; reviewer QB): `∇_v` of the characteristic flow is bounded, and its
position block is `O(u)`; trajectory estimates for the comparison flow

Source l.4141-4157 (`|∇_v X(u)| ≲ u`).  `compFlow_vel_bounds` is the statement
`Workers/T/notes/LE17bflow_STATEMENT.lean.txt` (sha256 cd766a182650d5eded667f8367bdb2d9376a8426a5643d9676ebabfa59b4ab85,
fit confirmed by A): `Cx`, `Cv`, `N₀` fixed before `N` and `Ψ`; it supplies the hypotheses `Cx`, `Cv` of
`pairKernel_fderiv_bound` (LE-17b).

Content:
* `pos_diff_le`: two trajectories of `x' = v`, `v' = F(σ, x)` (`F σ` is `K`-Lipschitz) from the same position satisfy
  `|x(s) - x'(s)| ≤ (s-a)(1 + K (s-a) e^{max(1,K)(s-a)}) |v(a) - v'(a)|` (velocity difference from the Lipschitz bound
  and Gronwall of F's `TwoTimeFlow.phase_dist_le`, position by integration);
* `compAccel`, `compAccel_{lipschitz,bound,ode}`, `compFlow_flow_id`: the clamped acceleration field of `IsCompFlow.flow_ode`;
* `compFlow_vel_diff` (upper bounds), `compFlow_sep_lower` (expansion, via F's `sep_of_same_pos`), `compFlow_pos_disp`
  (displacement, via F's `pos_displacement_le`), each for a uniform acceleration Lipschitz constant / bound;
* `compFlow_vel_bounds`: `L` from `UnifForce.compForce_unif`; the derivative of `v ↦ Ψ i t (t+u) (z.1, v)` exists since
  `Ψ i t (t+u)` is `C¹` (A's `compFlow_C1`), and is bounded by the global Lipschitz constants through
  `HasFDerivAt.le_of_lip'`.
Provenance: F `TwoTimeFlow.{phase_dist_le, sep_of_same_pos, pos_displacement_le, hasDerivWithinAt_fst', hasDerivWithinAt_snd'}`;
A `LemEstFlowC1.compFlow_C1`; T `compForce_unif`.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneT.LemEst

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA

variable {d : ℕ}

section Traj

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Upper bound on the position separation of two trajectories issued from the same position (the
counterpart of F's `sep_of_same_pos`, which is the lower bound). -/
theorem pos_diff_le {K : NNReal} {F : ℝ → E → E} (hF : ∀ s, LipschitzWith K (F s)) {a b : ℝ}
    {z z' : ℝ → E × E}
    (hz : ∀ s ∈ Icc a b, HasDerivWithinAt z ((z s).2, F s (z s).1) (Icc a b) s)
    (hz' : ∀ s ∈ Icc a b, HasDerivWithinAt z' ((z' s).2, F s (z' s).1) (Icc a b) s)
    (hpos : (z a).1 = (z' a).1) {s : ℝ} (hs : s ∈ Icc a b) :
    ‖(z s).1 - (z' s).1‖ ≤ (s - a) * (1 + K * (s - a) * Real.exp ((max 1 K : NNReal) * (s - a))) *
      ‖(z a).2 - (z' a).2‖ := by
  set r := s - a with hr
  set c := ‖(z a).2 - (z' a).2‖ with hc
  set Kp : ℝ := ((max 1 K : NNReal) : ℝ) with hKp
  have hr0 : 0 ≤ r := by rw [hr]; linarith [hs.1]
  have hc0 : 0 ≤ c := norm_nonneg _
  have hK0 : (0 : ℝ) ≤ K := K.2
  have hKp0 : 0 ≤ Kp := NNReal.coe_nonneg _
  have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
  have hza : ‖z a - z' a‖ = c := by
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, hpos, sub_self, norm_zero]
    exact max_eq_right hc0
  have hph : ∀ σ ∈ Icc a s, ‖(z σ).1 - (z' σ).1‖ ≤ c * Real.exp (Kp * r) := by
    intro σ hσ
    have h := phase_dist_le hF hz hz' σ (hsub hσ)
    rw [hza] at h
    have h1 : ‖(z σ).1 - (z' σ).1‖ ≤ ‖z σ - z' σ‖ := by
      rw [← Prod.fst_sub]; exact norm_fst_le _
    refine h1.trans (h.trans ?_)
    gcongr
    linarith [hσ.2]
  set m := (K : ℝ) * (c * Real.exp (Kp * r)) with hm
  have hm0 : 0 ≤ m := by positivity
  have hvel : ∀ σ ∈ Icc a s,
      ‖((z σ).2 - (z' σ).2) - ((z a).2 - (z' a).2)‖ ≤ m * (σ - a) := by
    refine norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun σ => (z σ).2 - (z' σ).2)
      (f' := fun σ => F σ (z σ).1 - F σ (z' σ).1) (fun σ hσ => ?_) (fun σ hσ => ?_)
    · exact (hasDerivWithinAt_snd' ((hz σ (hsub hσ)).mono hsub)).sub
        (hasDerivWithinAt_snd' ((hz' σ (hsub hσ)).mono hsub))
    · rw [← dist_eq_norm]
      exact ((hF σ).dist_le_mul _ _).trans (by
        rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_left (hph σ (Ico_subset_Icc_self hσ)) hK0)
  have hpd := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun σ => (z σ).1 - (z' σ).1) (f' := fun σ => (z σ).2 - (z' σ).2) (C := c + m * r)
    (fun σ hσ => (hasDerivWithinAt_fst' ((hz σ (hsub hσ)).mono hsub)).sub
        (hasDerivWithinAt_fst' ((hz' σ (hsub hσ)).mono hsub)))
    (fun σ hσ => by
      have h1 := hvel σ (Ico_subset_Icc_self hσ)
      have h2 : ‖(z σ).2 - (z' σ).2‖ ≤ ‖((z σ).2 - (z' σ).2) - ((z a).2 - (z' a).2)‖ +
          ‖(z a).2 - (z' a).2‖ := norm_le_norm_sub_add _ _
      have h3 : m * (σ - a) ≤ m * r := mul_le_mul_of_nonneg_left (by rw [hr]; linarith [hσ.2]) hm0
      linarith) s (right_mem_Icc.2 hs.1)
  simp only [hpos, sub_self, sub_zero] at hpd
  calc ‖(z s).1 - (z' s).1‖ ≤ (c + m * r) * (s - a) := hpd
    _ = _ := by rw [hm, ← hr]; ring

end Traj


/-- The acceleration field of species `i` of a comparison flow at time `σ`, with `σ` clamped to `[0, Tst]`:
`x ↦ ζ x • selfForce … x + compField … Ψ σ x` (the right-hand side of `IsCompFlow.flow_ode`). -/
noncomputable def compAccel {n : ℕ} (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (f₀ : Phase d → ℝ) (ζ : Pos d → ℝ)
    (N : ℕ) (side : Fin n → Fin q → ℕ) (Tst : ℝ) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (i : Fin n)
    (σ : ℝ) (x : Pos d) : Pos d :=
  ζ x • selfForce s q hq N (side i) x + compField s f₀ (gridWeight N side) Ψ (max 0 (min σ Tst)) x

theorem compAccel_lipschitz {n : ℕ} {s : ℝ} {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
    {N : ℕ} {side : Fin n → Fin q → ℕ} {Tst : ℝ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} {L : ℝ≥0}
    (hT0 : 0 ≤ Tst)
    (hL : ∀ i : Fin n, ∀ u ∈ Icc (0 : ℝ) Tst, LipschitzWith L (fun x => ζ x • selfForce s q hq N (side i) x +
      compField s f₀ (gridWeight N side) Ψ u x)) (i : Fin n) (σ : ℝ) :
    LipschitzWith L (compAccel s q hq f₀ ζ N side Tst Ψ i σ) :=
  hL i (max 0 (min σ Tst)) ⟨le_max_left _ _, max_le hT0 (min_le_right _ _)⟩

theorem compAccel_bound {n : ℕ} {s : ℝ} {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
    {N : ℕ} {side : Fin n → Fin q → ℕ} {Tst : ℝ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} {Mf : ℝ}
    (hT0 : 0 ≤ Tst)
    (hM : ∀ i : Fin n, ∀ u ∈ Icc (0 : ℝ) Tst, ∀ x, ‖ζ x • selfForce s q hq N (side i) x +
      compField s f₀ (gridWeight N side) Ψ u x‖ ≤ Mf) (i : Fin n) (σ : ℝ) (x : Pos d) :
    ‖compAccel s q hq f₀ ζ N side Tst Ψ i σ x‖ ≤ Mf :=
  hM i (max 0 (min σ Tst)) ⟨le_max_left _ _, max_le hT0 (min_le_right _ _)⟩ x

/-- Along `σ ∈ [t, b] ⊆ [0, Tst]`, the trajectory `σ ↦ Ψ i t σ w` solves `x' = v`, `v' = compAccel σ x`. -/
theorem compAccel_ode {n : ℕ} {s : ℝ} {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
    {N : ℕ} {side : Fin n → Fin q → ℕ} {Tst : ℝ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst) {b : ℝ}
    (hb : b ≤ Tst) (w : Phase d) :
    ∀ σ ∈ Icc t b, HasDerivWithinAt (fun u' => Ψ i t u' w)
      ((Ψ i t σ w).2, compAccel s q hq f₀ ζ N side Tst Ψ i σ (Ψ i t σ w).1) (Icc t b) σ := by
  intro σ hσ
  have hsubT : Icc t b ⊆ Icc 0 Tst := Icc_subset_Icc ht.1 hb
  have h0 := (hΨ.flow_ode i w t ht σ (hsubT hσ)).mono hsubT
  have hclamp : max 0 (min σ Tst) = σ := by
    rw [min_eq_left (hσ.2.trans hb), max_eq_right ((ht.1).trans hσ.1)]
  simpa only [compAccel, hclamp] using h0

theorem compFlow_flow_id {n : ℕ} {s : ℝ} {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
    {N : ℕ} {side : Fin n → Fin q → ℕ} {Tst : ℝ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst) (w : Phase d) :
    Ψ i t t w = w := by
  have h0 : Ψ i t t = id := hΨ.flow_id i t ht
  rw [h0]; rfl

section TrajLemmas

variable {n : ℕ} {s : ℝ} {q : ℕ} {hq : 2 * q ≤ d} {f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
    {N : ℕ} {side : Fin n → Fin q → ℕ} {Tst : ℝ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}

/-- Two flow trajectories of the same species, with a uniform Lipschitz constant `L` of the acceleration field:
position and phase separation bounds for a common start time `t`. -/
theorem compFlow_vel_diff (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) {L : ℝ≥0} (hT0 : 0 ≤ Tst)
    (hL : ∀ i : Fin n, ∀ u ∈ Icc (0 : ℝ) Tst, LipschitzWith L (fun x => ζ x • selfForce s q hq N (side i) x +
      compField s f₀ (gridWeight N side) Ψ u x))
    (i : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst) {b : ℝ} (htb : t ≤ b) (hb : b ≤ Tst)
    (z z' : Phase d) (hpos : z.1 = z'.1) :
    ‖(Ψ i t b z).1 - (Ψ i t b z').1‖ ≤ (b - t) * (1 + L * (b - t) * Real.exp ((max 1 L : NNReal) * (b - t))) *
      ‖z.2 - z'.2‖ ∧
    ‖Ψ i t b z - Ψ i t b z'‖ ≤ ‖z - z'‖ * Real.exp ((max 1 L : NNReal) * (b - t)) := by
  have hFL := compAccel_lipschitz hT0 hL i
  have hbm : b ∈ Icc t b := ⟨htb, le_rfl⟩
  have hz0 := compFlow_flow_id hΨ i ht
  have h1 := compAccel_ode hΨ i ht hb z
  have h2 := compAccel_ode hΨ i ht hb z'
  refine ⟨?_, ?_⟩
  · have := pos_diff_le hFL h1 h2 (by rw [hz0, hz0]; exact hpos) hbm
    simpa only [hz0] using this
  · have := phase_dist_le hFL h1 h2 b hbm
    simpa only [hz0] using this

/-- Expansion in the initial velocity: for a common initial position, and `L (b-t) e^{max(1,L)(b-t)} ≤ 1/2`,
the final positions are separated by at least `(b-t)/2` times the initial velocity difference. -/
theorem compFlow_sep_lower (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) {L : ℝ≥0} (hT0 : 0 ≤ Tst)
    (hL : ∀ i : Fin n, ∀ u ∈ Icc (0 : ℝ) Tst, LipschitzWith L (fun x => ζ x • selfForce s q hq N (side i) x +
      compField s f₀ (gridWeight N side) Ψ u x))
    (i : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst) {b : ℝ} (htb : t ≤ b) (hb : b ≤ Tst)
    (z z' : Phase d) (hpos : z.1 = z'.1)
    (hsmall : (L : ℝ) * (b - t) * Real.exp ((max 1 L : NNReal) * (b - t)) ≤ 1 / 2) :
    (b - t) / 2 * ‖z.2 - z'.2‖ ≤ ‖(Ψ i t b z).1 - (Ψ i t b z').1‖ := by
  have hFL := compAccel_lipschitz hT0 hL i
  have hbm : b ∈ Icc t b := ⟨htb, le_rfl⟩
  have hz0 := compFlow_flow_id hΨ i ht
  have := sep_of_same_pos hFL (compAccel_ode hΨ i ht hb z) (compAccel_ode hΨ i ht hb z')
    (by rw [hz0, hz0]; exact hpos) hbm hsmall
  simpa only [hz0] using this

/-- Displacement bound of the position of a flow trajectory, from a uniform bound `Mf` of the acceleration. -/
theorem compFlow_pos_disp (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) {Mf : ℝ} (hT0 : 0 ≤ Tst)
    (hM : ∀ i : Fin n, ∀ u ∈ Icc (0 : ℝ) Tst, ∀ x, ‖ζ x • selfForce s q hq N (side i) x +
      compField s f₀ (gridWeight N side) Ψ u x‖ ≤ Mf)
    (i : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst) {b : ℝ} (htb : t ≤ b) (hb : b ≤ Tst) (z : Phase d) :
    ‖(Ψ i t b z).1 - z.1‖ ≤ (b - t) * (‖z.2‖ + Mf * (b - t)) := by
  have hbm : b ∈ Icc t b := ⟨htb, le_rfl⟩
  have hz0 := compFlow_flow_id hΨ i ht
  have := pos_displacement_le (compAccel_ode hΨ i ht hb z)
    (fun σ _ => compAccel_bound hT0 hM i σ _) hbm
  simpa only [hz0] using this

end TrajLemmas

theorem compFlow_vel_bounds (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∃ Cx Cv : ℝ, 0 ≤ Cx ∧ 0 ≤ Cv ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      ∀ i : Fin (nG N), ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u : ℝ, 0 ≤ u → t + u ≤ Tst →
      ∀ z : Phase d, ∃ DY : Pos d →L[ℝ] Phase d,
        HasFDerivAt (fun v => Ψ i t (t + u) (z.1, v)) DY z.2 ∧
        (∀ y : Pos d, ‖(DY y).1‖ ≤ Cx * u * ‖y‖) ∧ (∀ y : Pos d, ‖DY y‖ ≤ Cv * ‖y‖) := by
  intro Tst hTT hTst ζ hζ
  by_cases hT0 : 0 ≤ Tst
  swap
  · refine ⟨0, 0, le_rfl, le_rfl, 0, fun N _ Ψ _ i t ht => absurd (ht.1.trans ht.2) hT0⟩
  have hd1 : 1 ≤ d := by omega
  have hsd1 : s + 1 < (d : ℝ) := by linarith
  have hf₀ : ∀ z, 0 ≤ f₀ z := Impl.LaneF.bump_nonneg hbump
  obtain ⟨L, Mf, N₀, hUF⟩ := compForce_unif hd hs0 hs hbump hTst hT0 hζ (d - q) (orbitExcess d q s) β η lam A A'
    A'' R θ nG side hgrid hgrid0
  set Kp : ℝ := ((max 1 L : NNReal) : ℝ) with hKp
  have hKp0 : 0 ≤ Kp := NNReal.coe_nonneg _
  have hL0 : (0 : ℝ) ≤ L := L.2
  refine ⟨1 + L * Tst * Real.exp (Kp * Tst), Real.exp (Kp * Tst), by positivity, by positivity, N₀,
    fun N hN Ψ hΨ i t ht u hu htu z => ?_⟩
  obtain ⟨Lc, Mc, hC1⟩ := LemEstFlowC1.compFlow_C1 hd1 hs0 hsd1 hf₀ hζ hΨ
  have htu' : t + u ∈ Icc (0 : ℝ) Tst := ⟨by linarith [ht.1], htu⟩
  have hdiff : Differentiable ℝ (Ψ i t (t + u)) := ((hC1 i t ht (t + u) htu').1).differentiable one_ne_zero
  have hL : ∀ i : Fin (nG N), ∀ u ∈ Icc (0 : ℝ) Tst, LipschitzWith L (fun x => ζ x • selfForce s q hq N (side N i) x +
      compField s f₀ (gridWeight N (side N)) Ψ u x) := fun i u hu => (hUF N hN Ψ hΨ i u hu).1
  obtain ⟨DY, hg⟩ : ∃ DY : Pos d →L[ℝ] Phase d, HasFDerivAt (fun v => Ψ i t (t + u) (z.1, v)) DY z.2 :=
    ⟨_, (hdiff (z.1, z.2)).hasFDerivAt.comp z.2 ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))⟩
  have huT : u ≤ Tst := by linarith [ht.1]
  have hu0 : 0 ≤ u := hu
  have hexp : Real.exp (Kp * u) ≤ Real.exp (Kp * Tst) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left huT hKp0)
  have hCx : 1 + L * u * Real.exp (Kp * u) ≤ 1 + L * Tst * Real.exp (Kp * Tst) := by
    have h1 : (L : ℝ) * u ≤ L * Tst := mul_le_mul_of_nonneg_left huT hL0
    have h2 : (L : ℝ) * u * Real.exp (Kp * u) ≤ L * Tst * Real.exp (Kp * Tst) :=
      mul_le_mul h1 hexp (Real.exp_pos _).le (mul_nonneg hL0 (hT0))
    linarith
  refine ⟨DY, hg, fun y => ?_, fun y => ?_⟩
  · have hf1 : HasFDerivAt (fun v => (Ψ i t (t + u) (z.1, v)).1)
        ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp DY) z.2 :=
      (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp z.2 hg
    have hCx0 : 0 ≤ (1 + L * Tst * Real.exp (Kp * Tst)) * u := by positivity
    have hn := hf1.le_of_lip' hCx0 (Filter.Eventually.of_forall fun v => by
      have h := (compFlow_vel_diff hΨ hT0 hL i ht (b := t + u) (by linarith) htu (z.1, v) (z.1, z.2) rfl).1
      simp only [add_sub_cancel_left] at h
      refine h.trans ?_
      have : ‖((z.1, v) : Phase d).2 - ((z.1, z.2) : Phase d).2‖ = ‖v - z.2‖ := rfl
      rw [this]
      calc u * (1 + L * u * Real.exp (Kp * u)) * ‖v - z.2‖ ≤
            u * (1 + L * Tst * Real.exp (Kp * Tst)) * ‖v - z.2‖ := by gcongr
        _ = _ := by ring)
    calc ‖(DY y).1‖ = ‖((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp DY) y‖ := rfl
      _ ≤ ‖(ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp DY‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right hn (norm_nonneg y)
        calc _ ≤ ((1 + L * Tst * Real.exp (Kp * Tst)) * u) * ‖y‖ := this
          _ = _ := by ring
  · have hCv0 : 0 ≤ Real.exp (Kp * Tst) := (Real.exp_pos _).le
    have hn := hg.le_of_lip' hCv0 (Filter.Eventually.of_forall fun v => by
      have h := (compFlow_vel_diff hΨ hT0 hL i ht (b := t + u) (by linarith) htu (z.1, v) (z.1, z.2) rfl).2
      simp only [add_sub_cancel_left] at h
      refine h.trans ?_
      have : ‖((z.1, v) : Phase d) - ((z.1, z.2) : Phase d)‖ = ‖v - z.2‖ := by
        simp [Prod.norm_def]
      rw [this]
      calc ‖v - z.2‖ * Real.exp (Kp * u) ≤ ‖v - z.2‖ * Real.exp (Kp * Tst) := by gcongr
        _ = _ := by ring)
    exact (DY.le_opNorm y).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg y))

end KineticRiesz.Impl.LaneT.LemEst
