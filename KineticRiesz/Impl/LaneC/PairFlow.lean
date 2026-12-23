module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import KineticRiesz.Frozen.Shared.Phase
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import KineticRiesz.Frozen.Shared.vlasovForce
public import KineticRiesz.Frozen.Shared.KernelBounds
public import KineticRiesz.Frozen.Shared.IsVlasovTwoTimeFlowOn
public import KineticRiesz.Frozen.LaneC.Sec2.IsRadialCutoff
public import KineticRiesz.Frozen.LaneC.Sec2.KRPair
public import KineticRiesz.Frozen.LaneC.Sec2.IsPairPath
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.MetricSpace.Antilipschitz
public import KineticRiesz.Impl.LaneC.EasyAux
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# lem:pair, step 1 (flow-control, l.1323-1334): the pair flow stays close to independent
Vlasov characteristics

Author: worker-C. Quarantined impl helper (namespace `KineticRiesz.Impl.LaneC.PairFlow`), not an anchor.

* `dist_le_backward_ODE`: Gronwall comparison of approximate trajectories, integrated backward
  from a common terminal time (the pair flow is prescribed at the endpoint `t`).
* `pair_displacement`: two phase-space paths driven by the same `L`-Lipschitz force, one with an
  extra force of size `≤ ε`, equal at `t`, stay within `ε (t-u) e^{max(1,L)(t-u)}`
  ("integrating the additional force and applying Gronwall", l.1325-1328).
* `norm_KR_le`: `|K^{[R]}| ≤ CK R^{-(1+s)}` for `0 < R ≤ 1` (the additional force is
  `(N-1)^{-1} K^{[R]}`, so the displacement is `≤ C N^{-1} h R^{-α}` with `α = 1+s`).
* `pairPath_dist_flow`: the instance for the v3.1 `IsPairPath` against the two-time flow `Z`.

The Sec. 2 definitions `IsRadialCutoff`, `KR`, `IsPairPath` are imported from FREEZE-3
(`KineticRiesz.Frozen.LaneC.Sec2.*`).
-/

set_option autoImplicit false

public section

open Set Filter Topology
open scoped NNReal ContDiff

namespace KineticRiesz.Impl.LaneC.PairFlow

open KineticRiesz

open KineticRiesz.LaneC.Sec2

/-! ### Backward Gronwall comparison -/

theorem dist_le_backward_ODE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E → E} {K : ℝ≥0} {f g f' g' : ℝ → E} {a b εf εg δ : ℝ}
    (hv : ∀ t ∈ Ioc a b, LipschitzWith K (v t))
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (f_bound : ∀ t ∈ Ioc a b, dist (f' t) (v t (f t)) ≤ εf)
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (g' t) (Icc a b) t)
    (g_bound : ∀ t ∈ Ioc a b, dist (g' t) (v t (g t)) ≤ εg)
    (hb : dist (f b) (g b) ≤ δ) :
    ∀ t ∈ Icc a b, dist (f t) (g t) ≤ gronwallBound δ K (εf + εg) (b - t) := by
  intro t ht
  have hmem : ∀ τ ∈ Ico (0 : ℝ) (b - a), b - τ ∈ Ioc a b := fun τ hτ =>
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hmemc : ∀ τ ∈ Icc (0 : ℝ) (b - a), b - τ ∈ Icc a b := fun τ hτ =>
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hmaps : ∀ τ : ℝ, MapsTo (fun x : ℝ => b - x) (Icc 0 (b - a)) (Icc a b) := fun _ x hx =>
    hmemc x hx
  have hderiv : ∀ {φ φ' : ℝ → E}, (∀ t ∈ Icc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t) →
      ∀ τ ∈ Ico (0 : ℝ) (b - a),
        HasDerivWithinAt (fun x => φ (b - x)) (-φ' (b - τ)) (Ici τ) τ := by
    intro φ φ' hφ τ hτ
    have hu := hmem τ hτ
    have h1 : HasDerivWithinAt φ (φ' (b - τ)) (Iic (b - τ)) (b - τ) := by
      refine (hφ (b - τ) ⟨hu.1.le, hu.2⟩).mono_of_mem_nhdsWithin ?_
      exact mem_of_superset (Icc_mem_nhdsLE hu.1) (Icc_subset_Icc le_rfl hu.2)
    have h2 : HasDerivWithinAt (fun x : ℝ => b - x) (-1) (Ici τ) τ := by
      simpa using ((hasDerivAt_id τ).const_sub b).hasDerivWithinAt
    have h3 := h1.scomp τ h2 (fun x hx => by simp only [mem_Ici, mem_Iic] at hx ⊢; linarith)
    simpa [Function.comp_def, neg_one_smul] using h3
  have hcont : ∀ {φ φ' : ℝ → E}, (∀ t ∈ Icc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t) →
      ContinuousOn (fun x => φ (b - x)) (Icc 0 (b - a)) := by
    intro φ φ' hφ τ hτ
    exact ((hφ (b - τ) (hmemc τ hτ)).continuousWithinAt).comp
      (continuous_const.sub continuous_id).continuousWithinAt (hmaps τ)
  have key := dist_le_of_approx_trajectories_ODE_of_mem (v := fun τ x => -v (b - τ) x)
    (s := fun _ => univ) (K := K) (f := fun x => f (b - x)) (g := fun x => g (b - x))
    (f' := fun τ => -f' (b - τ)) (g' := fun τ => -g' (b - τ)) (a := 0) (b := b - a)
    (εf := εf) (εg := εg) (δ := δ)
    (fun τ hτ => LipschitzWith.lipschitzOnWith (fun x y => by
      simpa only [edist_neg_neg] using (hv (b - τ) (hmem τ hτ)) x y))
    (hcont hf) (hderiv hf)
    (fun τ hτ => by simpa only [dist_neg_neg] using f_bound (b - τ) (hmem τ hτ))
    (fun _ _ => mem_univ _) (hcont hg) (hderiv hg)
    (fun τ hτ => by simpa only [dist_neg_neg] using g_bound (b - τ) (hmem τ hτ))
    (fun _ _ => mem_univ _) (by simpa using hb)
    (b - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa [sub_sub_cancel] using key

theorem gronwallBound_zero_le {K ε x : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) (hx : 0 ≤ x) :
    gronwallBound 0 K ε x ≤ ε * x * Real.exp (K * x) := by
  rcases hK.eq_or_lt with h | h
  · subst h
    simp [gronwallBound_K0]
  · rw [gronwallBound, if_neg h.ne', zero_mul, zero_add]
    have h1 : Real.exp (K * x) - 1 ≤ K * x * Real.exp (K * x) := by
      have := Real.add_one_le_exp (-(K * x))
      have h2 : Real.exp (-(K * x)) * Real.exp (K * x) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (K * x)]
    calc ε / K * (Real.exp (K * x) - 1) ≤ ε / K * (K * x * Real.exp (K * x)) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg hε h.le)
      _ = ε * x * Real.exp (K * x) := by field_simp

/-! ### The pair field and the displacement bound -/

section Pair

variable {d : ℕ}

theorem lipschitzWith_pairField {F : Pos d → Pos d} {L : ℝ≥0} (hF : LipschitzWith L F) :
    LipschitzWith (max 1 L) (fun zz : Phase d × Phase d =>
      ((zz.1.2, F zz.1.1), (zz.2.2, F zz.2.1))) := by
  have h1 : LipschitzWith (max 1 L) (fun z : Phase d => (z.2, F z.1)) := by
    have := (LipschitzWith.prod_snd (α := Pos d) (β := Pos d)).prodMk
      (hF.comp (LipschitzWith.prod_fst (α := Pos d) (β := Pos d)))
    simpa [mul_one] using this
  have := (h1.comp (LipschitzWith.prod_fst (α := Phase d) (β := Phase d))).prodMk
    (h1.comp (LipschitzWith.prod_snd (α := Phase d) (β := Phase d)))
  simpa [mul_one] using this

/-- "Its displacement from independent Vlasov characteristics in phase space is bounded by
integrating the additional force and applying Gronwall" (l.1325-1328). -/
theorem pair_displacement (F : ℝ → Pos d → Pos d) (e₁ e₂ : ℝ → Pos d) {L : ℝ≥0}
    {ε u₀ t : ℝ} {P Y : ℝ → Phase d × Phase d}
    (hF : ∀ u ∈ Ioc u₀ t, LipschitzWith L (F u))
    (hP : ∀ u ∈ Icc u₀ t, HasDerivWithinAt P
      (((P u).1.2, F u (P u).1.1 + e₁ u), ((P u).2.2, F u (P u).2.1 + e₂ u)) (Icc u₀ t) u)
    (he : ∀ u ∈ Ioc u₀ t, ‖e₁ u‖ ≤ ε ∧ ‖e₂ u‖ ≤ ε)
    (hY : ∀ u ∈ Icc u₀ t, HasDerivWithinAt Y
      (((Y u).1.2, F u (Y u).1.1), ((Y u).2.2, F u (Y u).2.1)) (Icc u₀ t) u)
    (hPY : P t = Y t) (hε : 0 ≤ ε) :
    ∀ u ∈ Icc u₀ t, dist (P u) (Y u) ≤ ε * (t - u) * Real.exp (max 1 (L : ℝ) * (t - u)) := by
  intro u hu
  have key := dist_le_backward_ODE
    (v := fun u zz => ((zz.1.2, F u zz.1.1), (zz.2.2, F u zz.2.1))) (K := max 1 L)
    (εf := ε) (εg := 0) (δ := 0)
    (fun u hu => lipschitzWith_pairField (hF u hu)) hP
    (fun u hu => by
      rw [dist_eq_norm]
      have : (((P u).1.2, F u (P u).1.1 + e₁ u), ((P u).2.2, F u (P u).2.1 + e₂ u)) -
          (((P u).1.2, F u (P u).1.1), ((P u).2.2, F u (P u).2.1)) =
          (((0 : Pos d), e₁ u), ((0 : Pos d), e₂ u)) := by
        ext <;> simp
      rw [this, Prod.norm_def, Prod.norm_def, Prod.norm_def]
      simp only [norm_zero]
      exact max_le (max_le hε (he u hu).1) (max_le hε (he u hu).2))
    hY (fun u _ => by simp) (by rw [hPY, dist_self]) u hu
  have hK : ((max 1 L : ℝ≥0) : ℝ) = max 1 (L : ℝ) := by push_cast; rfl
  rw [hK, add_zero] at key
  exact key.trans (gronwallBound_zero_le (le_max_of_le_left zero_le_one) hε (by linarith [hu.2]))

/-- `0 ≤ χ ≤ 1` for a radial cutoff. -/
theorem radialCutoff_mem_Icc {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) (x : Pos d) :
    χ x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨-, -, hmono, hone, hzero⟩ := hχ
  refine ⟨?_, ?_⟩
  · by_cases hx : x = 0
    · rw [hx, hone 0 (by simp)]; exact zero_le_one
    · have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
      set y : Pos d := (3 / ‖x‖ + 1) • x
      have hy : ‖y‖ = 3 + ‖x‖ := by
        simp only [y, norm_smul, Real.norm_eq_abs]
        rw [abs_of_pos (by positivity)]
        field_simp
      rw [← hzero y (by rw [hy]; linarith)]
      exact hmono x y (by rw [hy]; linarith)
  · rw [← hone 0 (by simp)]
    exact hmono 0 x (by simp)

/-- The additional (dimension-two) force: `|K^{[R]}(y)| ≤ CK R^{-(1+s)}` for `0 < R ≤ 1`. -/
theorem norm_KR_le (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK R : ℝ}
    (hs : 0 ≤ s) (hK : KernelBounds s CK K) (hχ : IsRadialCutoff χ) (hR : 0 < R) (hR1 : R ≤ 1)
    (y : Pos d) : ‖KR K χ R y‖ ≤ CK * R ^ (-(1 + s)) := by
  have hK0 := hK 0 (Nat.zero_le _)
  simp only [norm_iteratedFDeriv_zero, CharP.cast_eq_zero, add_zero] at hK0
  have hCK : 0 ≤ CK := by
    let e : Pos d := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he : ‖e‖ = 1 := by simp [e]
    exact (norm_nonneg _).trans (hK0.2 e he.ge)
  have hRp : 1 ≤ R ^ (-(1 + s)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hR hR1 (by linarith)
  unfold KR
  split_ifs with h2
  · rw [norm_smul]
    by_cases hy : ‖y‖ < R
    · have : χ (R⁻¹ • y) = 1 := hχ.2.2.2.1 _ (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
        rwa [inv_mul_lt_iff₀ hR, mul_one])
      rw [this, sub_self, norm_zero, zero_mul]
      exact mul_nonneg hCK (by positivity)
    · push_neg at hy
      have hc := radialCutoff_mem_Icc hχ (R⁻¹ • y)
      have h1 : ‖1 - χ (R⁻¹ • y)‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hc.1, hc.2]
      have h2' : ‖K y‖ ≤ CK * R ^ (-(1 + s)) := by
        by_cases hy1 : ‖y‖ ≤ 1
        · refine (hK0.1 y (hR.trans_le hy) hy1).trans ?_
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hR hy (by linarith)) hCK
        · push_neg at hy1
          calc ‖K y‖ ≤ CK := hK0.2 y hy1.le
            _ ≤ CK * R ^ (-(1 + s)) := le_mul_of_one_le_right hCK hRp
      calc ‖1 - χ (R⁻¹ • y)‖ * ‖K y‖ ≤ 1 * ‖K y‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ ≤ CK * R ^ (-(1 + s)) := by rw [one_mul]; exact h2'
  · rw [norm_zero]; exact mul_nonneg hCK (by positivity)

/-- Instance for the v3.1 pair path against the two-time flow `Z` (`Z_{u,t}(z_i)` are the
independent Vlasov characteristics, l.1283-1285). -/
theorem pairPath_dist_flow {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ} {N : ℕ}
    {R u₀ t ε : ℝ} {T : ℝ≥0} {L : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hP : IsPairPath K χ f N R u₀ t P) (hu₀ : 0 ≤ u₀) (ht : t ∈ Icc (0 : ℝ) T)
    (hL : ∀ u ∈ Ioc u₀ t, LipschitzWith L (vlasovForce K (f u)))
    (hε : ∀ y, ‖((N : ℝ) - 1)⁻¹ • KR K χ R y‖ ≤ ε) (hε0 : 0 ≤ ε) (zz : Phase d × Phase d) :
    ∀ u ∈ Icc u₀ t,
      dist (P zz u) (Z (projIcc 0 (T : ℝ) T.2 u) ⟨t, ht⟩ zz.1,
          Z (projIcc 0 (T : ℝ) T.2 u) ⟨t, ht⟩ zz.2) ≤
        ε * (t - u) * Real.exp (max 1 (L : ℝ) * (t - u)) := by
  set tt : Icc (0 : ℝ) T := ⟨t, ht⟩
  set Y : ℝ → Phase d × Phase d := fun u =>
    (Z (projIcc 0 (T : ℝ) T.2 u) tt zz.1, Z (projIcc 0 (T : ℝ) T.2 u) tt zz.2)
  have hsub : Icc u₀ t ⊆ Icc 0 (T : ℝ) := Icc_subset_Icc hu₀ ht.2
  have hY : ∀ u ∈ Icc u₀ t, HasDerivWithinAt Y
      (((Y u).1.2, vlasovForce K (f u) (Y u).1.1), ((Y u).2.2, vlasovForce K (f u) (Y u).2.1))
      (Icc u₀ t) u := by
    intro u hu
    have huT : u ∈ Icc 0 (T : ℝ) := hsub hu
    have hp : projIcc 0 (T : ℝ) T.2 u = ⟨u, huT⟩ := projIcc_of_mem _ huT
    have h1 := ((hZ tt zz.1).2 ⟨u, huT⟩).mono hsub
    have h2 := ((hZ tt zz.2).2 ⟨u, huT⟩).mono hsub
    simp only [Y, hp]
    exact h1.prodMk h2
  refine pair_displacement (fun u => vlasovForce K (f u))
    (fun u => ((N : ℝ) - 1)⁻¹ • KR K χ R ((P zz u).1.1 - (P zz u).2.1))
    (fun u => ((N : ℝ) - 1)⁻¹ • KR K χ R ((P zz u).2.1 - (P zz u).1.1))
    hL (hP zz).2 (fun u _ => ⟨hε _, hε _⟩) hY ?_ hε0
  rw [(hP zz).1]
  have hp : projIcc 0 (T : ℝ) T.2 t = tt := projIcc_of_mem _ ht
  simp only [Y, hp, (hZ tt zz.1).1, (hZ tt zz.2).1]

end Pair

/-! ### Comparability along the paths (l.1328-1333) -/

section Compare

/-- `σ[b] = (a + b)⁻¹` is comparable when `a` moves by at most `C b`
("`a_u` changes by at most `Cb`", l.1331-1332). -/
theorem sigma_comparable {a a' b C : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 < b) (hC : 0 ≤ C)
    (h : |a - a'| ≤ C * b) : (a' + b)⁻¹ ≤ (1 + C) * (a + b)⁻¹ := by
  have h1 : 0 < a + b := by linarith
  have h2 : 0 < a' + b := by linarith
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ h2 h1, one_mul]
  have := (abs_le.1 h).2
  nlinarith [mul_nonneg hC ha']

/-- Weight comparability along either path (l.1328): `‖∇w‖ ≤ C w` and displacement `D`. -/
theorem weight_comparable {d : ℕ} {w : Phase d → ℝ} (hpos : ∀ y, 0 < w y) (hd : Differentiable ℝ w)
    {C D : ℝ} (hC0 : 0 ≤ C) (hC : ∀ y, ‖fderiv ℝ w y‖ ≤ C * w y) {y y' : Phase d}
    (hyy : dist y y' ≤ D) : w y ≤ Real.exp (C * D) * w y' := by
  refine (EasyAux.weight_le_exp hpos hd hC y y').trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hpos y').le
  rw [← dist_eq_norm]; exact mul_le_mul_of_nonneg_left hyy hC0

theorem pair_dist_fst_le {d : ℕ} (p q : Phase d × Phase d) : dist p.1 q.1 ≤ dist p q := by
  rw [Prod.dist_eq]; exact le_max_left _ _

theorem pair_dist_snd_le {d : ℕ} (p q : Phase d × Phase d) : dist p.2 q.2 ≤ dist p q := by
  rw [Prod.dist_eq]; exact le_max_right _ _

end Compare

/-! ### Step 2 (`lem:pair#geo`, l.1336-1354): Taylor bound eq:geo and the occupation time -/

section Geo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- eq:geo with the supremum written as `M` (l.1340-1347, the second display). -/
theorem geo_taylor {Y W A : ℝ → E} {a b Λ M u τ : ℝ} (hΛ : 0 ≤ Λ)
    (hY : ∀ s ∈ Icc a b, HasDerivWithinAt Y (W s) (Icc a b) s)
    (hW : ∀ s ∈ Icc a b, HasDerivWithinAt W (A s) (Icc a b) s)
    (hA : ∀ s ∈ Icc a b, ‖A s‖ ≤ Λ * ‖Y s‖) (hu : a ≤ u) (hτ : 0 ≤ τ) (hub : u + τ ≤ b)
    (hM : ∀ s ∈ Icc u (u + τ), ‖Y s‖ ≤ M) :
    ∀ s ∈ Icc u (u + τ), ‖Y s - Y u - (s - u) • W u‖ ≤ Λ * M * (s - u) ^ 2 := by
  have hsub : Icc u (u + τ) ⊆ Icc a b := Icc_subset_Icc hu hub
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM u ⟨le_rfl, by linarith⟩)
  intro s hs
  have hsub' : Icc u s ⊆ Icc u (u + τ) := Icc_subset_Icc le_rfl hs.2
  have hWd : ∀ x ∈ Icc u s, ‖W x - W u‖ ≤ Λ * M * (x - u) := by
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := W) (f' := A) (C := Λ * M)
      (a := u) (b := s) (fun x hx => (hW x (hsub (hsub' hx))).mono (hsub.trans' hsub'))
      (fun x hx => (hA x (hsub (hsub' (Ico_subset_Icc_self hx)))).trans
        (mul_le_mul_of_nonneg_left (hM x (hsub' (Ico_subset_Icc_self hx))) hΛ))
    exact this
  have hφ : ∀ x ∈ Icc u s, HasDerivWithinAt (fun x => Y x - Y u - (x - u) • W u)
      (W x - W u) (Icc u s) x := by
    intro x hx
    have h1 := (hY x (hsub (hsub' hx))).mono (hsub.trans' hsub')
    have h2 : HasDerivWithinAt (fun x : ℝ => (x - u) • W u) ((1 : ℝ) • W u) (Icc u s) x :=
      ((hasDerivAt_id x).sub_const u).hasDerivWithinAt.smul_const (W u)
    have := (h1.sub_const (Y u)).sub h2
    simp only [one_smul] at this
    exact this
  have := norm_image_sub_le_of_norm_deriv_le_segment' hφ (C := Λ * M * (s - u))
    (fun x hx => (hWd x (Ico_subset_Icc_self hx)).trans
      (mul_le_mul_of_nonneg_left (by linarith [hx.2]) (mul_nonneg hΛ hM0)))
    s ⟨hs.1, le_rfl⟩
  simpa [sq, mul_assoc] using this

/-- The supremum bound `sup |Y| ≤ 2(|Y(u)| + τ|W(u)|)` when `Λτ² ≤ 1/2` (l.1342-1344). -/
theorem geo_sup {Y W A : ℝ → E} {a b Λ u τ : ℝ} (hΛ : 0 ≤ Λ)
    (hY : ∀ s ∈ Icc a b, HasDerivWithinAt Y (W s) (Icc a b) s)
    (hW : ∀ s ∈ Icc a b, HasDerivWithinAt W (A s) (Icc a b) s)
    (hA : ∀ s ∈ Icc a b, ‖A s‖ ≤ Λ * ‖Y s‖) (hu : a ≤ u) (hτ : 0 ≤ τ) (hub : u + τ ≤ b)
    (hsmall : Λ * τ ^ 2 ≤ 1 / 2) :
    ∀ s ∈ Icc u (u + τ), ‖Y s‖ ≤ 2 * (‖Y u‖ + τ * ‖W u‖) := by
  have hsub : Icc u (u + τ) ⊆ Icc a b := Icc_subset_Icc hu hub
  have hcont : ContinuousOn (fun s => ‖Y s‖) (Icc u (u + τ)) :=
    (HasDerivWithinAt.continuousOn hY).norm.mono hsub
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by linarith)) hcont
  set M := ‖Y s₀‖
  have hM : ∀ s ∈ Icc u (u + τ), ‖Y s‖ ≤ M := fun s hs => hmax hs
  have key := geo_taylor hΛ hY hW hA hu hτ hub hM s₀ hs₀
  have h1 : ‖Y s₀‖ ≤ ‖Y u‖ + (s₀ - u) * ‖W u‖ + Λ * M * (s₀ - u) ^ 2 := by
    calc ‖Y s₀‖ = ‖(Y s₀ - Y u - (s₀ - u) • W u) + (Y u + (s₀ - u) • W u)‖ := by abel_nf
      _ ≤ ‖Y s₀ - Y u - (s₀ - u) • W u‖ + ‖Y u + (s₀ - u) • W u‖ := norm_add_le _ _
      _ ≤ Λ * M * (s₀ - u) ^ 2 + (‖Y u‖ + (s₀ - u) * ‖W u‖) := by
          gcongr
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs₀.1])]
      _ = _ := by ring
  have hM0 : 0 ≤ M := norm_nonneg _
  have h2 : Λ * M * (s₀ - u) ^ 2 ≤ M / 2 := by
    have : (s₀ - u) ^ 2 ≤ τ ^ 2 := by
      apply pow_le_pow_left₀ (by linarith [hs₀.1]) (by linarith [hs₀.2])
    nlinarith [mul_le_mul_of_nonneg_left this hΛ]
  have h3 : (s₀ - u) * ‖W u‖ ≤ τ * ‖W u‖ :=
    mul_le_mul_of_nonneg_right (by linarith [hs₀.2]) (norm_nonneg _)
  intro s hs
  have := hM s hs
  linarith

/-- Exit time forward: if `|Y| ≤ 2r` at `u ≤ u'`, then `(u' - u)|W(u)| ≤ 6r` (l.1350-1353). -/
theorem geo_exit {Y W A : ℝ → E} {a b Λ r u u' : ℝ} (hΛ : 0 ≤ Λ)
    (hY : ∀ s ∈ Icc a b, HasDerivWithinAt Y (W s) (Icc a b) s)
    (hW : ∀ s ∈ Icc a b, HasDerivWithinAt W (A s) (Icc a b) s)
    (hA : ∀ s ∈ Icc a b, ‖A s‖ ≤ Λ * ‖Y s‖) (hsmall : Λ * (b - a) ^ 2 ≤ 1 / 8)
    (hu : u ∈ Icc a b) (hu' : u' ∈ Icc a b) (huu : u ≤ u')
    (hYu : ‖Y u‖ ≤ 2 * r) (hYu' : ‖Y u'‖ ≤ 2 * r) : (u' - u) * ‖W u‖ ≤ 6 * r := by
  set τ := u' - u with hτdef
  have hτ : 0 ≤ τ := by linarith
  have hub : u + τ ≤ b := by linarith [hu'.2]
  have hΛτ : Λ * τ ^ 2 ≤ 1 / 8 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hΛ) hsmall
    exact pow_le_pow_left₀ hτ (by linarith [hu.1, hu'.2]) 2
  have hsup := geo_sup hΛ hY hW hA hu.1 hτ hub (by linarith)
  have key := geo_taylor hΛ hY hW hA hu.1 hτ hub hsup u' ⟨huu, by linarith⟩
  have hW0 : 0 ≤ ‖W u‖ := norm_nonneg _
  have h1 : τ * ‖W u‖ ≤ ‖Y u'‖ + ‖Y u‖ +
      Λ * (2 * (‖Y u‖ + τ * ‖W u‖)) * (u' - u) ^ 2 := by
    have : τ • W u = (Y u' - Y u) - (Y u' - Y u - (u' - u) • W u) := by
      rw [hτdef]; abel
    calc τ * ‖W u‖ = ‖τ • W u‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ]
      _ = ‖(Y u' - Y u) - (Y u' - Y u - (u' - u) • W u)‖ := congrArg norm this
      _ ≤ ‖Y u' - Y u‖ + ‖Y u' - Y u - (u' - u) • W u‖ := norm_sub_le _ _
      _ ≤ (‖Y u'‖ + ‖Y u‖) + Λ * (2 * (‖Y u‖ + τ * ‖W u‖)) * (u' - u) ^ 2 :=
          add_le_add (norm_sub_le _ _) key
  rw [← hτdef] at h1
  have h2 : Λ * (2 * (‖Y u‖ + τ * ‖W u‖)) * τ ^ 2 ≤ (1 / 8) * (2 * (2 * r + τ * ‖W u‖)) := by
    have hpos : 0 ≤ 2 * (‖Y u‖ + τ * ‖W u‖) := by positivity
    calc Λ * (2 * (‖Y u‖ + τ * ‖W u‖)) * τ ^ 2 = (Λ * τ ^ 2) * (2 * (‖Y u‖ + τ * ‖W u‖)) := by
          ring
      _ ≤ (1 / 8) * (2 * (‖Y u‖ + τ * ‖W u‖)) := mul_le_mul_of_nonneg_right hΛτ hpos
      _ ≤ (1 / 8) * (2 * (2 * r + τ * ‖W u‖)) := by gcongr
  linarith

theorem hasDerivWithinAt_reflect {F F' : ℝ → E} {a b : ℝ}
    (h : ∀ s ∈ Icc a b, HasDerivWithinAt F (F' s) (Icc a b) s) :
    ∀ s ∈ Icc (-b) (-a), HasDerivWithinAt (fun x => F (-x)) (-F' (-s)) (Icc (-b) (-a)) s := by
  intro s hs
  have hs' : -s ∈ Icc a b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h3 := (h (-s) hs').scomp s ((hasDerivAt_neg s).hasDerivWithinAt)
    (fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩ : MapsTo (fun x : ℝ => -x)
      (Icc (-b) (-a)) (Icc a b))
  simpa [Function.comp_def, neg_one_smul] using h3

/-- Exit time backward, by time reversal. -/
theorem geo_exit_back {Y W A : ℝ → E} {a b Λ r u u' : ℝ} (hΛ : 0 ≤ Λ)
    (hY : ∀ s ∈ Icc a b, HasDerivWithinAt Y (W s) (Icc a b) s)
    (hW : ∀ s ∈ Icc a b, HasDerivWithinAt W (A s) (Icc a b) s)
    (hA : ∀ s ∈ Icc a b, ‖A s‖ ≤ Λ * ‖Y s‖) (hsmall : Λ * (b - a) ^ 2 ≤ 1 / 8)
    (hu : u ∈ Icc a b) (hu' : u' ∈ Icc a b) (huu : u' ≤ u)
    (hYu : ‖Y u‖ ≤ 2 * r) (hYu' : ‖Y u'‖ ≤ 2 * r) : (u - u') * ‖W u‖ ≤ 6 * r := by
  have hY' := hasDerivWithinAt_reflect hY
  have hW' : ∀ s ∈ Icc (-b) (-a), HasDerivWithinAt (fun x => -W (-x)) (A (-s))
      (Icc (-b) (-a)) s := fun s hs => by
    have := (hasDerivWithinAt_reflect hW s hs).fun_neg
    simpa only [neg_neg] using this
  have := geo_exit (Y := fun x => Y (-x)) (W := fun x => -W (-x)) (A := fun x => A (-x))
    (a := -b) (b := -a) (u := -u) (u' := -u') hΛ hY' hW'
    (fun s hs => hA (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    (by rw [show -a - -b = b - a by ring]; exact hsmall)
    ⟨by linarith [hu.2], by linarith [hu.1]⟩ ⟨by linarith [hu'.2], by linarith [hu'.1]⟩
    (by linarith) (by simpa using hYu) (by simpa using hYu')
  simpa [norm_neg, show -u' - -u = u - u' by ring] using this

/-- The occupation set `E = {u ∈ [u₀,t] : |Y(u)| ≤ 2r}` has `|E| ≤ 12 r / |W(u)|` for any `u ∈ E`
(l.1349-1354, "|E| ≤ Cr/|W(u)|"). -/
theorem geo_occupation {Y W A : ℝ → E} {a b Λ r u : ℝ} (hΛ : 0 ≤ Λ)
    (hY : ∀ s ∈ Icc a b, HasDerivWithinAt Y (W s) (Icc a b) s)
    (hW : ∀ s ∈ Icc a b, HasDerivWithinAt W (A s) (Icc a b) s)
    (hA : ∀ s ∈ Icc a b, ‖A s‖ ≤ Λ * ‖Y s‖) (hsmall : Λ * (b - a) ^ 2 ≤ 1 / 8)
    (hu : u ∈ Icc a b) (hYu : ‖Y u‖ ≤ 2 * r) (hWu : 0 < ‖W u‖) :
    {s | s ∈ Icc a b ∧ ‖Y s‖ ≤ 2 * r} ⊆ Icc (u - 6 * r / ‖W u‖) (u + 6 * r / ‖W u‖) ∧
      MeasureTheory.volume {s | s ∈ Icc a b ∧ ‖Y s‖ ≤ 2 * r} ≤
        ENNReal.ofReal (12 * r / ‖W u‖) := by
  have hsub : {s | s ∈ Icc a b ∧ ‖Y s‖ ≤ 2 * r} ⊆
      Icc (u - 6 * r / ‖W u‖) (u + 6 * r / ‖W u‖) := by
    rintro s ⟨hs, hYs⟩
    rcases le_total u s with h | h
    · have := geo_exit hΛ hY hW hA hsmall hu hs h hYu hYs
      have : s - u ≤ 6 * r / ‖W u‖ := by rw [le_div_iff₀ hWu]; exact this
      have h0 : 0 ≤ 6 * r / ‖W u‖ := by linarith
      constructor <;> linarith
    · have := geo_exit_back hΛ hY hW hA hsmall hu hs h hYu hYs
      have : u - s ≤ 6 * r / ‖W u‖ := by rw [le_div_iff₀ hWu]; exact this
      have h0 : 0 ≤ 6 * r / ‖W u‖ := by linarith
      constructor <;> linarith
  refine ⟨hsub, (MeasureTheory.measure_mono hsub).trans (le_of_eq ?_)⟩
  rw [Real.volume_Icc]
  congr 1
  ring

end Geo

/-! ### The relative motion of the pair path (input to `geo_occupation`) -/

section Relative

variable {d : ℕ}

/-- Relative position `Y = x₁ - x₂` and velocity `W = v₁ - v₂` of the pair path: `Ẏ = W` and
`Ẇ = F(x₁) - F(x₂) + (N-1)^{-1}(K^{[R]}(Y) - K^{[R]}(-Y))` (l.1336-1338). -/
theorem pairPath_relative {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ} {N : ℕ}
    {R u₀ t : ℝ} {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hP : IsPairPath K χ f N R u₀ t P) (zz : Phase d × Phase d) :
    (∀ u ∈ Icc u₀ t, HasDerivWithinAt (fun u => (P zz u).1.1 - (P zz u).2.1)
      ((P zz u).1.2 - (P zz u).2.2) (Icc u₀ t) u) ∧
    (∀ u ∈ Icc u₀ t, HasDerivWithinAt (fun u => (P zz u).1.2 - (P zz u).2.2)
      (vlasovForce K (f u) (P zz u).1.1 - vlasovForce K (f u) (P zz u).2.1 +
        ((N : ℝ) - 1)⁻¹ • (KR K χ R ((P zz u).1.1 - (P zz u).2.1) -
          KR K χ R ((P zz u).2.1 - (P zz u).1.1))) (Icc u₀ t) u) := by
  let f1 : Phase d × Phase d →L[ℝ] Phase d := ContinuousLinearMap.fst ℝ (Phase d) (Phase d)
  let f2 : Phase d × Phase d →L[ℝ] Phase d := ContinuousLinearMap.snd ℝ (Phase d) (Phase d)
  let px : Phase d →L[ℝ] Pos d := ContinuousLinearMap.fst ℝ (Pos d) (Pos d)
  let pv : Phase d →L[ℝ] Pos d := ContinuousLinearMap.snd ℝ (Pos d) (Pos d)
  let Lx : Phase d × Phase d →L[ℝ] Pos d := px.comp f1 - px.comp f2
  let Lv : Phase d × Phase d →L[ℝ] Pos d := pv.comp f1 - pv.comp f2
  constructor
  · intro u hu
    have := Lx.hasFDerivAt.comp_hasDerivWithinAt u ((hP zz).2 u hu)
    simpa [Lx, px, f1, f2, Function.comp_def] using this
  · intro u hu
    have := Lv.hasFDerivAt.comp_hasDerivWithinAt u ((hP zz).2 u hu)
    convert this using 1
    · simp [Lv, pv, f1, f2, Function.comp_def]
    · simp only [Lv, pv, f1, f2, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_sub]
      abel

/-- `|Ẇ| ≤ (L + 2 L_R/(N-1))|Y|` (the relative acceleration is bounded by `CL|Y|`, l.1336-1338). -/
theorem rel_accel_le {F : Pos d → Pos d} {G : Pos d → Pos d} {L : ℝ≥0} {LR : ℝ} {N : ℕ}
    (hF : LipschitzWith L F) (hG : ∀ y, ‖G y‖ ≤ LR * ‖y‖) (hN : 2 ≤ N) (x₁ x₂ : Pos d) :
    ‖F x₁ - F x₂ + ((N : ℝ) - 1)⁻¹ • (G (x₁ - x₂) - G (x₂ - x₁))‖ ≤
      ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * ‖x₁ - x₂‖ := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hinv : 0 ≤ ((N : ℝ) - 1)⁻¹ ∧ ((N : ℝ) - 1)⁻¹ ≤ 1 :=
    ⟨inv_nonneg.2 (by linarith), inv_le_one_of_one_le₀ hN1⟩
  have h1 : ‖F x₁ - F x₂‖ ≤ L * ‖x₁ - x₂‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]; exact hF.dist_le_mul _ _
  have h2 : ‖G (x₁ - x₂) - G (x₂ - x₁)‖ ≤ 2 * LR * ‖x₁ - x₂‖ := by
    have := hG (x₂ - x₁)
    rw [norm_sub_rev x₂ x₁] at this
    calc ‖G (x₁ - x₂) - G (x₂ - x₁)‖ ≤ ‖G (x₁ - x₂)‖ + ‖G (x₂ - x₁)‖ := norm_sub_le _ _
      _ ≤ LR * ‖x₁ - x₂‖ + LR * ‖x₁ - x₂‖ := add_le_add (hG _) this
      _ = 2 * LR * ‖x₁ - x₂‖ := by ring
  have hLR : 0 ≤ 2 * LR * ‖x₁ - x₂‖ := (norm_nonneg _).trans h2
  calc _ ≤ ‖F x₁ - F x₂‖ + ‖((N : ℝ) - 1)⁻¹ • (G (x₁ - x₂) - G (x₂ - x₁))‖ := norm_add_le _ _
    _ ≤ L * ‖x₁ - x₂‖ + ((N : ℝ) - 1)⁻¹ * (2 * LR * ‖x₁ - x₂‖) := by
        gcongr
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hinv.1]
        exact mul_le_mul_of_nonneg_left h2 hinv.1
    _ = _ := by ring

end Relative

/-! ### Step 3a (`lem:pair#endpoint-cov`, l.1362-1372): the variation estimate -/

section Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Backward variation estimate: if `δẊ = δV`, `δV̇ = δA` with `|δA| ≤ Λ|δX|` on `[a,b]` and
`Λ(b-a)² ≤ 1/2`, then with `M = 2(|δX(b)| + (b-a)|δV(b)|)`:
`|δX(s) - δX(b) - (s-b)δV(b)| ≤ ΛM(b-s)²` and `|δV(s) - δV(b)| ≤ ΛM(b-s)` (l.1366-1372). -/
theorem variation_backward {X V A : ℝ → E} {a b Λ : ℝ} (hΛ : 0 ≤ Λ) (hab : a ≤ b)
    (hX : ∀ s ∈ Icc a b, HasDerivWithinAt X (V s) (Icc a b) s)
    (hV : ∀ s ∈ Icc a b, HasDerivWithinAt V (A s) (Icc a b) s)
    (hA : ∀ s ∈ Icc a b, ‖A s‖ ≤ Λ * ‖X s‖) (hsmall : Λ * (b - a) ^ 2 ≤ 1 / 2) :
    ∀ s ∈ Icc a b,
      ‖X s - X b - (s - b) • V b‖ ≤ Λ * (2 * (‖X b‖ + (b - a) * ‖V b‖)) * (b - s) ^ 2 ∧
      ‖V s - V b‖ ≤ Λ * (2 * (‖X b‖ + (b - a) * ‖V b‖)) * (b - s) := by
  have hX' := hasDerivWithinAt_reflect hX
  have hV' : ∀ s ∈ Icc (-b) (-a), HasDerivWithinAt (fun x => -V (-x)) (A (-s))
      (Icc (-b) (-a)) s := fun s hs => by
    have := (hasDerivWithinAt_reflect hV s hs).fun_neg
    simpa only [neg_neg] using this
  have hA' : ∀ s ∈ Icc (-b) (-a), ‖A (-s)‖ ≤ Λ * ‖X (-s)‖ := fun s hs =>
    hA (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hτ : 0 ≤ b - a := by linarith
  have hub : -b + (b - a) ≤ -a := by linarith
  have hsup := geo_sup (Y := fun x => X (-x)) (W := fun x => -V (-x)) (A := fun x => A (-x))
    hΛ hX' hV' hA' le_rfl hτ hub hsmall
  have hsup' : ∀ x ∈ Icc (-b) (-b + (b - a)), ‖X (-x)‖ ≤ 2 * (‖X b‖ + (b - a) * ‖V b‖) := by
    intro x hx; simpa using hsup x hx
  intro s hs
  have hs' : -s ∈ Icc (-b) (-b + (b - a)) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  constructor
  · have key := geo_taylor (Y := fun x => X (-x)) (W := fun x => -V (-x)) (A := fun x => A (-x))
      hΛ hX' hV' hA' le_rfl hτ hub hsup' (-s) hs'
    simp only [neg_neg] at key
    have e1 : X s - X b - (-s - -b) • -V b = X s - X b - (s - b) • V b := by
      rw [smul_neg, show -s - -b = -(s - b) by ring, neg_smul, neg_neg]
    have e2 : (-s - -b) ^ 2 = (b - s) ^ 2 := by ring
    rw [e1, e2] at key
    exact key
  · have hsub : Icc (-b) (-s) ⊆ Icc (-b) (-a) := Icc_subset_Icc le_rfl (by linarith [hs.1])
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun x => -V (-x))
      (f' := fun x => A (-x)) (C := Λ * (2 * (‖X b‖ + (b - a) * ‖V b‖))) (a := -b) (b := -s)
      (fun x hx => (hV' x (hsub hx)).mono hsub)
      (fun x hx => (hA' x (hsub (Ico_subset_Icc_self hx))).trans
        (mul_le_mul_of_nonneg_left (hsup' x ⟨(Ico_subset_Icc_self hx).1,
          by linarith [hx.2, hs.1]⟩) hΛ)) (-s) ⟨by linarith [hs.2], le_rfl⟩
    simp only [neg_neg] at this
    rw [show -V s - -V b = -(V s - V b) by abel, norm_neg, show -s - -b = b - s by ring] at this
    exact this

end Variation

/-! ### Step 3b: the endpoint-to-relative-coordinates map is bi-Lipschitz after rescaling the
velocity by `h` (l.1373-1378) -/

section Shear

variable {d : ℕ}

/-- "Composing with its inverse thus gives the identity plus a map of Lipschitz constant less than
`1/2`": a map within `‖a‖/4` of a signed shear `a ↦ σ (a₁ + c a₂, a₂)`, `|c| ≤ 1`, is antilipschitz. -/
theorem antilipschitz_of_near_shear {Φ : Phase d → Phase d} {σ c : ℝ} (hσ : |σ| = 1)
    (hc : |c| ≤ 1)
    (h : ∀ z z' : Phase d, ‖(Φ z' - Φ z) - σ • ((z' - z).1 + c • (z' - z).2, (z' - z).2)‖ ≤
      (1 / 4) * ‖z' - z‖) :
    AntilipschitzWith 4 Φ ∧ LipschitzWith 3 Φ := by
  have hs : ∀ a : Phase d, ‖a‖ ≤ 2 * ‖σ • (a.1 + c • a.2, a.2)‖ ∧
      ‖σ • (a.1 + c • a.2, a.2)‖ ≤ 2 * ‖a‖ := by
    intro a
    rw [norm_smul, Real.norm_eq_abs, hσ, one_mul, Prod.norm_def, Prod.norm_def]
    have h1 : ‖c • a.2‖ ≤ ‖a.2‖ := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) hc
    have h2 : ‖a.1‖ ≤ ‖a.1 + c • a.2‖ + ‖c • a.2‖ := by
      have := norm_sub_le (a.1 + c • a.2) (c • a.2); simpa using this
    have h3 : ‖a.1 + c • a.2‖ ≤ ‖a.1‖ + ‖c • a.2‖ := norm_add_le _ _
    constructor
    · refine max_le ?_ ?_
      · have := le_max_left ‖a.1 + c • a.2‖ ‖a.2‖
        have := le_max_right ‖a.1 + c • a.2‖ ‖a.2‖
        linarith
      · have := le_max_right ‖a.1 + c • a.2‖ ‖a.2‖
        have := norm_nonneg (a.1 + c • a.2)
        linarith
    · refine max_le ?_ ?_
      · have := le_max_left ‖a.1‖ ‖a.2‖
        have := le_max_right ‖a.1‖ ‖a.2‖
        linarith
      · have := le_max_right ‖a.1‖ ‖a.2‖
        have := norm_nonneg a.1
        linarith
  constructor
  · refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hx := h y x
    have hsa := (hs (x - y)).1
    have : ‖σ • ((x - y).1 + c • (x - y).2, (x - y).2)‖ ≤
        ‖Φ x - Φ y‖ + (1 / 4) * ‖x - y‖ := by
      have := norm_sub_le (Φ x - Φ y) ((Φ x - Φ y) - σ • ((x - y).1 + c • (x - y).2, (x - y).2))
      rw [sub_sub_cancel] at this
      linarith
    push_cast
    linarith
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hx := h y x
    have hsa := (hs (x - y)).2
    have h4 : ‖Φ x - Φ y‖ ≤ ‖σ • ((x - y).1 + c • (x - y).2, (x - y).2)‖ +
        ‖(Φ x - Φ y) - σ • ((x - y).1 + c • (x - y).2, (x - y).2)‖ := by
      have := norm_add_le (σ • ((x - y).1 + c • (x - y).2, (x - y).2))
        ((Φ x - Φ y) - σ • ((x - y).1 + c • (x - y).2, (x - y).2))
      rwa [add_sub_cancel] at this
    have := norm_nonneg (x - y)
    push_cast
    linarith

end Shear

/-! ### Step 3c: the pair path's endpoint map is a near-shear -/

section PairShear

variable {d : ℕ}

/-- Positions `(x₁, x₂)` of the pair path. -/
@[expose] def posPair (P : Phase d × Phase d → ℝ → Phase d × Phase d) (zz : Phase d × Phase d)
    (u : ℝ) : Pos d × Pos d := ((P zz u).1.1, (P zz u).2.1)

/-- Velocities `(v₁, v₂)` of the pair path. -/
@[expose] def velPair (P : Phase d × Phase d → ℝ → Phase d × Phase d) (zz : Phase d × Phase d)
    (u : ℝ) : Pos d × Pos d := ((P zz u).1.2, (P zz u).2.2)

/-- The pair accelerations (l.1278-1285) as a function of the positions. -/
@[expose] noncomputable def pairForce (K : Pos d → Pos d) (χ : Pos d → ℝ) (f : ℝ → Phase d → ℝ)
    (N : ℕ) (R u : ℝ) (X : Pos d × Pos d) : Pos d × Pos d :=
  (vlasovForce K (f u) X.1 + ((N : ℝ) - 1)⁻¹ • KR K χ R (X.1 - X.2),
    vlasovForce K (f u) X.2 + ((N : ℝ) - 1)⁻¹ • KR K χ R (X.2 - X.1))

/-- Relative coordinates `(Y(u), h W(u))` of the pair path started from `zz` at time `t`. -/
@[expose] def relMap (P : Phase d × Phase d → ℝ → Phase d × Phase d) (u h : ℝ)
    (zz : Phase d × Phase d) : Phase d :=
  ((P zz u).1.1 - (P zz u).2.1, h • ((P zz u).1.2 - (P zz u).2.2))

theorem pairPath_posvel {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ} {N : ℕ}
    {R u₀ t : ℝ} {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hP : IsPairPath K χ f N R u₀ t P) (zz : Phase d × Phase d) :
    ∀ u ∈ Icc u₀ t,
      HasDerivWithinAt (fun u => posPair P zz u) (velPair P zz u) (Icc u₀ t) u ∧
      HasDerivWithinAt (fun u => velPair P zz u) (pairForce K χ f N R u (posPair P zz u))
        (Icc u₀ t) u := by
  let f1 : Phase d × Phase d →L[ℝ] Phase d := ContinuousLinearMap.fst ℝ (Phase d) (Phase d)
  let f2 : Phase d × Phase d →L[ℝ] Phase d := ContinuousLinearMap.snd ℝ (Phase d) (Phase d)
  let px : Phase d →L[ℝ] Pos d := ContinuousLinearMap.fst ℝ (Pos d) (Pos d)
  let pv : Phase d →L[ℝ] Pos d := ContinuousLinearMap.snd ℝ (Pos d) (Pos d)
  let Lx : Phase d × Phase d →L[ℝ] Pos d × Pos d := (px.comp f1).prod (px.comp f2)
  let Lv : Phase d × Phase d →L[ℝ] Pos d × Pos d := (pv.comp f1).prod (pv.comp f2)
  intro u hu
  constructor
  · have := Lx.hasFDerivAt.comp_hasDerivWithinAt u ((hP zz).2 u hu)
    simpa [Lx, px, f1, f2, Function.comp_def, posPair, velPair] using this
  · have := Lv.hasFDerivAt.comp_hasDerivWithinAt u ((hP zz).2 u hu)
    simpa [Lv, pv, f1, f2, Function.comp_def, posPair, velPair, pairForce] using this

theorem pairForce_lip {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ} {N : ℕ}
    {R u : ℝ} {L LR : ℝ≥0} (hF : LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N) (X X' : Pos d × Pos d) :
    ‖pairForce K χ f N R u X' - pairForce K χ f N R u X‖ ≤
      ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * ‖X' - X‖ := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hc0 : 0 ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  have hc1 : ((N : ℝ) - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
  have h1 : ‖X'.1 - X.1‖ ≤ ‖X' - X‖ := by
    simpa using norm_fst_le (X' - X)
  have h2 : ‖X'.2 - X.2‖ ≤ ‖X' - X‖ := by
    simpa using norm_snd_le (X' - X)
  have hcomp : ∀ a a' b b' : Pos d, ‖a' - a‖ ≤ ‖X' - X‖ → ‖b' - b‖ ≤ ‖X' - X‖ →
      ‖vlasovForce K (f u) a' + ((N : ℝ) - 1)⁻¹ • KR K χ R (a' - b') -
        (vlasovForce K (f u) a + ((N : ℝ) - 1)⁻¹ • KR K χ R (a - b))‖ ≤
        ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * ‖X' - X‖ := by
    intro a a' b b' ha hb
    have e : vlasovForce K (f u) a' + ((N : ℝ) - 1)⁻¹ • KR K χ R (a' - b') -
        (vlasovForce K (f u) a + ((N : ℝ) - 1)⁻¹ • KR K χ R (a - b)) =
        (vlasovForce K (f u) a' - vlasovForce K (f u) a) +
          ((N : ℝ) - 1)⁻¹ • (KR K χ R (a' - b') - KR K χ R (a - b)) := by
      rw [smul_sub]; abel
    rw [e]
    have hF' : ‖vlasovForce K (f u) a' - vlasovForce K (f u) a‖ ≤ L * ‖X' - X‖ := by
      rw [← dist_eq_norm]
      exact (hF.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (by rwa [dist_eq_norm])
        L.2)
    have hK' : ‖KR K χ R (a' - b') - KR K χ R (a - b)‖ ≤ 2 * LR * ‖X' - X‖ := by
      rw [← dist_eq_norm]
      refine (hKR.dist_le_mul _ _).trans ?_
      rw [dist_eq_norm, show a' - b' - (a - b) = (a' - a) - (b' - b) by abel]
      have h3 := norm_sub_le (a' - a) (b' - b)
      have hLR : (0 : ℝ) ≤ LR := LR.2
      calc (LR : ℝ) * ‖a' - a - (b' - b)‖ ≤ LR * (‖X' - X‖ + ‖X' - X‖) :=
            mul_le_mul_of_nonneg_left (h3.trans (add_le_add ha hb)) hLR
        _ = 2 * LR * ‖X' - X‖ := by ring
    have hK0 : 0 ≤ 2 * (LR : ℝ) * ‖X' - X‖ := by positivity
    calc _ ≤ ‖vlasovForce K (f u) a' - vlasovForce K (f u) a‖ +
          ‖((N : ℝ) - 1)⁻¹ • (KR K χ R (a' - b') - KR K χ R (a - b))‖ := norm_add_le _ _
      _ ≤ L * ‖X' - X‖ + ((N : ℝ) - 1)⁻¹ * (2 * LR * ‖X' - X‖) := by
          gcongr
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
          exact mul_le_mul_of_nonneg_left hK' hc0
      _ = _ := by ring
  rw [Prod.norm_def]
  simp only [pairForce, Prod.fst_sub, Prod.snd_sub]
  exact max_le (hcomp _ _ _ _ h1 h2) (hcomp _ _ _ _ h2 h1)

end PairShear

section PairShear2

variable {d : ℕ}

/-- The variation estimate for the pair path, in relative coordinates (l.1366-1378): varying the
endpoint through `ins`, `(Y(u), hW(u))` is within `8Λh²|a|` of the signed free shear. -/
theorem relMap_near_shear {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ} {N : ℕ}
    {R u₀ t h : ℝ} {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hP : IsPairPath K χ f N R u₀ t P)
    (hF : ∀ u ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N) (hh : 0 < h) (hu₀t : u₀ ≤ t)
    (htu : t - u₀ ≤ h) (hsmall : ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * h ^ 2 ≤ 1 / 32)
    {ins : Phase d → Phase d × Phase d} {σ : ℝ}
    (hinsX : ∀ z z' : Phase d, ((ins z').1.1 - (ins z).1.1) - ((ins z').2.1 - (ins z).2.1) =
      σ • (z' - z).1)
    (hinsV : ∀ z z' : Phase d, ((ins z').1.2 - (ins z).1.2) - ((ins z').2.2 - (ins z).2.2) =
      σ • h⁻¹ • (z' - z).2)
    (hinsXn : ∀ z z' : Phase d,
      ‖(((ins z').1.1 - (ins z).1.1, (ins z').2.1 - (ins z).2.1) : Pos d × Pos d)‖ ≤
        ‖(z' - z).1‖)
    (hinsVn : ∀ z z' : Phase d,
      ‖(((ins z').1.2 - (ins z).1.2, (ins z').2.2 - (ins z).2.2) : Pos d × Pos d)‖ ≤
        h⁻¹ * ‖(z' - z).2‖)
    {u : ℝ} (hu : u ∈ Icc u₀ t) (z z' : Phase d) :
    ‖(relMap P u h (ins z') - relMap P u h (ins z)) -
        σ • ((z' - z).1 + ((u - t) / h) • (z' - z).2, (z' - z).2)‖ ≤ (1 / 4) * ‖z' - z‖ := by
  set Λ : ℝ := (L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR) with hΛdef
  have hΛ : 0 ≤ Λ := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have : 0 ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
    positivity
  set ζ := ins z
  set ζ' := ins z'
  set a := z' - z
  have hd := pairPath_posvel hP ζ
  have hd' := pairPath_posvel hP ζ'
  have hX : ∀ s ∈ Icc u₀ t, HasDerivWithinAt (fun s => posPair P ζ' s - posPair P ζ s)
      (velPair P ζ' s - velPair P ζ s) (Icc u₀ t) s := fun s hs => (hd' s hs).1.sub (hd s hs).1
  have hV : ∀ s ∈ Icc u₀ t, HasDerivWithinAt (fun s => velPair P ζ' s - velPair P ζ s)
      (pairForce K χ f N R s (posPair P ζ' s) - pairForce K χ f N R s (posPair P ζ s))
      (Icc u₀ t) s := fun s hs => (hd' s hs).2.sub (hd s hs).2
  have hA : ∀ s ∈ Icc u₀ t, ‖pairForce K χ f N R s (posPair P ζ' s) -
      pairForce K χ f N R s (posPair P ζ s)‖ ≤ Λ * ‖posPair P ζ' s - posPair P ζ s‖ :=
    fun s hs => pairForce_lip (hF s hs) hKR hN _ _
  have hsm : Λ * (t - u₀) ^ 2 ≤ 1 / 2 := by
    have : (t - u₀) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (by linarith) htu 2
    nlinarith [mul_le_mul_of_nonneg_left this hΛ]
  obtain ⟨v1, v2⟩ := variation_backward hΛ hu₀t hX hV hA hsm u hu
  -- endpoint values
  have hPt : P ζ t = ζ := (hP ζ).1
  have hPt' : P ζ' t = ζ' := (hP ζ').1
  have hXt : posPair P ζ' t - posPair P ζ t = ((ζ'.1.1 - ζ.1.1, ζ'.2.1 - ζ.2.1) : Pos d × Pos d) := by
    simp [posPair, hPt, hPt']
  have hVt : velPair P ζ' t - velPair P ζ t = ((ζ'.1.2 - ζ.1.2, ζ'.2.2 - ζ.2.2) : Pos d × Pos d) := by
    simp [velPair, hPt, hPt']
  rw [hXt, hVt] at v1 v2
  set M := 2 * (‖((ζ'.1.1 - ζ.1.1, ζ'.2.1 - ζ.2.1) : Pos d × Pos d)‖ +
    (t - u₀) * ‖((ζ'.1.2 - ζ.1.2, ζ'.2.2 - ζ.2.2) : Pos d × Pos d)‖)
  have ha1 : ‖a.1‖ ≤ ‖a‖ := norm_fst_le a
  have ha2 : ‖a.2‖ ≤ ‖a‖ := norm_snd_le a
  have hM : M ≤ 4 * ‖a‖ := by
    have e1 := hinsXn z z'
    have e2 := hinsVn z z'
    have e3 : (t - u₀) * ‖((ζ'.1.2 - ζ.1.2, ζ'.2.2 - ζ.2.2) : Pos d × Pos d)‖ ≤ ‖a.2‖ := by
      calc _ ≤ h * (h⁻¹ * ‖a.2‖) :=
            mul_le_mul htu e2 (norm_nonneg _) hh.le
        _ = ‖a.2‖ := by field_simp
    simp only [M]
    linarith
  -- relative projections
  set e1 := posPair P ζ' u - posPair P ζ u -
    ((ζ'.1.1 - ζ.1.1, ζ'.2.1 - ζ.2.1) : Pos d × Pos d) -
    (u - t) • ((ζ'.1.2 - ζ.1.2, ζ'.2.2 - ζ.2.2) : Pos d × Pos d) with he1
  set e2 := velPair P ζ' u - velPair P ζ u -
    ((ζ'.1.2 - ζ.1.2, ζ'.2.2 - ζ.2.2) : Pos d × Pos d) with he2
  have hvec : (relMap P u h ζ' - relMap P u h ζ) -
      σ • (a.1 + ((u - t) / h) • a.2, a.2) = (e1.1 - e1.2, h • (e2.1 - e2.2)) := by
    have hx := hinsX z z'
    have hv := hinsV z z'
    simp only [relMap, he1, he2, posPair, velPair, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, Prod.mk_sub_mk, Prod.smul_mk]
    ext1
    · simp only
      have : σ • (a.1 + ((u - t) / h) • a.2) = (ζ'.1.1 - ζ.1.1 - (ζ'.2.1 - ζ.2.1)) +
          (u - t) • (ζ'.1.2 - ζ.1.2 - (ζ'.2.2 - ζ.2.2)) := by
        rw [hx, hv, smul_add, smul_smul, smul_smul, smul_smul, div_eq_mul_inv]
        congr 1
        congr 1
        ring
      rw [this, smul_sub, smul_sub, smul_sub]
      abel
    · simp only
      have : σ • a.2 = h • (ζ'.1.2 - ζ.1.2 - (ζ'.2.2 - ζ.2.2)) := by
        rw [hv, smul_comm h σ, smul_smul h h⁻¹, mul_inv_cancel₀ hh.ne', one_smul]
      rw [this, ← smul_sub, ← smul_sub]
      congr 1
      abel
  rw [hvec, Prod.norm_def]
  have htu' : t - u ≤ h := by linarith [hu.1]
  have htu0 : 0 ≤ t - u := by linarith [hu.2]
  have hp1 : ‖e1.1 - e1.2‖ ≤ 2 * ‖e1‖ :=
    (norm_sub_le _ _).trans (by linarith [norm_fst_le e1, norm_snd_le e1])
  have hp2 : ‖e2.1 - e2.2‖ ≤ 2 * ‖e2‖ :=
    (norm_sub_le _ _).trans (by linarith [norm_fst_le e2, norm_snd_le e2])
  have hv1 : ‖e1‖ ≤ Λ * M * (t - u) ^ 2 := by
    have : e1 = posPair P ζ' u - posPair P ζ u -
        ((ζ'.1.1 - ζ.1.1, ζ'.2.1 - ζ.2.1) : Pos d × Pos d) -
        (u - t) • ((ζ'.1.2 - ζ.1.2, ζ'.2.2 - ζ.2.2) : Pos d × Pos d) := rfl
    rw [this]; exact v1
  have hv2 : ‖e2‖ ≤ Λ * M * (t - u) := v2
  have hM0 : 0 ≤ M := by positivity
  have hsq : (t - u) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ htu0 htu' 2
  have hb1 : ‖e1.1 - e1.2‖ ≤ 8 * (Λ * h ^ 2) * ‖a‖ := by
    calc ‖e1.1 - e1.2‖ ≤ 2 * (Λ * M * (t - u) ^ 2) := hp1.trans (by linarith)
      _ ≤ 2 * (Λ * (4 * ‖a‖) * h ^ 2) := by gcongr
      _ = 8 * (Λ * h ^ 2) * ‖a‖ := by ring
  have hb2 : ‖h • (e2.1 - e2.2)‖ ≤ 8 * (Λ * h ^ 2) * ‖a‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    calc h * ‖e2.1 - e2.2‖ ≤ h * (2 * (Λ * M * (t - u))) :=
          mul_le_mul_of_nonneg_left (hp2.trans (by linarith)) hh.le
      _ ≤ h * (2 * (Λ * (4 * ‖a‖) * h)) := by gcongr
      _ = 8 * (Λ * h ^ 2) * ‖a‖ := by ring
  have ha0 : 0 ≤ ‖a‖ := norm_nonneg _
  have hfin : 8 * (Λ * h ^ 2) * ‖a‖ ≤ 1 / 4 * ‖a‖ := by nlinarith
  exact max_le (hb1.trans hfin) (hb2.trans hfin)

end PairShear2

/-! ### Step 5 (`lem:pair#occupation`, eq:occupation l.1356-1361) -/

section Occupation

open MeasureTheory
open scoped ENNReal

/-- eq:occupation, first inequality (l.1356-1361): for `J ≥ 0` supported in `E` and `p ≥ 1`,
`(∫ J)^p ≤ |E|^{p-1} ∫_E J^p`. -/
theorem occupation_holder {E : Set ℝ} {J : ℝ → ℝ≥0∞} (hJ : AEMeasurable J)
    (hsupp : ∀ u ∉ E, J u = 0) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ u, J u) ^ p ≤ volume E ^ (p - 1) * ∫⁻ u in E, J u ^ p := by
  have hEJ : ∫⁻ u in E, J u = ∫⁻ u, J u :=
    setLIntegral_eq_of_support_subset (fun u hu => by
      by_contra h; exact hu (hsupp u h))
  rw [← hEJ]
  rcases hp.eq_or_lt with h1 | h1
  · subst h1; simp
  have hpq := Real.HolderConjugate.conjExponent h1
  set q := p.conjExponent
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict E) hpq hJ.restrict
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, setLIntegral_const, one_mul] at key
  have hp0 : 0 ≤ p := by linarith
  calc (∫⁻ u in E, J u) ^ p
      ≤ ((∫⁻ u in E, J u ^ p) ^ (1 / p) * volume E ^ (1 / q)) ^ p :=
        ENNReal.rpow_le_rpow key hp0
    _ = (∫⁻ u in E, J u ^ p) * volume E ^ (p - 1) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        have hq : 1 / q * p = p - 1 := by
          have hp1 : p - 1 ≠ 0 := by linarith
          simp only [q, Real.conjExponent]
          field_simp
        rw [hq, one_div_mul_cancel (by linarith : p ≠ 0), ENNReal.rpow_one]
    _ = _ := mul_comm _ _

/-- eq:occupation, second inequality: if `|E| ≤ c u` for every `u ∈ E`, then
`(∫ J)^p ≤ ∫_E c^{p-1} J^p` (with `c u = C r/|W(u)|` from `geo_occupation`). -/
theorem occupation_weighted {E : Set ℝ} (hE : MeasurableSet E) {J c : ℝ → ℝ≥0∞}
    (hJ : Measurable J) (hsupp : ∀ u ∉ E, J u = 0) {p : ℝ} (hp : 1 ≤ p)
    (hc : ∀ u ∈ E, volume E ≤ c u) :
    (∫⁻ u, J u) ^ p ≤ ∫⁻ u in E, c u ^ (p - 1) * J u ^ p := by
  refine (occupation_holder hJ.aemeasurable hsupp hp).trans ?_
  rw [← lintegral_const_mul _ (hJ.pow_const p)]
  refine setLIntegral_mono' hE fun u hu => ?_
  gcongr
  exact hc u hu


end Occupation

/-! ### Step 3d: volume of preimages under antilipschitz maps (change of variables, l.1362-1378) -/

section Volume

open MeasureTheory
open scoped ENNReal

variable {d : ℕ}


/-- Linear coordinates `Phase d ≃L (Fin d ⊕ Fin d → ℝ)`. -/
@[expose] noncomputable def phaseCoordL (d : ℕ) : Phase d ≃L[ℝ] (Fin d ⊕ Fin d → ℝ) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).prodCongr
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ))).trans
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin d) (Fin d) (fun _ => ℝ)).symm

/-- The same map as a measurable equivalence. -/
@[expose] noncomputable def phaseCoordM (d : ℕ) : Phase d ≃ᵐ (Fin d ⊕ Fin d → ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.prodCongr
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin d => ℝ)).symm

theorem phaseCoordL_eq (d : ℕ) : ⇑(phaseCoordL d) = ⇑(phaseCoordM d) := rfl

theorem phaseCoordL_symm_eq (d : ℕ) : ⇑(phaseCoordL d).symm = ⇑(phaseCoordM d).symm := rfl

theorem phaseCoordM_symm_measurePreserving (d : ℕ) :
    MeasurePreserving (phaseCoordM d).symm volume volume := by
  have h1 : MeasurePreserving (phaseCoordM d) volume volume :=
    ((PiLp.volume_preserving_ofLp (Fin d)).prod (PiLp.volume_preserving_ofLp (Fin d))).trans
      (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin d ⊕ Fin d => ℝ)).symm
  exact h1.symm

/-- Volume of preimages under an antilipschitz map of phase space ("Jacobian bounded away from
zero", l.1362-1376; route: Hausdorff measure, `hausdorffMeasure_preimage_le`). -/
theorem volume_preimage_le_of_antilipschitz (d : ℕ) : ∃ A : ℝ≥0, ∀ {K : ℝ≥0}
    {Φ : Phase d → Phase d}, AntilipschitzWith K Φ → ∀ S : Set (Phase d),
      volume (Φ ⁻¹' S) ≤ ((A * K : ℝ≥0) : ℝ≥0∞) ^ (d + d) * volume S := by
  set eL := phaseCoordL d
  set eM := phaseCoordM d
  refine ⟨‖(eL : Phase d →L[ℝ] (Fin d ⊕ Fin d → ℝ))‖₊ * ‖(eL.symm : (Fin d ⊕ Fin d → ℝ) →L[ℝ] Phase d)‖₊, ?_⟩
  intro K Φ hΦ S
  have hL : AntilipschitzWith ‖(eL.symm : (Fin d ⊕ Fin d → ℝ) →L[ℝ] Phase d)‖₊ eL :=
    (eL.symm : (Fin d ⊕ Fin d → ℝ) →L[ℝ] Phase d).lipschitz.to_rightInverse (fun z => eL.symm_apply_apply z)
  have hLs : AntilipschitzWith ‖(eL : Phase d →L[ℝ] (Fin d ⊕ Fin d → ℝ))‖₊ eL.symm :=
    (eL : Phase d →L[ℝ] (Fin d ⊕ Fin d → ℝ)).lipschitz.to_rightInverse (fun z => eL.apply_symm_apply z)
  set Ψ : (Fin d ⊕ Fin d → ℝ) → (Fin d ⊕ Fin d → ℝ) := eL ∘ Φ ∘ eL.symm
  have hΨ : AntilipschitzWith (‖(eL : Phase d →L[ℝ] (Fin d ⊕ Fin d → ℝ))‖₊ * K * ‖(eL.symm : (Fin d ⊕ Fin d → ℝ) →L[ℝ] Phase d)‖₊)
      Ψ := hL.comp (hΦ.comp hLs)
  have hmp := phaseCoordM_symm_measurePreserving d
  have hpre : eM.symm ⁻¹' (Φ ⁻¹' S) = Ψ ⁻¹' (eM.symm ⁻¹' S) := by
    ext x
    simp only [mem_preimage, Ψ, Function.comp_apply]
    rw [phaseCoordL_eq, phaseCoordL_symm_eq, MeasurableEquiv.symm_apply_apply]
  have key := hΨ.hausdorffMeasure_preimage_le (Nat.cast_nonneg (Fintype.card (Fin d ⊕ Fin d)))
    (eM.symm ⁻¹' S)
  have hH : (μH[(Fintype.card (Fin d ⊕ Fin d) : ℝ)] : Measure (Fin d ⊕ Fin d → ℝ)) = volume :=
    hausdorffMeasure_pi_real
  rw [hH] at key
  rw [← hmp.measure_preimage_equiv, hpre, ← hmp.measure_preimage_equiv S]
  refine key.trans (le_of_eq ?_)
  congr 1
  rw [ENNReal.rpow_natCast]
  simp only [Fintype.card_sum, Fintype.card_fin]
  congr 1
  push_cast
  ring

/-- Integral form: `∫ G ∘ Φ ≤ (AK)^{2d} ∫ G`. -/
theorem lintegral_comp_le_of_antilipschitz (d : ℕ) : ∃ A : ℝ≥0, ∀ {K : ℝ≥0}
    {Φ : Phase d → Phase d}, AntilipschitzWith K Φ → Measurable Φ →
      ∀ {G : Phase d → ℝ≥0∞}, Measurable G →
        ∫⁻ z, G (Φ z) ≤ ((A * K : ℝ≥0) : ℝ≥0∞) ^ (d + d) * ∫⁻ z, G z := by
  obtain ⟨A, hA⟩ := volume_preimage_le_of_antilipschitz d
  refine ⟨A, fun {K Φ} hΦ hΦm {G} hG => ?_⟩
  rw [← lintegral_map hG hΦm, ← smul_eq_mul, ← lintegral_smul_measure]
  refine lintegral_mono' ?_ le_rfl
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.map_apply hΦm hs, Measure.smul_apply, smul_eq_mul]
  exact hA hΦ s


end Volume

/-! ### Step 4 (`lem:pair#occint`, eq:occint l.1380-1392) -/

section Occint

open MeasureTheory Metric
open scoped ENNReal

variable {d : ℕ}

/-- `∫_{|W| ≤ 1} |W|^{-b'} dW < ∞` for `b' < d` (l.1389). -/
theorem lintegral_ball_rpow_lt_top (hd : 1 ≤ d) {b' : ℝ} (hbd : b' < d) :
    ∫⁻ W in ball (0 : Pos d) 1, ENNReal.ofReal (‖W‖ ^ (-b')) < ⊤ := by
  haveI : Nontrivial (Pos d) := by
    have : 0 < Module.finrank ℝ (Pos d) := by simp; omega
    exact Module.nontrivial_of_finrank_pos this
  have hI : IntegrableOn (fun W : Pos d => ‖W‖ ^ (-b')) (ball (0 : Pos d) 1) := by
    rw [integrableOn_fun_norm_addHaar (μ := (volume : Measure (Pos d))) (f := fun y => y ^ (-b'))]
    have hfin : Module.finrank ℝ (Pos d) = d := by simp
    rw [hfin]
    have h1 : IntervalIntegrable (fun y : ℝ => y ^ ((d : ℝ) - 1 - b')) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h2 : IntegrableOn (fun y : ℝ => y ^ ((d : ℝ) - 1 - b')) (Ioo 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 h1).mono_set
        Ioo_subset_Ioc_self
    refine h2.congr_fun (fun y hy => ?_) measurableSet_Ioo
    rw [smul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_add hy.1]
    congr 1
    push_cast [Nat.cast_sub hd]
    ring
  exact hI.setLIntegral_lt_top

/-- Reflection-translation invariance of Lebesgue measure on `Pos d`. -/
theorem lintegral_sub_left_eq_self' {m : Pos d → ℝ≥0∞} (hm : Measurable m) (v₀ : Pos d) :
    ∫⁻ W, m (v₀ - W) = ∫⁻ W, m W := by
  have hmap := Measure.map_addHaar_smul (volume : Measure (Pos d)) (r := -1) (by norm_num)
  have h1 : ENNReal.ofReal |((-1 : ℝ) ^ Module.finrank ℝ (Pos d))⁻¹| = 1 := by
    rw [abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one, ENNReal.ofReal_one]
  rw [h1, one_smul] at hmap
  have hm' : Measurable fun W : Pos d => m (v₀ + W) := hm.comp (measurable_const_add v₀)
  calc ∫⁻ W, m (v₀ - W) = ∫⁻ W, (fun W => m (v₀ + W)) ((-1 : ℝ) • W) := by
        congr 1; funext W; simp [sub_eq_add_neg]
    _ = ∫⁻ W, m (v₀ + W) ∂(Measure.map (fun W : Pos d => (-1 : ℝ) • W) volume) :=
        (lintegral_map hm' (measurable_const_smul _)).symm
    _ = ∫⁻ W, m (v₀ + W) := by rw [hmap]
    _ = ∫⁻ W, m W := lintegral_add_left_eq_self m v₀

/-- The integral of eq:occint after the change of variables (l.1385-1390):
`∫_{|Y| ≤ ρ} ∫ |W|^{-b'} m(v₀ - W) dW dY ≤ |B_ρ| (‖m‖_∞ ∫_{|W|<1} |W|^{-b'} + ‖m‖₁)`. -/
theorem occint_core {b' : ℝ} (hb0 : 0 ≤ b') {m : Pos d → ℝ≥0∞} (hm : Measurable m)
    {Minf M1 : ℝ≥0∞} (hmi : ∀ v, m v ≤ Minf) (hm1 : ∫⁻ v, m v ≤ M1) (v₀ : Pos d) (ρ : ℝ) :
    ∫⁻ z : Phase d, (closedBall (0 : Pos d) ρ).indicator 1 z.1 *
        ENNReal.ofReal (‖z.2‖ ^ (-b')) * m (v₀ - z.2) ≤
      volume (closedBall (0 : Pos d) ρ) *
        (Minf * (∫⁻ W in ball (0 : Pos d) 1, ENNReal.ofReal (‖W‖ ^ (-b'))) + M1) := by
  have hW : Measurable fun W : Pos d => ENNReal.ofReal (‖W‖ ^ (-b')) * m (v₀ - W) :=
    (measurable_norm.pow_const _).ennreal_ofReal.mul (hm.comp (measurable_const.sub measurable_id))
  have hind : Measurable fun Y : Pos d =>
      (closedBall (0 : Pos d) ρ).indicator (1 : Pos d → ℝ≥0∞) Y :=
    measurable_one.indicator measurableSet_closedBall
  have hJ : ∫⁻ W, ENNReal.ofReal (‖W‖ ^ (-b')) * m (v₀ - W) ≤
      Minf * (∫⁻ W in ball (0 : Pos d) 1, ENNReal.ofReal (‖W‖ ^ (-b'))) + M1 := by
    rw [← lintegral_add_compl _ (measurableSet_ball (x := (0 : Pos d)) (ε := 1))]
    refine add_le_add (α := ℝ≥0∞) ?_ ?_
    · calc ∫⁻ W in ball (0 : Pos d) 1, ENNReal.ofReal (‖W‖ ^ (-b')) * m (v₀ - W)
          ≤ ∫⁻ W in ball (0 : Pos d) 1, ENNReal.ofReal (‖W‖ ^ (-b')) * Minf :=
            lintegral_mono fun W => by gcongr; exact hmi _
        _ = _ := by
            rw [lintegral_mul_const _ (measurable_norm.pow_const _).ennreal_ofReal, mul_comm]
    · calc ∫⁻ W in (ball (0 : Pos d) 1)ᶜ, ENNReal.ofReal (‖W‖ ^ (-b')) * m (v₀ - W)
          ≤ ∫⁻ W in (ball (0 : Pos d) 1)ᶜ, m (v₀ - W) := by
            refine setLIntegral_mono' measurableSet_ball.compl fun W hW' => ?_
            have h1 : 1 ≤ ‖W‖ := by simpa using hW'
            have : ‖W‖ ^ (-b') ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
            calc ENNReal.ofReal (‖W‖ ^ (-b')) * m (v₀ - W) ≤ 1 * m (v₀ - W) := by
                  gcongr; exact ENNReal.ofReal_le_one.2 this
              _ = m (v₀ - W) := one_mul _
        _ ≤ ∫⁻ W, m (v₀ - W) := setLIntegral_le_lintegral _ _
        _ = ∫⁻ W, m W := lintegral_sub_left_eq_self' hm v₀
        _ ≤ M1 := hm1
  have hall : Measurable fun z : Phase d => (closedBall (0 : Pos d) ρ).indicator
      (1 : Pos d → ℝ≥0∞) z.1 * ENNReal.ofReal (‖z.2‖ ^ (-b')) * m (v₀ - z.2) :=
    ((hind.comp measurable_fst).mul
      ((measurable_norm.comp measurable_snd).pow_const _).ennreal_ofReal).mul
      (hm.comp (measurable_const.sub measurable_snd))
  rw [Measure.volume_eq_prod, lintegral_prod _ hall.aemeasurable]
  simp_rw [mul_assoc]
  simp_rw [lintegral_const_mul _ hW]
  rw [lintegral_mul_const _ hind, lintegral_indicator_one measurableSet_closedBall]
  gcongr

/-- `occint_core` with the extended-real weight `‖W‖ₑ^{-b'}` (equal to `ofReal (‖W‖^{-b'})` off the
null set `{W = 0}`; `= ⊤` at `W = 0` for `b' > 0`). -/
theorem occint_core_enorm (hd : 1 ≤ d) {b' : ℝ} (hb0 : 0 ≤ b') {m : Pos d → ℝ≥0∞}
    (hm : Measurable m) {Minf M1 : ℝ≥0∞} (hmi : ∀ v, m v ≤ Minf) (hm1 : ∫⁻ v, m v ≤ M1)
    (v₀ : Pos d) (ρ : ℝ) :
    ∫⁻ z : Phase d, (closedBall (0 : Pos d) ρ).indicator 1 z.1 *
        ‖z.2‖ₑ ^ (-b') * m (v₀ - z.2) ≤
      volume (closedBall (0 : Pos d) ρ) *
        (Minf * (∫⁻ W in ball (0 : Pos d) 1, ENNReal.ofReal (‖W‖ ^ (-b'))) + M1) := by
  haveI : Nontrivial (Pos d) := by
    have : 0 < Module.finrank ℝ (Pos d) := by simp; omega
    exact Module.nontrivial_of_finrank_pos this
  have hnull : ∀ᵐ z : Phase d, z.2 ≠ 0 := by
    rw [ae_iff]
    have : {z : Phase d | ¬z.2 ≠ 0} = univ ×ˢ {0} := by ext z; simp
    rw [this, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]
  refine le_of_eq_of_le (lintegral_congr_ae (hnull.mono fun z hz => ?_)) (occint_core hb0 hm hmi hm1 v₀ ρ)
  simp only
  rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hz)]

/-- Rescaling the velocity: `∫ F(x, c v) = |c|^{-d} ∫ F`. -/
theorem lintegral_scale_vel {c : ℝ} (hc : c ≠ 0) {F : Phase d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z : Phase d, F (z.1, c • z.2) = ENNReal.ofReal |(c ^ d)⁻¹| * ∫⁻ z, F z := by
  have hfin : Module.finrank ℝ (Pos d) = d := by simp
  have hFc : Measurable fun z : Phase d => F (z.1, c • z.2) :=
    hF.comp (measurable_fst.prodMk (measurable_snd.const_smul c))
  rw [Measure.volume_eq_prod, lintegral_prod _ hFc.aemeasurable, lintegral_prod _ hF.aemeasurable,
    ← lintegral_const_mul _ (hF.lintegral_prod_right')]
  refine lintegral_congr fun x => ?_
  have hmap := Measure.map_addHaar_smul (volume : Measure (Pos d)) hc
  rw [hfin] at hmap
  rw [← smul_eq_mul, ← lintegral_smul_measure, ← hmap]
  exact (lintegral_map (hF.comp measurable_prodMk_left) (measurable_const_smul c)).symm


/-- Change of variables with the velocity rescaled by `h` (l.1377-1378: "the rescaling of the
velocity in the domain and range cancels in the determinant"). -/
theorem lintegral_comp_rescaled (d : ℕ) : ∃ A : ℝ≥0, ∀ {Φ : Phase d → Phase d},
    AntilipschitzWith 4 Φ → LipschitzWith 3 Φ → ∀ {h : ℝ}, 0 < h →
    ∀ {G : Phase d → ℝ≥0∞}, Measurable G →
      ∫⁻ z : Phase d, G ((Φ (z.1, h • z.2)).1, h⁻¹ • (Φ (z.1, h • z.2)).2) ≤
        ((A * 4 : ℝ≥0) : ℝ≥0∞) ^ (d + d) * ∫⁻ z, G z := by
  obtain ⟨A, hA⟩ := lintegral_comp_le_of_antilipschitz d
  refine ⟨A, fun {Φ} hanti hlip {h} hh {G} hG => ?_⟩
  have hGd : Measurable fun y : Phase d => G (y.1, h⁻¹ • y.2) :=
    hG.comp (measurable_fst.prodMk (measurable_snd.const_smul h⁻¹))
  have hΦm : Measurable Φ := hlip.continuous.measurable
  have hF : Measurable fun y : Phase d => G ((Φ y).1, h⁻¹ • (Φ y).2) := hGd.comp hΦm
  rw [lintegral_scale_vel (F := fun y => G ((Φ y).1, h⁻¹ • (Φ y).2)) hh.ne' hF]
  have h1 := hA hanti hΦm hGd
  have h2 := lintegral_scale_vel (F := G) (inv_ne_zero hh.ne') hG
  rw [h2] at h1
  have hc : ENNReal.ofReal |(h ^ d)⁻¹| * ENNReal.ofReal |((h⁻¹) ^ d)⁻¹| = 1 := by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, inv_pow, inv_inv,
      inv_mul_cancel₀ (pow_ne_zero _ hh.ne'), abs_one, ENNReal.ofReal_one]
  calc ENNReal.ofReal |(h ^ d)⁻¹| * ∫⁻ y, G ((Φ y).1, h⁻¹ • (Φ y).2)
      ≤ ENNReal.ofReal |(h ^ d)⁻¹| * (((A * 4 : ℝ≥0) : ℝ≥0∞) ^ (d + d) *
          (ENNReal.ofReal |((h⁻¹) ^ d)⁻¹| * ∫⁻ z, G z)) := by gcongr
    _ = (ENNReal.ofReal |(h ^ d)⁻¹| * ENNReal.ofReal |((h⁻¹) ^ d)⁻¹|) *
          (((A * 4 : ℝ≥0) : ℝ≥0∞) ^ (d + d) * ∫⁻ z, G z) := by ring
    _ = _ := by rw [hc, one_mul]

end Occint

section OccintPair

open MeasureTheory Metric
open scoped ENNReal

variable {d : ℕ}

/-- eq:occint for `i = 1` (integrating over the second endpoint `z₂`, l.1380-1390), with the
weight `wt` dominated through the envelope `m` (the shape of lane D's `envelope_L1_Linfty`) and the
velocity drift `|W(u) - (v₁ - v₂)| ≤ P` ("boundedness of the accelerations", l.1379). -/
theorem occint_second (d : ℕ) (hd : 1 ≤ d) : ∃ A : ℝ≥0, ∀ {K : Pos d → Pos d} {χ : Pos d → ℝ}
    {f : ℝ → Phase d → ℝ} {N : ℕ} {R u₀ t h : ℝ} {L LR : ℝ≥0}
    {P : Phase d × Phase d → ℝ → Phase d × Phase d},
    IsPairPath K χ f N R u₀ t P →
    (∀ u ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f u))) →
    LipschitzWith LR (KR K χ R) → 2 ≤ N → 0 < h → u₀ ≤ t → t - u₀ ≤ h →
    ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * h ^ 2 ≤ 1 / 32 →
    ∀ {u : ℝ}, u ∈ Icc u₀ t → ∀ (z₁ : Phase d) {b' : ℝ}, 0 ≤ b' →
    ∀ {wt : Phase d → ℝ} {m : Pos d → ℝ} {M M1 Pd : ℝ}, Measurable m → Integrable m →
    (∀ v, 0 ≤ m v ∧ m v ≤ M) → ∫ v, m v ≤ M1 →
    (∀ x v v' : Pos d, ‖v' - v‖ ≤ Pd → wt (x, v') ≤ m v) →
    (∀ zz : Phase d × Phase d,
      ‖((P zz u).1.2 - (P zz u).2.2) - (zz.1.2 - zz.2.2)‖ ≤ Pd) →
    ∀ r : ℝ,
    ∫⁻ z₂ : Phase d, (closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
        ((P (z₁, z₂) u).1.1 - (P (z₁, z₂) u).2.1) *
        ‖(P (z₁, z₂) u).1.2 - (P (z₁, z₂) u).2.2‖ₑ ^ (-b') *
        ENNReal.ofReal (wt z₂) ≤
      ((A * 4 : ℝ≥0) : ℝ≥0∞) ^ (d + d) * (volume (closedBall (0 : Pos d) (2 * r)) *
        (ENNReal.ofReal M * (∫⁻ W in ball (0 : Pos d) 1, ENNReal.ofReal (‖W‖ ^ (-b'))) +
          ENNReal.ofReal M1)) := by
  obtain ⟨A, hA⟩ := lintegral_comp_rescaled d
  refine ⟨A, ?_⟩
  intro K χ f N R u₀ t h L LR P hP hF hKR hN hh hu₀t htu hsmall u hu z₁ b' hb0 wt m M M1 Pd
    hmeas hmint hmM hmI henv hdrift r
  set ins : Phase d → Phase d × Phase d := fun z => (z₁, (z.1, h⁻¹ • z.2)) with hins
  have hns := relMap_near_shear hP hF hKR hN hh hu₀t htu hsmall (ins := ins) (σ := -1)
    (fun z z' => by simp [ins, sub_eq_add_neg, add_comm])
    (fun z z' => by simp [ins, smul_sub, sub_eq_add_neg, add_comm])
    (fun z z' => by simp [ins, Prod.norm_def])
    (fun z z' => by
      simp only [ins, sub_self, Prod.norm_def, norm_zero, ← smul_sub, norm_smul,
        Real.norm_eq_abs, abs_inv, abs_of_pos hh, Prod.fst_sub, Prod.snd_sub]
      exact max_le (by positivity) le_rfl) hu
  have hc : |(u - t) / h| ≤ 1 := by
    rw [abs_div, abs_of_pos hh, div_le_one hh, abs_of_nonpos (by linarith [hu.2])]
    linarith [hu.1]
  obtain ⟨hanti, hlip⟩ := antilipschitz_of_near_shear (Φ := fun z => relMap P u h (ins z))
    (σ := -1) (c := (u - t) / h) (by norm_num) hc hns
  set G : Phase d → ℝ≥0∞ := fun y => (closedBall (0 : Pos d) (2 * r)).indicator
    (1 : Pos d → ℝ≥0∞) y.1 * ‖y.2‖ₑ ^ (-b') * ENNReal.ofReal (m (z₁.2 - y.2))
    with hGdef
  have hG : Measurable G :=
    (((measurable_one.indicator measurableSet_closedBall).comp measurable_fst).mul
      ((measurable_enorm.comp measurable_snd).pow_const _)).mul
      (hmeas.comp (measurable_const.sub measurable_snd)).ennreal_ofReal
  have hpt : ∀ z₂ : Phase d,
      (closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
        ((P (z₁, z₂) u).1.1 - (P (z₁, z₂) u).2.1) *
        ‖(P (z₁, z₂) u).1.2 - (P (z₁, z₂) u).2.2‖ₑ ^ (-b') *
        ENNReal.ofReal (wt z₂) ≤
      G ((relMap P u h (ins (z₂.1, h • z₂.2))).1,
        h⁻¹ • (relMap P u h (ins (z₂.1, h • z₂.2))).2) := by
    intro z₂
    have hi : ins (z₂.1, h • z₂.2) = (z₁, z₂) := by
      simp only [ins, inv_smul_smul₀ hh.ne']
    rw [hi]
    simp only [G, relMap, inv_smul_smul₀ hh.ne']
    gcongr
    have := henv z₂.1 (z₁.2 - ((P (z₁, z₂) u).1.2 - (P (z₁, z₂) u).2.2)) z₂.2 (by
      have := hdrift (z₁, z₂)
      rw [show z₂.2 - (z₁.2 - ((P (z₁, z₂) u).1.2 - (P (z₁, z₂) u).2.2)) =
        ((P (z₁, z₂) u).1.2 - (P (z₁, z₂) u).2.2) - (z₁.2 - z₂.2) by abel]
      exact this)
    simpa using this
  have hcore := occint_core_enorm (d := d) hd hb0 (m := fun v => ENNReal.ofReal (m v))
    hmeas.ennreal_ofReal (Minf := ENNReal.ofReal M) (M1 := ENNReal.ofReal M1)
    (fun v => ENNReal.ofReal_le_ofReal (hmM v).2)
    (by
      rw [← ofReal_integral_eq_lintegral_ofReal hmint
        (Filter.Eventually.of_forall fun v => (hmM v).1)]
      exact ENNReal.ofReal_le_ofReal hmI) z₁.2 (2 * r)
  calc _ ≤ ∫⁻ z₂ : Phase d, G ((relMap P u h (ins (z₂.1, h • z₂.2))).1,
          h⁻¹ • (relMap P u h (ins (z₂.1, h • z₂.2))).2) := lintegral_mono hpt
    _ ≤ ((A * 4 : ℝ≥0) : ℝ≥0∞) ^ (d + d) * ∫⁻ z, G z := hA hanti hlip hh hG
    _ ≤ _ := by gcongr

/-- eq:occint for `i = 2` (integrating over the first endpoint `z₁`, l.1391: "replace `v₁ - W` by `v₂ + W`"), with the
weight `wt` dominated through the envelope `m` (the shape of lane D's `envelope_L1_Linfty`) and the
velocity drift `|W(u) - (v₁ - v₂)| ≤ P` ("boundedness of the accelerations", l.1379). -/
theorem occint_first (d : ℕ) (hd : 1 ≤ d) : ∃ A : ℝ≥0, ∀ {K : Pos d → Pos d} {χ : Pos d → ℝ}
    {f : ℝ → Phase d → ℝ} {N : ℕ} {R u₀ t h : ℝ} {L LR : ℝ≥0}
    {P : Phase d × Phase d → ℝ → Phase d × Phase d},
    IsPairPath K χ f N R u₀ t P →
    (∀ u ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f u))) →
    LipschitzWith LR (KR K χ R) → 2 ≤ N → 0 < h → u₀ ≤ t → t - u₀ ≤ h →
    ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * h ^ 2 ≤ 1 / 32 →
    ∀ {u : ℝ}, u ∈ Icc u₀ t → ∀ (z₂ : Phase d) {b' : ℝ}, 0 ≤ b' →
    ∀ {wt : Phase d → ℝ} {m : Pos d → ℝ} {M M1 Pd : ℝ}, Measurable m → Integrable m →
    (∀ v, 0 ≤ m v ∧ m v ≤ M) → ∫ v, m v ≤ M1 →
    (∀ x v v' : Pos d, ‖v' - v‖ ≤ Pd → wt (x, v') ≤ m v) →
    (∀ zz : Phase d × Phase d,
      ‖((P zz u).1.2 - (P zz u).2.2) - (zz.1.2 - zz.2.2)‖ ≤ Pd) →
    ∀ r : ℝ,
    ∫⁻ z₁ : Phase d, (closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
        ((P (z₁, z₂) u).1.1 - (P (z₁, z₂) u).2.1) *
        ‖(P (z₁, z₂) u).1.2 - (P (z₁, z₂) u).2.2‖ₑ ^ (-b') *
        ENNReal.ofReal (wt z₁) ≤
      ((A * 4 : ℝ≥0) : ℝ≥0∞) ^ (d + d) * (volume (closedBall (0 : Pos d) (2 * r)) *
        (ENNReal.ofReal M * (∫⁻ W in ball (0 : Pos d) 1, ENNReal.ofReal (‖W‖ ^ (-b'))) +
          ENNReal.ofReal M1)) := by
  obtain ⟨A, hA⟩ := lintegral_comp_rescaled d
  refine ⟨A, ?_⟩
  intro K χ f N R u₀ t h L LR P hP hF hKR hN hh hu₀t htu hsmall u hu z₂ b' hb0 wt m M M1 Pd
    hmeas hmint hmM hmI henv hdrift r
  set ins : Phase d → Phase d × Phase d := fun z => ((z.1, h⁻¹ • z.2), z₂) with hins
  have hns := relMap_near_shear hP hF hKR hN hh hu₀t htu hsmall (ins := ins) (σ := 1)
    (fun z z' => by simp [ins, sub_eq_add_neg, add_comm])
    (fun z z' => by simp [ins, smul_sub, sub_eq_add_neg, add_comm])
    (fun z z' => by simp [ins, Prod.norm_def])
    (fun z z' => by
      simp only [ins, sub_self, Prod.norm_def, norm_zero, ← smul_sub, norm_smul,
        Real.norm_eq_abs, abs_inv, abs_of_pos hh, Prod.fst_sub, Prod.snd_sub]
      first
        | exact max_le (by positivity) le_rfl
        | exact max_le le_rfl (by positivity)) hu
  have hc : |(u - t) / h| ≤ 1 := by
    rw [abs_div, abs_of_pos hh, div_le_one hh, abs_of_nonpos (by linarith [hu.2])]
    linarith [hu.1]
  obtain ⟨hanti, hlip⟩ := antilipschitz_of_near_shear (Φ := fun z => relMap P u h (ins z))
    (σ := 1) (c := (u - t) / h) (by norm_num) hc hns
  set G : Phase d → ℝ≥0∞ := fun y => (closedBall (0 : Pos d) (2 * r)).indicator
    (1 : Pos d → ℝ≥0∞) y.1 * ‖y.2‖ₑ ^ (-b') * ENNReal.ofReal (m (z₂.2 + y.2))
    with hGdef
  have hG : Measurable G :=
    (((measurable_one.indicator measurableSet_closedBall).comp measurable_fst).mul
      ((measurable_enorm.comp measurable_snd).pow_const _)).mul
      (hmeas.comp (measurable_const.add measurable_snd)).ennreal_ofReal
  have hpt : ∀ z₁ : Phase d,
      (closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
        ((P (z₁, z₂) u).1.1 - (P (z₁, z₂) u).2.1) *
        ‖(P (z₁, z₂) u).1.2 - (P (z₁, z₂) u).2.2‖ₑ ^ (-b') *
        ENNReal.ofReal (wt z₁) ≤
      G ((relMap P u h (ins (z₁.1, h • z₁.2))).1,
        h⁻¹ • (relMap P u h (ins (z₁.1, h • z₁.2))).2) := by
    intro z₁
    have hi : ins (z₁.1, h • z₁.2) = (z₁, z₂) := by
      simp only [ins, inv_smul_smul₀ hh.ne']
    rw [hi]
    simp only [G, relMap, inv_smul_smul₀ hh.ne']
    gcongr
    have := henv z₁.1 (z₂.2 + ((P (z₁, z₂) u).1.2 - (P (z₁, z₂) u).2.2)) z₁.2 (by
      have := hdrift (z₁, z₂)
      rw [show z₁.2 - (z₂.2 + ((P (z₁, z₂) u).1.2 - (P (z₁, z₂) u).2.2)) =
        -(((P (z₁, z₂) u).1.2 - (P (z₁, z₂) u).2.2) - (z₁.2 - z₂.2)) by abel, norm_neg]
      exact this)
    simpa using this
  have hm' : Measurable fun v : Pos d => ENNReal.ofReal (m v) := hmeas.ennreal_ofReal
  have hcore := occint_core_enorm (d := d) hd hb0 (m := fun v => ENNReal.ofReal (m (-v)))
    (hmeas.comp measurable_neg).ennreal_ofReal (Minf := ENNReal.ofReal M)
    (M1 := ENNReal.ofReal M1)
    (fun v => ENNReal.ofReal_le_ofReal (hmM _).2)
    (by
      have e := lintegral_sub_left_eq_self' hm' 0
      simp only [zero_sub] at e
      rw [e, ← ofReal_integral_eq_lintegral_ofReal hmint
        (Filter.Eventually.of_forall fun v => (hmM v).1)]
      exact ENNReal.ofReal_le_ofReal hmI) (-z₂.2) (2 * r)
  have hGeq : G = fun y => (closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞) y.1 *
      ‖y.2‖ₑ ^ (-b') * ENNReal.ofReal (m (-(-z₂.2 - y.2))) := by
    funext y; simp only [G, neg_sub, sub_neg_eq_add, add_comm]
  calc _ ≤ ∫⁻ z₁ : Phase d, G ((relMap P u h (ins (z₁.1, h • z₁.2))).1,
          h⁻¹ • (relMap P u h (ins (z₁.1, h • z₁.2))).2) := lintegral_mono hpt
    _ ≤ ((A * 4 : ℝ≥0) : ℝ≥0∞) ^ (d + d) * ∫⁻ z, G z := hA hanti hlip hh hG
    _ ≤ _ := by rw [hGeq]; gcongr

end OccintPair

section Drift

variable {d : ℕ}

/-- `|W(u) - (v₁ - v₂)| ≤ 2B(t-u)` when the pair accelerations are bounded by `B`
("by boundedness of the accelerations", l.1379); supplies the drift premise of eq:occint. -/
theorem pairPath_drift {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ} {N : ℕ}
    {R u₀ t B : ℝ} {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hP : IsPairPath K χ f N R u₀ t P)
    (hB : ∀ s ∈ Icc u₀ t, ∀ X, ‖pairForce K χ f N R s X‖ ≤ B) (zz : Phase d × Phase d)
    {u : ℝ} (hu : u ∈ Icc u₀ t) :
    ‖((P zz u).1.2 - (P zz u).2.2) - (zz.1.2 - zz.2.2)‖ ≤ 2 * B * (t - u) := by
  have hsub : Icc u t ⊆ Icc u₀ t := Icc_subset_Icc hu.1 le_rfl
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => velPair P zz s)
    (f' := fun s => pairForce K χ f N R s (posPair P zz s)) (C := B) (a := u) (b := t)
    (fun s hs => ((pairPath_posvel hP zz s (hsub hs)).2).mono hsub)
    (fun s hs => hB s (hsub (Ico_subset_Icc_self hs)) _) t ⟨hu.2, le_rfl⟩
  have hPt : P zz t = zz := (hP zz).1
  simp only [velPair, hPt] at hmv
  set e : Pos d × Pos d := (zz.1.2, zz.2.2) - ((P zz u).1.2, (P zz u).2.2) with he
  have h1 : ((P zz u).1.2 - (P zz u).2.2) - (zz.1.2 - zz.2.2) = -(e.1 - e.2) := by
    simp only [he, Prod.fst_sub, Prod.snd_sub]; abel
  rw [h1, norm_neg]
  calc ‖e.1 - e.2‖ ≤ ‖e.1‖ + ‖e.2‖ := norm_sub_le _ _
    _ ≤ ‖e‖ + ‖e‖ := add_le_add (norm_fst_le e) (norm_snd_le e)
    _ ≤ B * (t - u) + B * (t - u) := add_le_add hmv hmv
    _ = 2 * B * (t - u) := by ring

end Drift

end KineticRiesz.Impl.LaneC.PairFlow


