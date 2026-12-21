module

public import KineticRiesz.LaneG.GroupOrbit
public import KineticRiesz.LaneG.PerturbBarrier
public import KineticRiesz.Frozen.Shared.SurvivesUniquelyOn
public import KineticRiesz.Frozen.Shared.odeField
public import KineticRiesz.ODE.Continuation
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import KineticRiesz.Frozen.LaneG.DensLaw
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import KineticRiesz.Frozen.Shared.particlePath
public import KineticRiesz.Frozen.LaneG.TimeOne

/-!
# th:failure, node F1: the particle flow survives from every collision-free configuration (`s > 0`)

Consumer: th:failure conjunct `∀ N, ∀ᵐ Z ∂(densLaw (Q N)), SurvivesUniquelyOn (odeField s 1) 1 Z`
(through F3), and F4 (measurability of the time-one map). The interaction is repulsive
(`K_s(x) = x/|x|^{s+2}` with positive coupling), so energy conservation keeps a solution started
off the collision set inside a compact collision-free set (`apriori_group`). Existence is
`exists_groupOrbit`; uniqueness comes from the Lipschitz bound of the `C¹` field on that compact set.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open Set Filter Topology KineticRiesz.LaneG

/-- A `C¹` map on an open set is Lipschitz on each compact subset. -/
theorem exists_lipschitzOnWith_of_open {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U K : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ L, LipschitzOnWith L f K := by
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK ?_
  intro x hx
  obtain ⟨L, t, ht, hL⟩ := ((hf x (hKU hx)).contDiffAt (hU.mem_nhds (hKU hx))).exists_lipschitzOnWith
  exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩

/-- Uniqueness on `[0,T]` for solutions of the pair field that stay in a compact collision-free set. -/
theorem eqOn_of_mem_compact {d N : ℕ} {s c T : ℝ} {K : Set (Config d N)} (hK : IsCompact K)
    (hKU : K ⊆ {Z | NoCollision Z}) {z z' : ℝ → Config d N}
    (hz : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt z (pairField c (rieszForce s) (z t)) (Icc 0 T) t)
    (hz' : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt z' (pairField c (rieszForce s) (z' t)) (Icc 0 T) t)
    (hzK : ∀ t ∈ Icc (0 : ℝ) T, z t ∈ K) (hzK' : ∀ t ∈ Icc (0 : ℝ) T, z' t ∈ K) (h0 : z 0 = z' 0) :
    EqOn z z' (Icc 0 T) := by
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_of_open (isOpen_noCollision d N)
    (contDiffOn_pairField_riesz c s) hK hKU
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => pairField c (rieszForce s))
    (s := fun _ => K) (fun _ _ => hL)
    (fun t ht => (hz t ht).continuousWithinAt)
    (fun t ht => KineticRiesz.Impl.LaneG.Perturb.hasDerivWithinAt_Ici_of_Icc ht (hz t (Ico_subset_Icc_self ht)))
    (fun t ht => hzK t (Ico_subset_Icc_self ht))
    (fun t ht => (hz' t ht).continuousWithinAt)
    (fun t ht => KineticRiesz.Impl.LaneG.Perturb.hasDerivWithinAt_Ici_of_Icc ht (hz' t (Ico_subset_Icc_self ht)))
    (fun t ht => hzK' t (Ico_subset_Icc_self ht)) h0

/-- F1: for `s > 0` the particle flow with coupling `1` survives uniquely on `[0,1]` from every
collision-free configuration. -/
theorem survivesUniquelyOn_of_noCollision_pos {d N : ℕ} {s : ℝ} (hs : 0 < s) {Z₀ : Config d N}
    (hZ : NoCollision Z₀) : SurvivesUniquelyOn (odeField s 1) 1 Z₀ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨fun _ => Z₀, ⟨rfl, fun _ _ => hZ, fun t _ => ?_⟩, fun z' _ t _ => Subsingleton.elim _ _⟩
    rw [Subsingleton.elim (odeField s 1 Z₀) 0]
    exact hasDerivWithinAt_const _ _ _
  have hc : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  obtain ⟨w, hw0, hw⟩ := exists_groupOrbit hs hc Z₀ hZ
  obtain ⟨K, hK, hKU, hKb⟩ := apriori_group hs hc Z₀ 1
  have hsol : ∀ γ : ℝ → Config d N, IsCFSolution (odeField s 1) 1 Z₀ γ →
      ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ K := fun γ hγ =>
    hKb γ 0 1 (by norm_num) le_rfl zero_le_one le_rfl hγ.1 fun t ht => ⟨hγ.2.1 t ht, hγ.2.2 t ht⟩
  have hwsol : IsCFSolution (odeField s 1) 1 Z₀ w :=
    ⟨hw0, fun t _ => hw.1 t, fun t _ => (hw.2 t).hasDerivWithinAt⟩
  refine ⟨w, hwsol, fun z' hz' => ?_⟩
  exact eqOn_of_mem_compact hK hKU hwsol.2.2 hz'.2.2 (hsol w hwsol) (hsol z' hz')
    (hw0.trans hz'.1.symm)

/-- The position part of a configuration. -/
@[expose] def posPart {d m : ℕ} (Z : Config d m) : Fin m → Pos d := fun i => (Z i).1

/-- Energy bounds for the logarithmic interaction (`s = 0`, coupling `c > 0`) in terms of the
largest position `ρ`: velocities grow at most linearly in `ρ`, and `-log` of every pair distance
is at most `2E/c + 2m²ρ`. -/
theorem log_energy_bounds {d m : ℕ} {c E : ℝ} (hc : 0 < c) (Z : Config d m) (hZ : NoCollision Z)
    (hE : groupEnergy 0 c Z ≤ E) :
    (∀ i, ‖(Z i).2‖ ≤ (1 + 2 * E) + (2 * c * (m : ℝ) ^ 2 + 1) * ‖posPart Z‖) ∧
    (∀ i j, i ≠ j → -Real.log ‖(Z i).1 - (Z j).1‖ ≤ 2 * E / c + 2 * (m : ℝ) ^ 2 * ‖posPart Z‖) := by
  set ρ := ‖posPart Z‖ with hρ
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hxi : ∀ i, ‖(Z i).1‖ ≤ ρ := fun i => norm_le_pi_norm (posPart Z) i
  have hr : ∀ k l, k ≠ l → 0 < ‖(Z k).1 - (Z l).1‖ := fun k l hkl =>
    norm_pos_iff.2 (sub_ne_zero.2 (hZ k l hkl))
  have hr2 : ∀ k l, ‖(Z k).1 - (Z l).1‖ ≤ 2 * ρ := fun k l => by
    have := norm_sub_le (Z k).1 (Z l).1; linarith [hxi k, hxi l]
  set f : Fin m → Fin m → ℝ := fun k l => KineticRiesz.rieszPotential 0 ((Z k).1 - (Z l).1)
    with hfdef
  have hf : ∀ k l, f k l = -Real.log ‖(Z k).1 - (Z l).1‖ := fun k l => by
    simp [hfdef, KineticRiesz.rieszPotential]
  have hflow : ∀ k l, k ≠ l → -(2 * ρ) ≤ f k l := fun k l hkl => by
    rw [hf]
    have := Real.log_le_sub_one_of_pos (hr k l hkl)
    linarith [hr2 k l]
  set P := ∑ k, ∑ l ∈ Finset.univ.filter (· ≠ k), f k l with hPdef
  have hcount : ∑ k : Fin m, ∑ _l ∈ Finset.univ.filter (· ≠ k), (2 * ρ) ≤ (m : ℝ) ^ 2 * (2 * ρ) := by
    have h1 : ∀ k : Fin m, ∑ _l ∈ Finset.univ.filter (· ≠ k), (2 * ρ) ≤ (m : ℝ) * (2 * ρ) :=
      fun k => by
        rw [Finset.sum_const, nsmul_eq_mul]
        have : ((Finset.univ.filter (· ≠ k)).card : ℝ) ≤ m := by
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
        exact mul_le_mul_of_nonneg_right this (by positivity)
    calc _ ≤ ∑ _k : Fin m, (m : ℝ) * (2 * ρ) := Finset.sum_le_sum fun k _ => h1 k
      _ = _ := by simp [Finset.sum_const]; ring
  have hPlow : -((m : ℝ) ^ 2 * (2 * ρ)) ≤ P := by
    have : ∑ k : Fin m, ∑ l ∈ Finset.univ.filter (· ≠ k), (-(2 * ρ)) ≤ P :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l hl =>
        hflow k l (Finset.mem_filter.1 hl).2.symm
    have e : ∑ k : Fin m, ∑ _l ∈ Finset.univ.filter (· ≠ k), (-(2 * ρ)) =
        -∑ k : Fin m, ∑ _l ∈ Finset.univ.filter (· ≠ k), (2 * ρ) := by
      simp [Finset.sum_neg_distrib]
    linarith
  have hkin : (∑ i, ‖(Z i).2‖ ^ 2 / 2) = groupEnergy 0 c Z - c / 2 * P := by
    unfold groupEnergy; ring
  have hkin0 : 0 ≤ ∑ i, ‖(Z i).2‖ ^ 2 / 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hPup : P ≤ 2 * E / c := by
    rw [le_div_iff₀ hc]; nlinarith
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have hi : ‖(Z i).2‖ ^ 2 / 2 ≤ ∑ i, ‖(Z i).2‖ ^ 2 / 2 :=
      Finset.single_le_sum (f := fun i => ‖(Z i).2‖ ^ 2 / 2) (fun _ _ => by positivity)
        (Finset.mem_univ i)
    have h2 : ‖(Z i).2‖ ^ 2 ≤ 2 * E + 2 * c * (m : ℝ) ^ 2 * ρ := by nlinarith
    nlinarith [sq_nonneg (‖(Z i).2‖ - 1), norm_nonneg (Z i).2]
  · have hg : ∀ k l, l ∈ Finset.univ.filter (· ≠ k) → 0 ≤ f k l + 2 * ρ := fun k l hl => by
      linarith [hflow k l (Finset.mem_filter.1 hl).2.symm]
    have hin : f i j + 2 * ρ ≤ ∑ l ∈ Finset.univ.filter (· ≠ i), (f i l + 2 * ρ) :=
      Finset.single_le_sum (f := fun l => f i l + 2 * ρ) (hg i)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, Ne.symm hij⟩)
    have hout : ∑ l ∈ Finset.univ.filter (· ≠ i), (f i l + 2 * ρ) ≤
        ∑ k, ∑ l ∈ Finset.univ.filter (· ≠ k), (f k l + 2 * ρ) :=
      Finset.single_le_sum (f := fun k => ∑ l ∈ Finset.univ.filter (· ≠ k), (f k l + 2 * ρ))
        (fun k _ => Finset.sum_nonneg (hg k)) (Finset.mem_univ i)
    have hsplit : ∑ k, ∑ l ∈ Finset.univ.filter (· ≠ k), (f k l + 2 * ρ) =
        P + ∑ k : Fin m, ∑ _l ∈ Finset.univ.filter (· ≠ k), (2 * ρ) := by
      rw [hPdef, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_add_distrib
    rw [← hf]
    nlinarith

/-- A priori compact bound for the logarithmic group motion (`s = 0`, coupling `c > 0`, any `m`),
uniform over initial data with energy `≤ E` and positions `≤ P`. -/
theorem apriori_log_unif {d m : ℕ} {c : ℝ} (hc : 0 < c) (E P T : ℝ) :
    ∃ K : Set (Config d m), IsCompact K ∧ K ⊆ {Z | NoCollision Z} ∧
      ∀ (γ : ℝ → Config d m) (a b : ℝ), -T ≤ a → a ≤ 0 → 0 ≤ b → b ≤ T →
        groupEnergy 0 c (γ 0) ≤ E → ‖posPart (γ 0)‖ ≤ P →
        (∀ t ∈ Icc a b, NoCollision (γ t) ∧
          HasDerivWithinAt γ (pairField c (rieszForce 0) (γ t)) (Icc a b) t) →
        ∀ t ∈ Icc a b, γ t ∈ K := by
  set E₀ := max E 0
  have hE0 : 0 ≤ E₀ := le_max_right _ _
  set α := 1 + 2 * E₀
  set β := 2 * c * (m : ℝ) ^ 2 + 1
  have hα : 0 ≤ α := by positivity
  have hβ : 0 < β := by positivity
  set R := (max P 0 + α / β) * Real.exp (β * T)
  have hR : 0 ≤ R := by positivity
  set V := α + β * R
  set δ := Real.exp (-(2 * E₀ / c + 2 * (m : ℝ) ^ 2 * R))
  have hδ : 0 < δ := Real.exp_pos _
  set K : Set (Config d m) :=
    Metric.closedBall 0 (max R V) ∩ {Z | ∀ i j, i ≠ j → δ ≤ ‖(Z i).1 - (Z j).1‖}
  refine ⟨K, (isCompact_closedBall 0 _).inter_right (isClosed_noCollision_ge δ), ?_, ?_⟩
  · intro Z hZ i j hij heq
    have := hZ.2 i j hij
    rw [heq, sub_self, norm_zero] at this
    linarith
  intro γ a b hTa ha0 h0b hbT hγE hγP hsol
  have hE : ∀ τ ∈ Icc a b, groupEnergy 0 c (γ τ) ≤ E₀ := fun τ hτ => by
    rw [groupEnergy_eq 0 c hsol τ hτ, ← groupEnergy_eq 0 c hsol 0 ⟨ha0, h0b⟩]
    exact hγE.trans (le_max_left _ _)
  have hB := fun τ hτ => log_energy_bounds hc (γ τ) (hsol τ hτ).1 (hE τ hτ)
  have hu : ∀ τ ∈ Icc a b, HasDerivWithinAt (fun σ => posPart (γ σ)) (fun i => (γ τ i).2)
      (Icc a b) τ := fun τ hτ => by
    refine hasDerivWithinAt_pi.2 fun i => ?_
    exact (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivWithinAt τ
      (hasDerivWithinAt_pi.1 (hsol τ hτ).2 i)
  have hbd : ∀ τ ∈ Icc a b, ‖(fun i => (γ τ i).2 : Fin m → Pos d)‖ ≤ α + β * ‖posPart (γ τ)‖ :=
    fun τ hτ => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (hB τ hτ).1 i
  have hG := norm_le_of_linear_growth ha0 h0b hTa hbT hα hβ hu hbd
  intro t ht
  have hpos : ‖posPart (γ t)‖ ≤ R := by
    refine (hG t ht).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    linarith [le_max_left P 0]
  have hvel : ∀ i, ‖(γ t i).2‖ ≤ V := fun i =>
    ((hB t ht).1 i).trans (by simp only [V]; gcongr)
  refine ⟨mem_closedBall_zero_iff.2 ?_, fun i j hij => ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (le_trans hR (le_max_left _ _))).2 fun i => ?_
    rw [Prod.norm_def]
    exact max_le_max ((norm_le_pi_norm (posPart (γ t)) i).trans hpos) (hvel i)
  · have hr : 0 < ‖(γ t i).1 - (γ t j).1‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 ((hsol t ht).1 i j hij))
    have hl := (hB t ht).2 i j hij
    have hl' : -(2 * E₀ / c + 2 * (m : ℝ) ^ 2 * R) ≤ Real.log ‖(γ t i).1 - (γ t j).1‖ := by
      have : 2 * (m : ℝ) ^ 2 * ‖posPart (γ t)‖ ≤ 2 * (m : ℝ) ^ 2 * R := by gcongr
      linarith
    exact (Real.le_log_iff_exp_le hr).1 hl'

/-- The same uniform a priori bound for `s > 0` (repulsive Riesz, coupling `c > 0`). -/
theorem apriori_pos_unif {d m : ℕ} {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (E P T : ℝ) :
    ∃ K : Set (Config d m), IsCompact K ∧ K ⊆ {Z | NoCollision Z} ∧
      ∀ (γ : ℝ → Config d m) (a b : ℝ), -T ≤ a → a ≤ 0 → 0 ≤ b → b ≤ T →
        groupEnergy s c (γ 0) ≤ E → ‖posPart (γ 0)‖ ≤ P →
        (∀ t ∈ Icc a b, NoCollision (γ t) ∧
          HasDerivWithinAt γ (pairField c (rieszForce s) (γ t)) (Icc a b) t) →
        ∀ t ∈ Icc a b, γ t ∈ K := by
  set E₀ := max E 0
  set V := Real.sqrt (2 * E₀)
  have hVn : 0 ≤ V := Real.sqrt_nonneg _
  set R := max P 0 + 2 * V * |T|
  set M := 2 * (E₀ + 1) / c
  have hM : 0 < M := by positivity
  set δ := (s * M) ^ (-1 / s)
  set K : Set (Config d m) :=
    Metric.closedBall 0 (max R V) ∩ {Z | ∀ i j, i ≠ j → δ ≤ ‖(Z i).1 - (Z j).1‖}
  have hδ : 0 < δ := by positivity
  refine ⟨K, (isCompact_closedBall 0 _).inter_right (isClosed_noCollision_ge δ), ?_, ?_⟩
  · intro Z hZ i j hij heq
    have := hZ.2 i j hij
    rw [heq, sub_self, norm_zero] at this
    linarith
  intro γ a b hTa ha0 h0b hbT hγE hγP hsol t ht
  have hEle : ∀ τ ∈ Icc a b, groupEnergy s c (γ τ) ≤ E₀ := fun τ hτ => by
    rw [groupEnergy_eq s c hsol τ hτ, ← groupEnergy_eq s c hsol 0 ⟨ha0, h0b⟩]
    exact hγE.trans (le_max_left _ _)
  have hV : ∀ τ ∈ Icc a b, ∀ i, ‖(γ τ i).2‖ ≤ V := fun τ hτ i => by
    have h := (energy_bounds hs hc (γ τ)).1 i
    have h2 : ‖(γ τ i).2‖ ^ 2 ≤ 2 * E₀ := by linarith [hEle τ hτ]
    exact Real.le_sqrt_of_sq_le h2
  have hx : ∀ i, ∀ τ ∈ Icc a b,
      HasDerivWithinAt (fun σ => (γ σ i).1) (γ τ i).2 (Icc a b) τ := fun i τ hτ =>
    (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivWithinAt τ
      (hasDerivWithinAt_pi.1 (hsol τ hτ).2 i)
  have hpos : ∀ i, ‖(γ t i).1‖ ≤ R := fun i => by
    have h0 : (0 : ℝ) ∈ Icc a b := ⟨ha0, h0b⟩
    have hseg := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun σ => (γ σ i).1) (f' := fun σ => (γ σ i).2) (C := V) (hx i) (fun τ hτ => hV τ hτ i)
      h0 ht
    have hP0 : ‖(γ 0 i).1‖ ≤ max P 0 :=
      ((norm_le_pi_norm (posPart (γ 0)) i).trans hγP).trans (le_max_left _ _)
    have htT : ‖t - 0‖ ≤ 2 * |T| := by
      rw [sub_zero, Real.norm_eq_abs]
      have : |t| ≤ |T| := abs_le.2 ⟨by linarith [ht.1, hTa, le_abs_self T], by linarith [ht.2, hbT, le_abs_self T]⟩
      linarith [abs_nonneg T]
    have h1 : ‖(γ t i).1‖ ≤ ‖(γ 0 i).1‖ + ‖(γ t i).1 - (γ 0 i).1‖ := by
      have := norm_add_le (γ 0 i).1 ((γ t i).1 - (γ 0 i).1)
      rwa [add_sub_cancel] at this
    have : V * ‖t - 0‖ ≤ V * (2 * |T|) := mul_le_mul_of_nonneg_left htT hVn
    simp only [R]; nlinarith
  refine ⟨mem_closedBall_zero_iff.2 ?_, fun i j hij => ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (le_trans (le_trans hVn (le_max_right R V)) le_rfl)).2
      fun i => ?_
    rw [Prod.norm_def]
    exact max_le_max (hpos i) (hV t ht i)
  · have hne : (γ t i).1 - (γ t j).1 ≠ 0 := sub_ne_zero.mpr ((hsol t ht).1 i j hij)
    apply dist_lower_of_potential hs hM hne
    have h := (energy_bounds hs hc (γ t)).2 i j hij
    have h3 : KineticRiesz.rieszPotential s ((γ t i).1 - (γ t j).1) ≤ 2 * E₀ / c := by
      rw [le_div_iff₀ hc]; nlinarith [hEle t ht]
    calc _ ≤ 2 * E₀ / c := h3
      _ ≤ M := by simp only [M]; gcongr; linarith

/-- Uniform a priori bound for `s ≥ 0`. -/
theorem apriori_unif {d m : ℕ} {s c : ℝ} (hs : 0 ≤ s) (hc : 0 < c) (E P T : ℝ) :
    ∃ K : Set (Config d m), IsCompact K ∧ K ⊆ {Z | NoCollision Z} ∧
      ∀ (γ : ℝ → Config d m) (a b : ℝ), -T ≤ a → a ≤ 0 → 0 ≤ b → b ≤ T →
        groupEnergy s c (γ 0) ≤ E → ‖posPart (γ 0)‖ ≤ P →
        (∀ t ∈ Icc a b, NoCollision (γ t) ∧
          HasDerivWithinAt γ (pairField c (rieszForce s) (γ t)) (Icc a b) t) →
        ∀ t ∈ Icc a b, γ t ∈ K := by
  rcases hs.lt_or_eq with hs | rfl
  · exact apriori_pos_unif hs hc E P T
  · exact apriori_log_unif hc E P T

/-- Survival from collision-free data, `s ≥ 0` (F1 ∪ F2). -/
theorem survivesUniquelyOn_of_noCollision {d N : ℕ} {s : ℝ} (hs : 0 ≤ s) {Z₀ : Config d N}
    (hZ : NoCollision Z₀) : SurvivesUniquelyOn (odeField s 1) 1 Z₀ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨fun _ => Z₀, ⟨rfl, fun _ _ => hZ, fun t _ => ?_⟩, fun z' _ t _ => Subsingleton.elim _ _⟩
    rw [Subsingleton.elim (odeField s 1 Z₀) 0]
    exact hasDerivWithinAt_const _ _ _
  have hc : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  obtain ⟨w, hw0, hw⟩ := KineticRiesz.ODECont.exists_global_of_apriori (isOpen_noCollision d N)
    (contDiffOn_pairField_riesz (1 / (N : ℝ)) s) (x₀ := Z₀) hZ (fun T _ => by
      obtain ⟨K, hK, hKU, hb⟩ := apriori_unif hs hc (groupEnergy s (1 / (N : ℝ)) Z₀)
        ‖posPart Z₀‖ T
      exact ⟨K, hK, hKU, fun γ a b h1 h2 h3 h4 h5 hsol =>
        hb γ a b h1 h2 h3 h4 (by rw [h5]) (by rw [h5]) hsol⟩)
  obtain ⟨K, hK, hKU, hKb⟩ := apriori_unif hs hc (groupEnergy s (1 / (N : ℝ)) Z₀) ‖posPart Z₀‖ 1
  have hsol : ∀ γ : ℝ → Config d N, IsCFSolution (odeField s 1) 1 Z₀ γ →
      ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ K := fun γ hγ =>
    hKb γ 0 1 (by norm_num) le_rfl zero_le_one le_rfl (by rw [hγ.1]) (by rw [hγ.1])
      fun t ht => ⟨hγ.2.1 t ht, hγ.2.2 t ht⟩
  have hwsol : IsCFSolution (odeField s 1) 1 Z₀ w :=
    ⟨hw0, fun t _ => (hw t).1, fun t _ => (hw t).2.hasDerivWithinAt⟩
  refine ⟨w, hwsol, fun z' hz' => ?_⟩
  exact eqOn_of_mem_compact hK hKU hwsol.2.2 hz'.2.2 (hsol w hwsol) (hsol z' hz')
    (hw0.trans hz'.1.symm)

/-- The linear map `Z ↦ x_i - x_j`. -/
def relPosL {d N : ℕ} (i j : Fin N) : Config d N →ₗ[ℝ] Pos d :=
  (LinearMap.fst ℝ (Pos d) (Pos d) ∘ₗ LinearMap.proj i) -
    (LinearMap.fst ℝ (Pos d) (Pos d) ∘ₗ LinearMap.proj j)

/-- F3a: for `d ≥ 1` the collision set is Lebesgue-null. -/
theorem volume_collision {d N : ℕ} (hd : 1 ≤ d) :
    MeasureTheory.volume {Z : Config d N | ¬ NoCollision Z} = 0 := by
  have hsub : {Z : Config d N | ¬ NoCollision Z} ⊆
      ⋃ i : Fin N, ⋃ j : Fin N, ⋃ (_ : i ≠ j), (LinearMap.ker (relPosL (d := d) i j) : Set _) := by
    intro Z hZ
    simp only [mem_ofPred_eq, NoCollision, not_forall, exists_prop] at hZ
    obtain ⟨i, j, hij, h⟩ := hZ
    simp only [mem_iUnion, SetLike.mem_coe, LinearMap.mem_ker]
    refine ⟨i, j, hij, ?_⟩
    simp [relPosL, not_not.1 h]
  have h1 : (MeasureTheory.volume : MeasureTheory.Measure (Pos d × Pos d)).IsAddHaarMeasure :=
    MeasureTheory.Measure.prod.instIsAddHaarMeasure MeasureTheory.volume MeasureTheory.volume
  have h2 : (MeasureTheory.volume : MeasureTheory.Measure (Config d N)).IsAddHaarMeasure :=
    MeasureTheory.Measure.pi.isAddHaarMeasure (fun _ => MeasureTheory.volume)
  refine MeasureTheory.measure_mono_null hsub ?_
  refine (MeasureTheory.measure_iUnion_null fun i => MeasureTheory.measure_iUnion_null fun j =>
    MeasureTheory.measure_iUnion_null fun hij => ?_)
  refine MeasureTheory.Measure.addHaar_submodule _ _ ?_
  intro htop
  let e : Pos d := EuclideanSpace.single ⟨0, hd⟩ 1
  have hmem : (fun k => if k = i then (e, (0 : Pos d)) else 0 : Config d N) ∈
      LinearMap.ker (relPosL (d := d) i j) := by rw [htop]; trivial
  rw [LinearMap.mem_ker] at hmem
  simp [relPosL, hij.symm, e] at hmem

/-- F3b: a law with a density (w.r.t. Lebesgue) does not charge the collision set. -/
theorem densLaw_collision {d N : ℕ} (hd : 1 ≤ d) (q : Config d N → ℝ) :
    densLaw q {Z | ¬ NoCollision Z} = 0 :=
  MeasureTheory.withDensity_absolutelyContinuous _ _ (volume_collision hd)

theorem ae_noCollision_densLaw {d N : ℕ} (hd : 1 ≤ d) (q : Config d N → ℝ) :
    ∀ᵐ Z ∂(densLaw q), NoCollision Z := by
  rw [MeasureTheory.ae_iff]
  simpa using densLaw_collision hd q

/-- th:failure conjunct 6 (`s ≥ 0`, `d ≥ 1`), for any density. -/
theorem ae_survives {d N : ℕ} {s : ℝ} (hs : 0 ≤ s) (hd : 1 ≤ d) (q : Config d N → ℝ) :
    ∀ᵐ Z ∂(densLaw q), SurvivesUniquelyOn (odeField s 1) 1 Z :=
  (ae_noCollision_densLaw hd q).mono fun _ hZ => survivesUniquelyOn_of_noCollision hs hZ

/-! ### F4: the time-one map is continuous on the collision-free set, hence a.e.-measurable -/

theorem continuousAt_rieszPotential {d : ℕ} (s : ℝ) {x : Pos d} (hx : x ≠ 0) :
    ContinuousAt (KineticRiesz.rieszPotential s) x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  by_cases h : s = 0
  · show ContinuousAt (fun y : Pos d => KineticRiesz.rieszPotential s y) x
    simp only [KineticRiesz.rieszPotential, h, ite_true]
    have hl : ContinuousAt (fun y : Pos d => Real.log ‖y‖) x := continuous_norm.continuousAt.log hn
    exact continuous_neg.continuousAt.comp hl
  · show ContinuousAt (fun y : Pos d => KineticRiesz.rieszPotential s y) x
    simp only [KineticRiesz.rieszPotential, h, ite_false]
    exact (continuous_norm.continuousAt.rpow_const (Or.inl hn)).div_const s

theorem continuousAt_groupEnergy {d m : ℕ} (s c : ℝ) {Z : Config d m} (hZ : NoCollision Z) :
    ContinuousAt (groupEnergy s c) Z := by
  show ContinuousAt (fun Y => groupEnergy s c Y) Z
  simp only [groupEnergy]
  refine ContinuousAt.add ?_ (continuousAt_const.mul ?_)
  · exact (continuous_finset_sum _ fun i _ => by fun_prop).continuousAt
  · refine tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j hj => ?_
    have hne : (Z i).1 - (Z j).1 ≠ 0 :=
      sub_ne_zero.2 (hZ i j (Finset.mem_filter.1 hj).2.symm)
    exact (continuousAt_rieszPotential s hne).comp
      (f := fun Y : Config d m => (Y i).1 - (Y j).1) (by fun_prop)

theorem continuous_norm_posPart {d m : ℕ} : Continuous (fun Z : Config d m => ‖posPart Z‖) := by
  unfold posPart; fun_prop

/-- The time-one particle map is continuous on the collision-free set (`s ≥ 0`). -/
theorem continuousOn_particlePath {d N : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    ContinuousOn (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne)
      {Z | NoCollision Z} := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact (continuous_of_const fun _ _ => Subsingleton.elim _ _).continuousOn
  have hc : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have hU : IsOpen {Z : Config d N | NoCollision Z} := isOpen_noCollision d N
  intro Z₀ hZ₀
  refine ContinuousAt.continuousWithinAt ?_
  set E := groupEnergy s (1 / (N : ℝ)) Z₀ + 1
  set P := ‖posPart Z₀‖ + 1
  obtain ⟨K, hK, hKU, hKb⟩ := apriori_unif (m := N) hs hc E P 1
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_of_open hU
    (contDiffOn_pairField_riesz (1 / (N : ℝ)) s) hK hKU
  have hev : ∀ᶠ Z in 𝓝 Z₀, NoCollision Z ∧ groupEnergy s (1 / (N : ℝ)) Z ≤ E ∧
      ‖posPart Z‖ ≤ P :=
    (show ∀ᶠ Z in 𝓝 Z₀, NoCollision Z from hU.mem_nhds hZ₀).and (((continuousAt_groupEnergy s _ hZ₀).eventually
      (Iic_mem_nhds (lt_add_one _))).and
      (continuous_norm_posPart.continuousAt.eventually (Iic_mem_nhds (lt_add_one _))))
  have key : ∀ Z : Config d N, NoCollision Z → groupEnergy s (1 / (N : ℝ)) Z ≤ E →
      ‖posPart Z‖ ≤ P → ∃ z : ℝ → Config d N, IsCFSolution (odeField s 1) 1 Z z ∧
        (∀ t ∈ Icc (0 : ℝ) 1, z t ∈ K) ∧ particlePath (odeField s 1) 1 Z timeOne = z 1 := by
    intro Z hZ hE hP
    have h := survivesUniquelyOn_of_noCollision hs hZ
    have hspec := (Classical.choose_spec h).1
    refine ⟨Classical.choose h, hspec, fun t ht => hKb _ 0 1 (by norm_num) le_rfl zero_le_one le_rfl
      (by rw [hspec.1]; exact hE) (by rw [hspec.1]; exact hP)
      (fun t ht => ⟨hspec.2.1 t ht, hspec.2.2 t ht⟩) t ht, ?_⟩
    simp only [particlePath, h, ↓reduceDIte]
    rfl
  obtain ⟨z₀, hz₀, hz₀K, hz₀f⟩ := key Z₀ hZ₀ (by simp only [E]; linarith) (by simp only [P]; linarith)
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun Z => Real.exp L * dist Z Z₀) (𝓝 Z₀) (𝓝 0) := by
    have := ((tendsto_id (x := 𝓝 Z₀)).dist (tendsto_const_nhds (x := Z₀))).const_mul (Real.exp L)
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [hev] with Z hZ
  obtain ⟨z, hz, hzK, hzf⟩ := key Z hZ.1 hZ.2.1 hZ.2.2
  rw [hzf, hz₀f]
  have := dist_le_of_trajectories_ODE_of_mem (v := fun _ => pairField (1 / (N : ℝ)) (rieszForce s))
    (s := fun _ => K) (K := L) (a := 0) (b := 1) (δ := dist Z Z₀)
    (fun _ _ => hL) (fun t ht => (hz.2.2 t ht).continuousWithinAt)
    (fun t ht => KineticRiesz.Impl.LaneG.Perturb.hasDerivWithinAt_Ici_of_Icc ht
      (hz.2.2 t (Ico_subset_Icc_self ht)))
    (fun t ht => hzK t (Ico_subset_Icc_self ht))
    (fun t ht => (hz₀.2.2 t ht).continuousWithinAt)
    (fun t ht => KineticRiesz.Impl.LaneG.Perturb.hasDerivWithinAt_Ici_of_Icc ht
      (hz₀.2.2 t (Ico_subset_Icc_self ht)))
    (fun t ht => hz₀K t (Ico_subset_Icc_self ht)) (le_of_eq (by rw [hz.1, hz₀.1])) 1
    ⟨zero_le_one, le_rfl⟩
  calc dist (z 1) (z₀ 1) ≤ dist Z Z₀ * Real.exp (L * (1 - 0)) := this
    _ = Real.exp L * dist Z Z₀ := by rw [sub_zero, mul_one, mul_comm]

/-- th:failure conjunct 7 (`s ≥ 0`, `d ≥ 1`), for any density: the time-one map is a.e.-measurable. -/
theorem aemeasurable_particlePath {d N : ℕ} {s : ℝ} (hs : 0 ≤ s) (hd : 1 ≤ d)
    (q : Config d N → ℝ) :
    AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw q) := by
  have h := (continuousOn_particlePath (d := d) (N := N) hs).aemeasurable (μ := densLaw q)
    (isOpen_noCollision d N).measurableSet
  rwa [MeasureTheory.Measure.restrict_eq_self_of_ae_mem (s := {Z : Config d N | NoCollision Z})
    (ae_noCollision_densLaw hd q)] at h

end KineticRiesz.Impl.LaneG.Failure
