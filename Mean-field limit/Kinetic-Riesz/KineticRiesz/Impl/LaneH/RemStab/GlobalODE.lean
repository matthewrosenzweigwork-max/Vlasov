module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Topology.Order.Compact

/-! # Lane H checked helper: rem:stability nodes RS3b-ii and RS3b-iii (global characteristics on `[a,b]`)
Author: worker-H (Claude Opus 5.5), 2026-12-14. Consumer: RS9 (`rem_stability_cutoff_support`). It needs the
characteristic of the perturbed field through an arbitrary `(t, z)` and its identification with the flow from time `0`.
Setting: a field `f t x` that is continuous in `t ∈ [a,b]` for each `x` and globally `K`-Lipschitz in `x`, uniformly in `t`.
Joint continuity is not assumed, as for perturbed solutions (G's literal reading of rem:stability).
* `exists_local`: Picard-Lindelöf (Mathlib) on every window `[p,q] ⊆ [a,b]` of length `≤ h`, from every initial point.
  `h = 1/(2(K+1))` is uniform because the growth is linear.
* `hasDerivWithinAt_glue`: concatenation of solutions on adjacent intervals.
* `exists_fwd`, `exists_bwd` (time reversal), `exists_sol` (RS3b-ii): a solution on all of `[a,b]` through any `(t₁, x)`.
* `sol_unique` (RS3b-iii): two such solutions that agree at one time agree on `[a,b]`
  (Mathlib `ODE_solution_unique_of_mem_Icc_left/right`). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.RemStab

open Set Filter Topology Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Concatenation of solutions on `[p,q]` and `[q,r]`. -/
theorem hasDerivWithinAt_glue {f : ℝ → E → E} {α β γ : ℝ → E} {p q r : ℝ} (hpq : p ≤ q) (hqr : q ≤ r)
    (hα : ∀ t ∈ Icc p q, HasDerivWithinAt α (f t (α t)) (Icc p q) t)
    (hβ : ∀ t ∈ Icc q r, HasDerivWithinAt β (f t (β t)) (Icc q r) t)
    (hγα : EqOn γ α (Icc p q)) (hγβ : EqOn γ β (Icc q r)) :
    ∀ t ∈ Icc p r, HasDerivWithinAt γ (f t (γ t)) (Icc p r) t := by
  intro t ht
  have h1 : ∀ t ∈ Icc p q, HasDerivWithinAt γ (f t (γ t)) (Icc p q) t := fun t ht => by
    rw [hγα ht]; exact (hα t ht).congr_of_mem hγα ht
  have h2 : ∀ t ∈ Icc q r, HasDerivWithinAt γ (f t (γ t)) (Icc q r) t := fun t ht => by
    rw [hγβ ht]; exact (hβ t ht).congr_of_mem hγβ ht
  rcases lt_trichotomy t q with htq | rfl | htq
  · refine (h1 t ⟨ht.1, htq.le⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨Iio q, isOpen_Iio, htq, fun u hu => ⟨hu.2.1, le_of_lt hu.1⟩⟩)
  · rw [← Icc_union_Icc_eq_Icc hpq hqr]
    exact (h1 t ⟨hpq, le_rfl⟩).union (h2 t ⟨le_rfl, hqr⟩)
  · refine (h2 t ⟨htq.le, ht.2⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨Ioi q, isOpen_Ioi, htq, fun u hu => ⟨le_of_lt hu.1, hu.2.2⟩⟩)

variable [CompleteSpace E]

/-- Local existence with a uniform window length. -/
theorem exists_local {f : ℝ → E → E} {a b : ℝ} {K : ℝ≥0}
    (hL : ∀ t ∈ Icc a b, LipschitzWith K (f t)) (hc : ∀ x, ContinuousOn (f · x) (Icc a b)) :
    ∃ h : ℝ, 0 < h ∧ ∀ p q : ℝ, a ≤ p → p ≤ q → q ≤ p + h → q ≤ b → ∀ x : E,
      ∃ α : ℝ → E, α p = x ∧ ∀ t ∈ Icc p q, HasDerivWithinAt α (f t (α t)) (Icc p q) t := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ t ∈ Icc a b, ‖f t 0‖ ≤ M :=
    isCompact_Icc.exists_bound_of_continuousOn (hc 0)
  set M0 : ℝ := max M 0 with hM0def
  have hM0 : 0 ≤ M0 := le_max_right _ _
  set h : ℝ := 1 / (2 * ((K : ℝ) + 1)) with hhdef
  have hh : 0 < h := by positivity
  have hKh : (K : ℝ) * h ≤ 1 / 2 := by
    rw [hhdef, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨h, hh, fun p q hap hpq hqh hqb x => ?_⟩
  have hsub : Icc p q ⊆ Icc a b := Icc_subset_Icc hap hqb
  set A : ℝ := 2 * h * (M0 + K * ‖x‖) with hAdef
  have hA : 0 ≤ A := by positivity
  set L : ℝ := M0 + K * (‖x‖ + A) with hLdef
  have hL0 : 0 ≤ L := by positivity
  have hpf : IsPicardLindelof f (tmin := p) (tmax := q) ⟨p, le_rfl, hpq⟩ x ⟨A, hA⟩ 0 ⟨L, hL0⟩ K := by
    refine ⟨fun t ht => (hL t (hsub ht)).lipschitzOnWith, fun y _ => (hc y).mono hsub,
      fun t ht y hy => ?_, ?_⟩
    · have h1 := (hL t (hsub ht)).dist_le_mul y 0
      rw [dist_eq_norm, dist_zero_right] at h1
      have h2 : ‖y‖ ≤ ‖x‖ + A := by
        have h' : ‖y - x‖ ≤ A := by
          have := mem_closedBall.1 hy
          rwa [dist_eq_norm] at this
        have := norm_le_insert' y x
        linarith
      have h3 : ‖f t y‖ ≤ ‖f t 0‖ + ‖f t y - f t 0‖ := by
        have := norm_add_le (f t 0) (f t y - f t 0)
        rwa [add_sub_cancel] at this
      have h4 := hM t (hsub ht)
      show ‖f t y‖ ≤ L
      have : (K : ℝ) * ‖y‖ ≤ K * (‖x‖ + A) := mul_le_mul_of_nonneg_left h2 K.2
      have : M ≤ M0 := le_max_left _ _
      linarith
    · show L * max (q - p) (p - p) ≤ A - 0
      rw [sub_self, max_eq_left (by linarith), sub_zero]
      have h5 : L * (q - p) ≤ L * h := mul_le_mul_of_nonneg_left (by linarith) hL0
      have h6 : L * h = (M0 + K * ‖x‖) * h + A * (K * h) := by rw [hLdef]; ring
      have h7 : (M0 + K * ‖x‖) * h = A / 2 := by rw [hAdef]; ring
      have h8 : A * (K * h) ≤ A * (1 / 2) := mul_le_mul_of_nonneg_left hKh hA
      linarith
  obtain ⟨α, hα0, hα⟩ := IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀ hpf
  exact ⟨α, hα0, hα⟩

/-- Forward existence on `[p,b]`. -/
theorem exists_fwd {f : ℝ → E → E} {a b : ℝ} {K : ℝ≥0}
    (hL : ∀ t ∈ Icc a b, LipschitzWith K (f t)) (hc : ∀ x, ContinuousOn (f · x) (Icc a b)) :
    ∀ p ∈ Icc a b, ∀ x : E, ∃ α : ℝ → E, α p = x ∧
      ∀ t ∈ Icc p b, HasDerivWithinAt α (f t (α t)) (Icc p b) t := by
  obtain ⟨h, hh, hloc⟩ := exists_local hL hc
  intro p hp x
  have key : ∀ n : ℕ, ∃ α : ℝ → E, α p = x ∧ ∀ t ∈ Icc p (min b (p + n * h)),
      HasDerivWithinAt α (f t (α t)) (Icc p (min b (p + n * h))) t := by
    intro n
    induction n with
    | zero =>
      have e : min b (p + ((0 : ℕ) : ℝ) * h) = p := by simp [hp.2]
      rw [e]
      exact hloc p p hp.1 le_rfl (by linarith) hp.2 x
    | succ n ih =>
      obtain ⟨α, hα0, hα⟩ := ih
      set m := min b (p + n * h) with hm
      set m' := min b (p + ((n + 1 : ℕ) : ℝ) * h) with hm'
      have hpm : p ≤ m := le_min hp.2 (le_add_of_nonneg_right (by positivity))
      have hmm' : m ≤ m' := min_le_min le_rfl (by push_cast; nlinarith)
      have hm'h : m' ≤ m + h := by
        have e : min (b + h) (p + n * h + h) = m + h := min_add_add_right _ _ _
        rw [← e]
        exact min_le_min (by linarith) (le_of_eq (by push_cast; ring))
      obtain ⟨β, hβ0, hβ⟩ := hloc m m' (hp.1.trans hpm) hmm' hm'h (min_le_left _ _) (α m)
      refine ⟨fun u => if u ≤ m then α u else β u, by simp [hα0, hpm], ?_⟩
      refine hasDerivWithinAt_glue hpm hmm' hα hβ (fun u hu => by simp [hu.2]) (fun u hu => ?_)
      rcases hu.1.lt_or_eq with h' | h'
      · simp [not_le.2 h']
      · show (if u ≤ m then α u else β u) = β u
        rw [← h']; simp [hβ0]
  obtain ⟨n, hn⟩ := exists_nat_ge ((b - p) / h)
  obtain ⟨α, hα0, hα⟩ := key n
  have e : min b (p + n * h) = b := by
    refine min_eq_left ?_
    have := (div_le_iff₀ hh).1 hn
    linarith
  rw [e] at hα
  exact ⟨α, hα0, hα⟩

/-- Backward existence on `[a,p]`, by time reversal. -/
theorem exists_bwd {f : ℝ → E → E} {a b : ℝ} {K : ℝ≥0}
    (hL : ∀ t ∈ Icc a b, LipschitzWith K (f t)) (hc : ∀ x, ContinuousOn (f · x) (Icc a b)) :
    ∀ p ∈ Icc a b, ∀ x : E, ∃ α : ℝ → E, α p = x ∧
      ∀ t ∈ Icc a p, HasDerivWithinAt α (f t (α t)) (Icc a p) t := by
  intro p hp x
  have hmap : ∀ t ∈ Icc (-b) (-a), -t ∈ Icc a b := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨β, hβ0, hβ⟩ := exists_fwd (f := fun t y => -f (-t) y) (a := -b) (b := -a) (K := K)
    (fun t ht => (hL (-t) (hmap t ht)).neg)
    (fun y => ((hc y).comp continuousOn_neg (fun t ht => hmap t ht)).neg)
    (-p) ⟨by linarith [hp.2], by linarith [hp.1]⟩ x
  refine ⟨fun t => β (-t), by simpa using hβ0, fun t ht => ?_⟩
  have hmt : MapsTo (fun u : ℝ => -u) (Icc a p) (Icc (-p) (-a)) :=
    fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have := (hβ (-t) (hmt ht)).scomp t (hasDerivAt_neg t).hasDerivWithinAt hmt
  simpa [Function.comp_def] using this

/-- RS3b-ii: a solution on `[a,b]` through any `(t₁, x)`. -/
theorem exists_sol {f : ℝ → E → E} {a b : ℝ} {K : ℝ≥0}
    (hL : ∀ t ∈ Icc a b, LipschitzWith K (f t)) (hc : ∀ x, ContinuousOn (f · x) (Icc a b))
    {t₁ : ℝ} (ht₁ : t₁ ∈ Icc a b) (x : E) :
    ∃ α : ℝ → E, α t₁ = x ∧ ∀ t ∈ Icc a b, HasDerivWithinAt α (f t (α t)) (Icc a b) t := by
  obtain ⟨α, hα0, hα⟩ := exists_bwd hL hc t₁ ht₁ x
  obtain ⟨β, hβ0, hβ⟩ := exists_fwd hL hc t₁ ht₁ x
  refine ⟨fun u => if u ≤ t₁ then α u else β u, by simp [hα0], ?_⟩
  refine hasDerivWithinAt_glue ht₁.1 ht₁.2 hα hβ (fun u hu => by simp [hu.2]) (fun u hu => ?_)
  rcases hu.1.lt_or_eq with h' | h'
  · simp [not_le.2 h']
  · show (if u ≤ t₁ then α u else β u) = β u
    rw [← h']; simp [hα0, hβ0]

omit [CompleteSpace E] in
/-- RS3b-iii: uniqueness on `[a,b]` from any matching time `t₁ ∈ [a,b]`. -/
theorem sol_unique {f : ℝ → E → E} {a b : ℝ} {K : ℝ≥0}
    (hL : ∀ t ∈ Icc a b, LipschitzWith K (f t)) {α β : ℝ → E}
    (hα : ∀ t ∈ Icc a b, HasDerivWithinAt α (f t (α t)) (Icc a b) t)
    (hβ : ∀ t ∈ Icc a b, HasDerivWithinAt β (f t (β t)) (Icc a b) t)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Icc a b) (he : α t₁ = β t₁) : EqOn α β (Icc a b) := by
  have hαc : ContinuousOn α (Icc a b) := fun t ht => (hα t ht).continuousWithinAt
  have hβc : ContinuousOn β (Icc a b) := fun t ht => (hβ t ht).continuousWithinAt
  rw [← Icc_union_Icc_eq_Icc ht₁.1 ht₁.2]
  refine EqOn.union ?_ ?_
  · have hs : Icc a t₁ ⊆ Icc a b := Icc_subset_Icc le_rfl ht₁.2
    have hI : ∀ t ∈ Ioc a t₁, Icc a b ∈ 𝓝[≤] t := fun t ht =>
      mem_of_superset (Icc_mem_nhdsLE ht.1) (Icc_subset_Icc le_rfl (ht.2.trans ht₁.2))
    exact ODE_solution_unique_of_mem_Icc_left (s := fun _ => univ)
      (fun t ht => (hL t (hs (Ioc_subset_Icc_self ht))).lipschitzOnWith)
      (hαc.mono hs) (fun t ht => (hα t (hs (Ioc_subset_Icc_self ht))).mono_of_mem_nhdsWithin (hI t ht))
      (fun _ _ => mem_univ _)
      (hβc.mono hs) (fun t ht => (hβ t (hs (Ioc_subset_Icc_self ht))).mono_of_mem_nhdsWithin (hI t ht))
      (fun _ _ => mem_univ _) he
  · have hs : Icc t₁ b ⊆ Icc a b := Icc_subset_Icc ht₁.1 le_rfl
    have hI : ∀ t ∈ Ico t₁ b, Icc a b ∈ 𝓝[≥] t := fun t ht =>
      mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc (ht₁.1.trans ht.1) le_rfl)
    exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ)
      (fun t ht => (hL t (hs (Ico_subset_Icc_self ht))).lipschitzOnWith)
      (hαc.mono hs) (fun t ht => (hα t (hs (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin (hI t ht))
      (fun _ _ => mem_univ _)
      (hβc.mono hs) (fun t ht => (hβ t (hs (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin (hI t ht))
      (fun _ _ => mem_univ _) he

end KineticRiesz.Impl.LaneH.RemStab
