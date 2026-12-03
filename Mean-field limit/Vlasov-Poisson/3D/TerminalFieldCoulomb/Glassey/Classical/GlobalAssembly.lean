import Mathlib
import TerminalFieldCoulomb.Glassey.Classical.Continuation
import TerminalFieldCoulomb.Glassey.Classical.Uniqueness

/-!
# Global assembly (conditional on the field-`C¹` shape and on a priori bounds)

Graph nodes `g_local_existence` / `g_class_membership` / `g_support_compact` (assembly part,
partial). From field-form solutions on every horizon `[0, n]` (continuation criterion) a single
global `C¹` field is assembled (`limField`), using finite-horizon uniqueness
(`eq_of_isC1Bounded`) for compatibility. Its transport of `f₀` is in the frozen class with locally
bounded support.

* `exists_global_of_apriori_of_fieldC1Lip` (**conditional helper**): consumes `hF1` (UPDATE-3
  field-`C¹` shape, verbatim) and the per-horizon a priori bounds `hap` for field-form solutions;
  discharges neither.
* `isDatum_of_contDiff_hasCompactSupport`: a `C¹_c` datum has finite `(R₀, M₀, L₀)`.
* `glassey_thm_4_1_1_plasma_of_apriori_of_fieldC1Lip` (**conditional helper**): the frozen E1
  statement verbatim in its conclusion, under `hF1` and the a priori bounds for the given datum
  (plasma normalization `c = 1/(4π)`). It does NOT prove the frozen theorem.
-/

namespace TerminalFieldCoulomb.Glassey

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal

/-- Assembled field from a compatible family `E n` (solutions on `[0, n]`). -/
noncomputable def limField (E : ℕ → ℝ → Space → Space) : ℝ → Space → Space :=
  fun t x => E (⌈t⌉₊ + 1) (max t 0) x

/-- Its derivative. -/
noncomputable def limDeriv (DE : ℕ → ℝ → Space → Space →L[ℝ] Space) :
    ℝ → Space → Space →L[ℝ] Space :=
  fun t x => DE (⌈t⌉₊ + 1) (max t 0) x

theorem lt_ceil_add_one (t : ℝ) : t < ((⌈t⌉₊ + 1 : ℕ) : ℝ) := by
  push_cast; linarith [Nat.le_ceil t]

variable {E : ℕ → ℝ → Space → Space} {DE : ℕ → ℝ → Space → Space →L[ℝ] Space}

theorem limField_eq (hcompat : ∀ n m : ℕ, ∀ t ∈ Icc (0 : ℝ) (min (n : ℝ) m), E n t = E m t)
    {n : ℕ} {t : ℝ} (ht : t < n) : limField E t = E n (max t 0) := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine hcompat _ n (max t 0) ⟨le_max_right _ _, le_min ?_ (max_le ht.le h0)⟩
  exact max_le (lt_ceil_add_one t).le (Nat.cast_nonneg _)

theorem limDeriv_eq (hC1 : ∀ n, IsC1SpaceField (E n) (DE n))
    (hcompat : ∀ n m : ℕ, ∀ t ∈ Icc (0 : ℝ) (min (n : ℝ) m), E n t = E m t)
    {n : ℕ} {t : ℝ} (ht : t < n) (x : Space) : limDeriv DE t x = DE n (max t 0) x := by
  have h1 : HasFDerivAt (limField E t) (limDeriv DE t x) x :=
    (hC1 (⌈t⌉₊ + 1)).hasFDerivAt (max t 0) x
  rw [limField_eq hcompat ht] at h1
  exact h1.unique ((hC1 n).hasFDerivAt (max t 0) x)

theorem isC1SpaceField_limField (hC1 : ∀ n, IsC1SpaceField (E n) (DE n))
    (hcompat : ∀ n m : ℕ, ∀ t ∈ Icc (0 : ℝ) (min (n : ℝ) m), E n t = E m t) :
    IsC1SpaceField (limField E) (limDeriv DE) := by
  have hmx : Continuous fun q : ℝ × Space => (max q.1 0, q.2) :=
    (continuous_fst.max continuous_const).prodMk continuous_snd
  refine ⟨⟨continuous_iff_continuousAt.2 fun p => ?_, fun T => ?_⟩,
    fun t x => (hC1 (⌈t⌉₊ + 1)).hasFDerivAt (max t 0) x,
    continuous_iff_continuousAt.2 fun p => ?_⟩
  · have hpn := lt_ceil_add_one p.1
    refine ((hC1 (⌈p.1⌉₊ + 1)).continuous.comp hmx).continuousAt.congr ?_
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hpn] with q hq
    show E (⌈p.1⌉₊ + 1) (max q.1 0) q.2 = limField E q.1 q.2
    rw [limField_eq hcompat hq]
  · obtain ⟨K, hK⟩ := (hC1 (⌈T⌉₊ + 1)).lipschitz (max T 0)
    refine ⟨K, fun t ht => ?_⟩
    rw [limField_eq hcompat (ht.2.trans_lt (lt_ceil_add_one T))]
    exact hK _ ⟨by linarith [le_max_right t 0, le_max_right T 0], max_le_max ht.2 le_rfl⟩
  · have hpn := lt_ceil_add_one p.1
    refine ((hC1 (⌈p.1⌉₊ + 1)).continuous_deriv.comp hmx).continuousAt.congr ?_
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hpn] with q hq
    show DE (⌈p.1⌉₊ + 1) (max q.1 0) q.2 = limDeriv DE q.1 q.2
    rw [limDeriv_eq hC1 hcompat hq]

theorem flow_limField (hcompat : ∀ n m : ℕ, ∀ t ∈ Icc (0 : ℝ) (min (n : ℝ) m), E n t = E m t)
    (hL : IsLipField (charField (limField E))) {n : ℕ} (hLn : IsLipField (charField (E n)))
    {t : ℝ} (ht0 : 0 ≤ t) (htn : t < n) (z : Phase) : hL.flow t z 0 = hLn.flow t z 0 := by
  refine (hL.eq_flow_of_Icc (a := 0) (b := t) ⟨ht0, le_rfl⟩ (γ := hLn.flow t z) (fun r hr => ?_)
    (hLn.flow_self t z) 0 ⟨le_rfl, ht0⟩).symm
  have e : charField (limField E) r = charField (E n) r := by
    funext w
    simp only [charField, limField_eq hcompat (hr.2.trans_lt htn), max_eq_left hr.1]
  rw [e]
  exact (hLn.hasDerivAt_flow t z r).hasDerivWithinAt

theorem abs_transportSol_le {f₀ : Phase → ℝ} {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hM : ∀ z, |f₀ z| ≤ M₀)
    (E : ℝ → Space → Space) (t : ℝ) (z : Phase) : |transportSol f₀ E t z| ≤ M₀ := by
  unfold transportSol
  split_ifs
  · exact hM _
  · simpa using hM₀

/-- **Global existence, conditional helper** (consumes `hF1`, the UPDATE-3 field-`C¹` shape,
verbatim, and the per-horizon a priori bounds `hap` for field-form solutions; discharges
neither). -/
theorem exists_global_of_apriori_of_fieldC1Lip (c : ℝ)
    (hF1 : ∀ (ρ : ℝ → Space → ℝ) (T R M Λ : ℝ), 0 ≤ T →
      ContinuousOn (uncurry ρ) (Icc 0 T ×ˢ univ) →
      (∀ t ∈ Icc 0 T, ∀ y, ρ t y ≠ 0 → ‖y‖ ≤ R) → (∀ t ∈ Icc 0 T, ∀ y, |ρ t y| ≤ M) →
      (∀ t ∈ Icc 0 T, ∀ y y', |ρ t y - ρ t y'| ≤ Λ * ‖y - y'‖) →
      ∃ DE : ℝ → Space → Space →L[ℝ] Space,
        (∀ t ∈ Icc 0 T, ∀ x,
          HasFDerivAt (fun x' => ∫ y, ρ t y • coulombForce (x' - y)) (DE t x) x) ∧
        ContinuousOn (uncurry DE) (Icc 0 T ×ˢ univ))
    {f₀ : Phase → ℝ} {R₀ M₀ L₀ : ℝ} (hd : IsDatum f₀ R₀ M₀ L₀) (hR₀ : 0 ≤ R₀)
    (hM₀ : 0 ≤ M₀) (hL₀ : 0 ≤ L₀)
    (hap : ∀ N : ℝ, 0 ≤ N → ∃ R L : ℝ, 0 ≤ R ∧ 0 ≤ L ∧
      ∀ T ∈ Icc 0 N, ∀ E, IsFieldSol c f₀ T E → ∀ t ∈ Icc 0 T,
        (∀ x v, transportSol f₀ E t (phase x v) ≠ 0 → ‖x‖ ≤ R ∧ ‖v‖ ≤ R) ∧
        ∀ z z', |transportSol f₀ E t z - transportSol f₀ E t z'| ≤ L * ‖z - z'‖) :
    ∃ F : ℝ → Phase → ℝ, IsC1VlasovPoissonSolution c f₀ F ∧ HasLocallyBoundedSupport F := by
  have hex : ∀ n : ℕ, ∃ R L : ℝ, ∃ E, IsFieldSol c f₀ n E ∧
      IsLipBounded (transportSol f₀ E) n R M₀ L := fun n => by
    obtain ⟨R, L, hR, hL, hap'⟩ := hap n (Nat.cast_nonneg n)
    obtain ⟨E, h1, h2⟩ := exists_fieldSol_of_apriori_of_fieldC1Lip c hF1 hd hR₀ hM₀ hL₀ hR hL
      (Nat.cast_nonneg n) hap'
    exact ⟨R, L, E, h1, h2⟩
  choose R L E hE hB using hex
  choose DE hC1 using fun n => (hE n).1
  -- finite-horizon uniqueness gives compatibility
  have huniq : ∀ n m : ℕ, ∀ t ∈ Icc (0 : ℝ) (min (n : ℝ) m),
      transportSol f₀ (E n) t = transportSol f₀ (E m) t := by
    intro n m t ht
    obtain ⟨hCn, hin, heqn⟩ := (hE n).frozenForm hd.contDiff
    obtain ⟨hCm, him, heqm⟩ := (hE m).frozenForm hd.contDiff
    have hFn : IsC1Bounded (transportSol f₀ (E n)) (min (n : ℝ) m) (max (R n) (R m)) :=
      ⟨hCn, fun s hs x v hne => by
        have h := (hB n).support s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ x v hne
        exact ⟨h.1.trans (le_max_left _ _), h.2.trans (le_max_left _ _)⟩⟩
    have hFm : IsC1Bounded (transportSol f₀ (E m)) (min (n : ℝ) m) (max (R n) (R m)) :=
      ⟨hCm, fun s hs x v hne => by
        have h := (hB m).support s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩ x v hne
        exact ⟨h.1.trans (le_max_right _ _), h.2.trans (le_max_right _ _)⟩⟩
    exact eq_of_isC1Bounded c (le_min (Nat.cast_nonneg n) (Nat.cast_nonneg m)) hFn hFm
      (fun s hs => heqn s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩)
      (fun s hs => heqm s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩) (by rw [hin, him]) t ht
  have hcompat : ∀ n m : ℕ, ∀ t ∈ Icc (0 : ℝ) (min (n : ℝ) m), E n t = E m t := by
    intro n m t ht
    funext x
    rw [(hE n).2 t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ x,
      (hE m).2 t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩ x, coulombField_congr (huniq n m t ht)]
  have hC := isC1SpaceField_limField hC1 hcompat
  -- the assembled field is a field-form solution on every horizon
  have hsol : ∀ T : ℝ, IsFieldSol c f₀ T (limField E) := by
    intro T
    refine ⟨⟨_, hC⟩, fun t ht x => ?_⟩
    have htn := lt_ceil_add_one t
    rw [limField_eq hcompat htn, max_eq_left ht.1, (hE _).2 t ⟨ht.1, htn.le⟩ x]
    congr 1
    refine congrFun (coulombField_congr ?_) x
    rw [transportSol_eq (hC1 _).isC1Field.lip, transportSol_eq hC.isC1Field.lip]
    funext z
    exact congrArg f₀ (flow_limField hcompat hC.isC1Field.lip _ ht.1 htn z).symm
  set F := transportSol f₀ (limField E)
  have hLB : ∀ T : ℝ, 0 ≤ T → ∃ R L, IsLipBounded F T R M₀ L := by
    intro T hT
    obtain ⟨R', L', -, hL', hapT⟩ := hap T hT
    exact ⟨R', L', fun t ht x v hne => (hapT T ⟨hT, le_rfl⟩ _ (hsol T) t ht).1 x v hne,
      fun t _ z => abs_transportSol_le hM₀ hd.bound _ t z, hL',
      fun t ht z z' => (hapT T ⟨hT, le_rfl⟩ _ (hsol T) t ht).2 z z'⟩
  obtain ⟨hCF, hinit, -⟩ := (hsol 0).frozenForm hd.contDiff
  refine ⟨F, ⟨hCF, hinit, fun t ht x => ?_, fun t ht x => ?_, fun t ht x v =>
    ((hsol t).frozenForm hd.contDiff).2.2 t ⟨ht, le_rfl⟩ x v⟩, fun T => ?_⟩
  · obtain ⟨R', L', h⟩ := hLB t ht
    exact h.integrable_slice ⟨ht, le_rfl⟩ x
  · obtain ⟨R', L', h⟩ := hLB t ht
    exact h.field_integrable ⟨ht, le_rfl⟩ x
  · obtain ⟨R', L', h⟩ := hLB (max T 0) (le_max_right _ _)
    exact ⟨R', fun t ht x v hne => h.support t ⟨ht.1, ht.2.trans (le_max_left _ _)⟩ x v hne⟩

/-- A `C¹` compactly supported datum has finite support radius, sup and Lipschitz constant. -/
theorem isDatum_of_contDiff_hasCompactSupport {F₀ : Phase → ℝ} (h1 : ContDiff ℝ 1 F₀)
    (hc : HasCompactSupport F₀) :
    ∃ R₀ M₀ L₀ : ℝ, 0 ≤ R₀ ∧ 0 ≤ M₀ ∧ 0 ≤ L₀ ∧ IsDatum F₀ R₀ M₀ L₀ := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Phase)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous h1.continuous
  obtain ⟨K, hK⟩ := h1.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  refine ⟨max R 0, max M 0, K, le_max_right _ _, le_max_right _ _, K.2,
    ⟨h1, fun x v hne => ?_, fun z => ?_, fun z z' => ?_⟩⟩
  · have hz := mem_closedBall_zero_iff.1 (hR (subset_tsupport F₀ hne))
    exact ⟨(norm_pos_le (phase x v)).trans (hz.trans (le_max_left _ _)),
      (norm_vel_le (phase x v)).trans (hz.trans (le_max_left _ _))⟩
  · exact (Real.norm_eq_abs _ ▸ hM z).trans (le_max_left _ _)
  · have := hK.dist_le_mul z z'
    rwa [Real.dist_eq, dist_eq_norm] at this

/-- **Conditional helper for the frozen E1 statement** (`c = 1/(4π)`, plasma sign): the frozen
conclusion of `glassey_thm_4_1_1_plasma` verbatim, under `hF1` (UPDATE-3 field-`C¹` shape,
verbatim) and the per-horizon a priori bounds `hap` for field-form solutions from `F₀`.
Uniqueness is `vp_uniqueness` (proved). Discharges neither `hF1` nor `hap`; does NOT prove the
frozen theorem. -/
theorem glassey_thm_4_1_1_plasma_of_apriori_of_fieldC1Lip
    (hF1 : ∀ (ρ : ℝ → Space → ℝ) (T R M Λ : ℝ), 0 ≤ T →
      ContinuousOn (uncurry ρ) (Icc 0 T ×ˢ univ) →
      (∀ t ∈ Icc 0 T, ∀ y, ρ t y ≠ 0 → ‖y‖ ≤ R) → (∀ t ∈ Icc 0 T, ∀ y, |ρ t y| ≤ M) →
      (∀ t ∈ Icc 0 T, ∀ y y', |ρ t y - ρ t y'| ≤ Λ * ‖y - y'‖) →
      ∃ DE : ℝ → Space → Space →L[ℝ] Space,
        (∀ t ∈ Icc 0 T, ∀ x,
          HasFDerivAt (fun x' => ∫ y, ρ t y • coulombForce (x' - y)) (DE t x) x) ∧
        ContinuousOn (uncurry DE) (Icc 0 T ×ˢ univ))
    (F₀ : Phase → ℝ) (_h0 : ∀ z, 0 ≤ F₀ z) (h1 : ContDiff ℝ 1 F₀) (hc : HasCompactSupport F₀)
    (hap : ∀ N : ℝ, 0 ≤ N → ∃ R L : ℝ, 0 ≤ R ∧ 0 ≤ L ∧
      ∀ T ∈ Icc 0 N, ∀ E, IsFieldSol (1 / (4 * Real.pi)) F₀ T E → ∀ t ∈ Icc 0 T,
        (∀ x v, transportSol F₀ E t (phase x v) ≠ 0 → ‖x‖ ≤ R ∧ ‖v‖ ≤ R) ∧
        ∀ z z', |transportSol F₀ E t z - transportSol F₀ E t z'| ≤ L * ‖z - z'‖) :
    ∃ F : ℝ → Phase → ℝ,
      (IsC1VlasovPoissonSolution (1 / (4 * Real.pi)) F₀ F ∧ HasLocallyBoundedSupport F) ∧
      ∀ G : ℝ → Phase → ℝ,
        IsC1VlasovPoissonSolution (1 / (4 * Real.pi)) F₀ G → HasLocallyBoundedSupport G →
          ∀ t, 0 ≤ t → G t = F t := by
  obtain ⟨R₀, M₀, L₀, hR₀, hM₀, hL₀, hd⟩ := isDatum_of_contDiff_hasCompactSupport h1 hc
  obtain ⟨F, hF, hFs⟩ := exists_global_of_apriori_of_fieldC1Lip _ hF1 hd hR₀ hM₀ hL₀ hap
  exact ⟨F, ⟨hF, hFs⟩, fun G hG hGs => vp_uniqueness _ F₀ hF hFs hG hGs⟩

end TerminalFieldCoulomb.Glassey
