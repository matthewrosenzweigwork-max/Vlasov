module

public import KineticRiesz.Frozen.Shared.margLE
public import KineticRiesz.Frozen.Shared.IsSymmetric
public import KineticRiesz.Frozen.Shared.ContiguousTo
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# prop:criterion, #TV (l.1032-1050) and contiguity algebra

Block averaging (`blockAvg`, variance `≤ 1/⌊N/k⌋` under `ν^{⊗N}`), the per-`N` TV bound for the
`k`-marginal of a symmetric law, and the diagonal (sup over time) form consumed by conjunct C4 of
`prop_criterion`. `contiguousTo_of_etvDist` is consumed by #normalization (C5 transfer, l.1099).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

namespace KineticRiesz.Impl.LaneE.Criterion
section Block


variable {α : Type*} [MeasurableSpace α]

theorem pi_map_comp_injective (ν : Measure α) [IsProbabilityMeasure ν] {k N : ℕ}
    {e : Fin k → Fin N} (he : Function.Injective e) :
    (Measure.pi fun _ : Fin N => ν).map (fun Z => Z ∘ e) = Measure.pi fun _ : Fin k => ν := by
  classical
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
  have hpre : (fun Z : Fin N → α => Z ∘ e) ⁻¹' univ.pi s =
      univ.pi (Function.extend e s fun _ => univ) := by
    ext Z
    simp only [mem_preimage, mem_univ_pi, Function.comp_apply]
    constructor
    · intro h j
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj
        rw [he.extend_apply]; exact h i
      · rw [Function.extend_apply' _ _ _ hj]; trivial
    · intro h i
      have := h (e i)
      rwa [he.extend_apply] at this
  rw [hpre, Measure.pi_pi, ← Finset.prod_mul_prod_compl (Finset.univ.image e),
    Finset.prod_image (fun x _ y _ h => he h)]
  simp only [he.extend_apply]
  rw [Finset.prod_eq_one (s := (Finset.univ.image e)ᶜ), mul_one]
  intro j hj
  have : ¬ ∃ i, e i = j := by simpa using hj
  rw [Function.extend_apply' _ _ _ this, measure_univ]

/-- Indices of the `l`-th block of length `k` inside `Fin N`. -/
theorem block_lt {k N : ℕ} (l : Fin (N / k)) (j : Fin k) : (l : ℕ) * k + j < N := by
  have h1 : (l : ℕ) + 1 ≤ N / k := l.2
  have h2 : ((l : ℕ) + 1) * k ≤ N / k * k := Nat.mul_le_mul_right _ h1
  have h3 : N / k * k ≤ N := Nat.div_mul_le_self N k
  have : (l : ℕ) * k + j < ((l : ℕ) + 1) * k := by rw [add_mul, one_mul]; omega
  omega

def blockEmb {k N : ℕ} (l : Fin (N / k)) : Fin k → Fin N := fun j => ⟨l * k + j, block_lt l j⟩

theorem blockEmb_injective {k N : ℕ} (l : Fin (N / k)) : Function.Injective (blockEmb l) := by
  intro j j' h
  simp only [blockEmb, Fin.mk.injEq] at h
  exact Fin.ext (by omega)

theorem blockEmb_ne {k N : ℕ} {l l' : Fin (N / k)} (hll : l ≠ l') (j j' : Fin k) :
    blockEmb l j ≠ blockEmb l' j' := by
  intro h
  simp only [blockEmb, Fin.mk.injEq] at h
  have hj := j.2
  have hj' := j'.2
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hll) with hlt | hlt
  · have : ((l : ℕ) + 1) * k ≤ (l' : ℕ) * k := Nat.mul_le_mul_right _ hlt
    rw [add_mul, one_mul] at this; omega
  · have : ((l' : ℕ) + 1) * k ≤ (l : ℕ) * k := Nat.mul_le_mul_right _ hlt
    rw [add_mul, one_mul] at this; omega

/-- Block average `B_N` of `𝟙_S` over the `⌊N/k⌋` disjoint blocks (l.1036-1039). -/
noncomputable def blockAvg {k N : ℕ} (S : Set (Fin k → α)) (Z : Fin N → α) : ℝ :=
  ((N / k : ℕ) : ℝ)⁻¹ * ∑ l : Fin (N / k), S.indicator 1 (Z ∘ blockEmb l)

theorem measurable_blockInd {k N : ℕ} {S : Set (Fin k → α)} (hS : MeasurableSet S)
    (l : Fin (N / k)) : Measurable fun Z : Fin N → α => S.indicator (1 : (Fin k → α) → ℝ)
      (Z ∘ blockEmb l) :=
  (measurable_const.indicator hS).comp (by fun_prop)

omit [MeasurableSpace α] in
theorem blockInd_mem {k N : ℕ} (S : Set (Fin k → α)) (l : Fin (N / k)) (Z : Fin N → α) :
    S.indicator (1 : (Fin k → α) → ℝ) (Z ∘ blockEmb l) ∈ Icc (0 : ℝ) 1 := by
  by_cases h : Z ∘ blockEmb l ∈ S <;> simp [h]

theorem measurable_blockAvg {k N : ℕ} {S : Set (Fin k → α)} (hS : MeasurableSet S) :
    Measurable (blockAvg (N := N) S) :=
  measurable_const.mul (Finset.measurable_sum _ fun l _ => measurable_blockInd hS l)

omit [MeasurableSpace α] in
theorem blockAvg_mem {k N : ℕ} (S : Set (Fin k → α)) (hL : 0 < N / k) (Z : Fin N → α) :
    blockAvg S Z ∈ Icc (0 : ℝ) 1 := by
  have hL' : (0 : ℝ) < ((N / k : ℕ) : ℝ) := by exact_mod_cast hL
  have hs0 : 0 ≤ ∑ l : Fin (N / k), S.indicator (1 : (Fin k → α) → ℝ) (Z ∘ blockEmb l) :=
    Finset.sum_nonneg fun l _ => (blockInd_mem S l Z).1
  have hs1 : ∑ l : Fin (N / k), S.indicator (1 : (Fin k → α) → ℝ) (Z ∘ blockEmb l) ≤
      ((N / k : ℕ) : ℝ) := by
    calc _ ≤ ∑ _l : Fin (N / k), (1 : ℝ) := Finset.sum_le_sum fun l _ => (blockInd_mem S l Z).2
      _ = _ := by simp
  refine ⟨mul_nonneg (inv_nonneg.2 hL'.le) hs0, ?_⟩
  rw [blockAvg, inv_mul_le_iff₀ hL', mul_one]; exact hs1

/-- Variance of the block average under a product law: `𝔼(B_N - c)² ≤ 1/⌊N/k⌋` (l.1040). -/
theorem integral_blockAvg_sub_sq_le (ν : Measure α) [IsProbabilityMeasure ν] {k N : ℕ}
    {S : Set (Fin k → α)} (hS : MeasurableSet S) (hL : 0 < N / k) :
    ∫ Z, (blockAvg S Z - (Measure.pi fun _ : Fin k => ν).real S) ^ 2
      ∂(Measure.pi fun _ : Fin N => ν) ≤ ((N / k : ℕ) : ℝ)⁻¹ := by
  classical
  set P := Measure.pi fun _ : Fin N => ν with hP
  set c := (Measure.pi fun _ : Fin k => ν).real S with hc
  set L : ℝ := ((N / k : ℕ) : ℝ) with hLdef
  have hL' : 0 < L := by simp only [hLdef]; exact_mod_cast hL
  set Y : Fin (N / k) → (Fin N → α) → ℝ :=
    fun l Z => S.indicator (1 : (Fin k → α) → ℝ) (Z ∘ blockEmb l) - c with hY
  have hc01 : c ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hYm : ∀ l, Measurable (Y l) := fun l => (measurable_blockInd hS l).sub measurable_const
  have hYb : ∀ l Z, |Y l Z| ≤ 1 := by
    intro l Z
    have := blockInd_mem S l Z
    rw [abs_le]; constructor <;> simp only [hY] <;> linarith [hc01.1, hc01.2, this.1, this.2]
  have hYi : ∀ l, Integrable (Y l) P := fun l =>
    Integrable.of_bound (hYm l).aestronglyMeasurable 1 (ae_of_all _ fun Z => by
      rw [Real.norm_eq_abs]; exact hYb l Z)
  have hEY : ∀ l, ∫ Z, Y l Z ∂P = 0 := by
    intro l
    simp only [hY]
    rw [integral_sub (Integrable.of_bound (measurable_blockInd hS l).aestronglyMeasurable 1
      (ae_of_all _ fun Z => by
        have := blockInd_mem S l Z
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2]))
      (integrable_const c), integral_const, probReal_univ, one_smul]
    have hmap : ∫ Z, S.indicator (1 : (Fin k → α) → ℝ) (Z ∘ blockEmb l) ∂P =
        ∫ y, S.indicator (1 : (Fin k → α) → ℝ) y ∂(P.map fun Z => Z ∘ blockEmb l) := by
      have hm : Measurable fun Z : Fin N → α => Z ∘ blockEmb l :=
        by fun_prop
      rw [integral_map hm.aemeasurable (measurable_one.indicator hS).aestronglyMeasurable]
    rw [hmap, hP, pi_map_comp_injective ν (blockEmb_injective l), integral_indicator_one hS]
    simp [hc]
  have hind : iIndepFun (fun (i : Fin N) (Z : Fin N → α) => Z i) P :=
    iIndepFun_pi (μ := fun _ : Fin N => ν) (X := fun _ (x : α) => x)
      (fun _ => measurable_id.aemeasurable)
  have hcross : ∀ l l', l ≠ l' → ∫ Z, Y l Z * Y l' Z ∂P = 0 := by
    intro l l' hll
    set Sl : Finset (Fin N) := Finset.univ.image (blockEmb l)
    set Sl' : Finset (Fin N) := Finset.univ.image (blockEmb l')
    have hdisj : Disjoint Sl Sl' := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j', -, hj'⟩ := Finset.mem_image.1 hx'
      exact blockEmb_ne hll j j' hj'.symm
    have hI := hind.indepFun_finset Sl Sl' hdisj (fun i => measurable_pi_apply i)
    let φ : (Sl → α) → ℝ := fun y => S.indicator (1 : (Fin k → α) → ℝ)
      (fun j => y ⟨blockEmb l j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩) - c
    let ψ : (Sl' → α) → ℝ := fun y => S.indicator (1 : (Fin k → α) → ℝ)
      (fun j => y ⟨blockEmb l' j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩) - c
    have hφ : Measurable φ := ((measurable_const.indicator hS).comp (by fun_prop)).sub
      measurable_const
    have hψ : Measurable ψ := ((measurable_const.indicator hS).comp (by fun_prop)).sub
      measurable_const
    have hI2 := hI.comp hφ hψ
    have hYl : Y l = φ ∘ (fun Z (i : Sl) => Z i) := rfl
    have hYl' : Y l' = ψ ∘ (fun Z (i : Sl') => Z i) := rfl
    rw [← hYl, ← hYl'] at hI2
    rw [hI2.integral_fun_mul_eq_mul_integral (hYm l).aestronglyMeasurable
      (hYm l').aestronglyMeasurable, hEY l, zero_mul]
  have hdiag : ∀ l, ∫ Z, Y l Z * Y l Z ∂P ≤ 1 := by
    intro l
    calc ∫ Z, Y l Z * Y l Z ∂P ≤ ∫ _Z, (1 : ℝ) ∂P := by
          refine integral_mono ((hYi l).mul_of_top_left ?_) (integrable_const _) fun Z => ?_
          · exact memLp_top_of_bound (hYm l).aestronglyMeasurable 1 (ae_of_all _ fun Z => by
              rw [Real.norm_eq_abs]; exact hYb l Z)
          · have := hYb l Z
            have h2 : Y l Z * Y l Z = |Y l Z| * |Y l Z| := (abs_mul_abs_self _).symm
            rw [h2]; nlinarith [abs_nonneg (Y l Z)]
      _ = 1 := by simp
  have hrepr : ∀ Z, blockAvg S Z - c = L⁻¹ * ∑ l, Y l Z := by
    intro Z
    simp only [blockAvg, hY, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← hLdef]
    field_simp
  have hsq : ∀ Z, (blockAvg S Z - c) ^ 2 = L⁻¹ ^ 2 * ∑ l, ∑ l', Y l Z * Y l' Z := by
    intro Z
    rw [hrepr, mul_pow, pow_two (∑ l, Y l Z), Finset.sum_mul_sum]
  have hint : ∀ l l', Integrable (fun Z => Y l Z * Y l' Z) P := fun l l' =>
    (hYi l').bdd_mul (hYm l).aestronglyMeasurable (ae_of_all _ fun Z => by
      rw [Real.norm_eq_abs]; exact hYb l Z)
  simp_rw [hsq]
  rw [integral_const_mul, integral_finsetSum _ fun l _ => integrable_finsetSum _ fun l' _ =>
    hint l l']
  have hinner : ∀ l, ∫ Z, ∑ l', Y l Z * Y l' Z ∂P ≤ 1 := by
    intro l
    rw [integral_finsetSum _ fun l' _ => hint l l', Finset.sum_eq_single l
      (fun l' _ hne => hcross l l' (Ne.symm hne)) (by simp)]
    exact hdiag l
  calc L⁻¹ ^ 2 * ∑ l, ∫ Z, ∑ l', Y l Z * Y l' Z ∂P ≤ L⁻¹ ^ 2 * ∑ _l : Fin (N / k), (1 : ℝ) := by
        gcongr with l; exact hinner l
    _ = L⁻¹ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          ← hLdef]
        field_simp

end Block
section TV


variable {d : ℕ}

/-- `μ A ≤ ν A + ‖μ - ν‖` (unhalved TV). -/
theorem measure_le_add_etvDist {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {A : Set α}
    (hA : MeasurableSet A) : μ A ≤ ν A + etvDist μ ν := by
  have h1 : etvDist (μ.restrict A) (ν.restrict A) ≤ etvDist μ ν := by
    rw [← etvDist_restrict_add_compl (μ := μ) (ν := ν) hA]; exact le_self_add
  have h2 := etvDist_triangle (μ.restrict A) (ν.restrict A) 0
  rw [etvDist_zero_right, etvDist_zero_right, Measure.restrict_apply_univ,
    Measure.restrict_apply_univ] at h2
  calc μ A ≤ etvDist (μ.restrict A) (ν.restrict A) + ν A := h2
    _ ≤ etvDist μ ν + ν A := by gcongr
    _ = ν A + etvDist μ ν := add_comm _ _

/-- For probability measures, a one-sided bound on all sets bounds the unhalved TV by twice it. -/
theorem etvDist_le_two_mul {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {δ : ℝ≥0∞}
    (h : ∀ A, MeasurableSet A → ν A ≤ μ A + δ) : etvDist μ ν ≤ 2 * δ := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  rw [hs.etvDist_eq]
  have hle : μ s ≤ ν s := by
    have := hs.le_on; rw [Measure.le_iff] at this
    simpa [Measure.restrict_apply MeasurableSet.univ] using this univ MeasurableSet.univ
  have hc : μ sᶜ - ν sᶜ = ν s - μ s := by
    rw [prob_compl_eq_one_sub hs.measurableSet, prob_compl_eq_one_sub hs.measurableSet]
    have h1 : μ s ≠ ⊤ := measure_ne_top _ _
    have h2 : ν s ≠ ⊤ := measure_ne_top _ _
    have hν1 : ν s ≤ 1 := prob_le_one
    rw [ENNReal.sub_sub_sub_cancel_left ENNReal.one_ne_top hν1]
  rw [hc, two_mul]
  have : ν s - μ s ≤ δ := tsub_le_iff_left.2 (h s hs.measurableSet)
  gcongr

theorem contiguousTo_of_etvDist {G P : (N : ℕ) → Measure (Config d N)}
    (h : Tendsto (fun N => etvDist (G N) (P N)) atTop (𝓝 0)) : ContiguousTo G P := by
  intro A hA hP
  have hsum : Tendsto (fun N => P N (A N) + etvDist (G N) (P N)) atTop (𝓝 0) := by
    simpa using hP.add h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) (fun N => measure_le_add_etvDist (hA N))

theorem ContiguousTo.trans' {G P P' : (N : ℕ) → Measure (Config d N)} (h1 : ContiguousTo G P)
    (h2 : ContiguousTo P P') : ContiguousTo G P' :=
  fun A hA h => h1 A hA (h2 A hA h)

/-- Under a symmetric law, the law of the coordinates along any injective `e : Fin k → Fin N`
is the law of the first `k` coordinates. -/
theorem map_comp_injective_eq_margLE {N k : ℕ} (hk : k ≤ N) {μ : Measure (Config d N)}
    (hμ : IsSymmetric μ) {e : Fin k → Fin N} (he : Function.Injective e) :
    μ.map (fun Z => Z ∘ e) = margLE k hk μ := by
  classical
  let e₀ : {x // x ∈ range (Fin.castLE hk)} ≃ {x // x ∈ range e} :=
    (Equiv.ofInjective _ (Fin.castLE_injective hk)).symm.trans (Equiv.ofInjective e he)
  let σ : Equiv.Perm (Fin N) := e₀.extendSubtype
  have hσ : ∀ i, σ (Fin.castLE hk i) = e i := by
    intro i
    simp only [σ, e₀]
    rw [Equiv.extendSubtype_apply_of_mem _ _ ⟨i, rfl⟩]
    simp only [Equiv.trans_apply]
    rw [show (⟨Fin.castLE hk i, ⟨i, rfl⟩⟩ : {x // x ∈ range (Fin.castLE hk)}) =
      Equiv.ofInjective _ (Fin.castLE_injective hk) i from rfl, Equiv.symm_apply_apply]
    rfl
  have hfun : (fun Z : Config d N => Z ∘ e) =
      (fun Y : Config d N => fun i => Y (Fin.castLE hk i)) ∘ (fun Z => Z ∘ σ) := by
    funext Z i; simp [hσ]
  have hm1 : Measurable fun Z : Config d N => Z ∘ σ := by fun_prop
  have hm2 : Measurable fun (Y : Config d N) (i : Fin k) => Y (Fin.castLE hk i) := by fun_prop
  rw [hfun, ← Measure.map_map hm2 hm1, hμ σ]
  rfl

end TV

theorem exists_etvDist_eq {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ s, MeasurableSet s ∧ etvDist μ ν = 2 * (ν s - μ s) := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  refine ⟨s, hs.measurableSet, ?_⟩
  rw [hs.etvDist_eq]
  have hc : μ sᶜ - ν sᶜ = ν s - μ s := by
    rw [prob_compl_eq_one_sub hs.measurableSet, prob_compl_eq_one_sub hs.measurableSet]
    have hν1 : ν s ≤ 1 := prob_le_one
    rw [ENNReal.sub_sub_sub_cancel_left ENNReal.one_ne_top hν1]
  rw [hc, two_mul]

variable {d : ℕ}

/-- Per-`N` form of l.1036-1048: block averaging bounds the unhalved TV of the `k`-marginal of a
symmetric law by `2(ε + μ(A))`, where `A` is an event of `ν^{⊗N}`-probability `≤ 1/(⌊N/k⌋ε²)`. -/
theorem etvDist_margLE_le_of_block {N k : ℕ} (hk : k ≤ N) (hL : 0 < N / k)
    {μ : Measure (Config d N)} [IsProbabilityMeasure μ] (hμ : IsSymmetric μ)
    (ν : Measure (Phase d)) [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set (Config d N), MeasurableSet A ∧
      etvDist (margLE k hk μ) (Measure.pi fun _ : Fin k => ν) ≤ 2 * (ENNReal.ofReal ε + μ A) ∧
      (Measure.pi fun _ : Fin N => ν) A ≤ ENNReal.ofReal (((N / k : ℕ) : ℝ)⁻¹ / ε ^ 2) := by
  classical
  have hmm : Measurable fun (Z : Config d N) (i : Fin k) => Z (Fin.castLE hk i) := by fun_prop
  have : IsProbabilityMeasure (margLE k hk μ) := by
    unfold margLE; infer_instance
  obtain ⟨s, hs, hTV⟩ := exists_etvDist_eq (margLE k hk μ) (Measure.pi fun _ : Fin k => ν)
  set c := (Measure.pi fun _ : Fin k => ν).real s with hc
  set L : ℝ := ((N / k : ℕ) : ℝ) with hLdef
  have hL' : 0 < L := by simp only [hLdef]; exact_mod_cast hL
  set A : Set (Config d N) := {Z | ε ≤ |blockAvg s Z - c|} with hA
  have hBm : Measurable (blockAvg (N := N) s) := measurable_blockAvg hs
  have habs : Measurable fun Z => |blockAvg s Z - c| :=
    continuous_abs.measurable.comp (hBm.sub measurable_const)
  have hAm : MeasurableSet A := measurableSet_le measurable_const habs
  refine ⟨A, hAm, ?_, ?_⟩
  · rw [hTV]
    gcongr
    -- `c - m ≤ ε + μ.real A`, `m = ∫ B dμ`
    have hBint : Integrable (blockAvg (N := N) s) μ :=
      Integrable.of_bound hBm.aestronglyMeasurable 1 (ae_of_all _ fun Z => by
        have := blockAvg_mem s hL Z
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2])
    have hm : ∫ Z, blockAvg s Z ∂μ = (margLE k hk μ).real s := by
      have hl : ∀ l : Fin (N / k), ∫ Z, s.indicator (1 : (Fin k → Phase d) → ℝ) (Z ∘ blockEmb l) ∂μ
          = (margLE k hk μ).real s := by
        intro l
        have hm' : Measurable fun Z : Config d N => Z ∘ blockEmb l := by fun_prop
        have := integral_map hm'.aemeasurable (μ := μ)
          (measurable_one.indicator hs).aestronglyMeasurable (f := s.indicator (1 : Config d k → ℝ))
        rw [← this, map_comp_injective_eq_margLE hk hμ (blockEmb_injective l),
          integral_indicator_one hs]
      simp only [blockAvg]
      rw [integral_const_mul, integral_finsetSum _ fun l _ =>
        Integrable.of_bound (measurable_blockInd hs l).aestronglyMeasurable 1
          (ae_of_all _ fun Z => by
            have := blockInd_mem s l Z
            rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2])]
      simp only [hl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hLdef]
      field_simp
    have hpt : ∀ Z, c - blockAvg s Z ≤ ε + A.indicator 1 Z := by
      intro Z
      by_cases hZ : Z ∈ A
      · have h1 := blockAvg_mem s hL Z
        have h2 : c ≤ 1 := measureReal_le_one
        simp only [hZ, indicator_of_mem, Pi.one_apply]; linarith [h1.1]
      · simp only [hZ, not_false_eq_true, indicator_of_notMem, add_zero]
        simp only [hA, mem_ofPred_eq, not_le] at hZ
        linarith [neg_abs_le (blockAvg s Z - c)]
    have hreal : c - (margLE k hk μ).real s ≤ ε + μ.real A := by
      rw [← hm]
      have hIi : Integrable (A.indicator (1 : Config d N → ℝ)) μ :=
        (integrable_const (1 : ℝ)).indicator hAm
      have := integral_mono (f := fun Z => c - blockAvg s Z)
        (g := fun Z => ε + A.indicator (1 : Config d N → ℝ) Z) ((integrable_const c).sub hBint) ((integrable_const ε).add hIi) hpt
      rw [integral_add (integrable_const ε) hIi,
        integral_const, probReal_univ, one_smul] at this
      have h1 : ∫ Z, A.indicator (1 : Config d N → ℝ) Z ∂μ = μ.real A := integral_indicator_one hAm
      have h2 : ∫ Z, (c - blockAvg s Z) ∂μ = c - ∫ Z, blockAvg s Z ∂μ := by
        rw [integral_sub (integrable_const c) hBint, integral_const, probReal_univ, one_smul]
      linarith
    rw [tsub_le_iff_left]
    have e1 : (Measure.pi fun _ : Fin k => ν) s = ENNReal.ofReal c := (ofReal_measureReal).symm
    have e2 : margLE k hk μ s = ENNReal.ofReal ((margLE k hk μ).real s) := (ofReal_measureReal).symm
    have e3 : μ A = ENNReal.ofReal (μ.real A) := (ofReal_measureReal).symm
    rw [e1, e2, e3, ← ENNReal.ofReal_add hε.le measureReal_nonneg,
      ← ENNReal.ofReal_add measureReal_nonneg (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · have hvar := integral_blockAvg_sub_sq_le (k := k) (N := N) ν hs hL
    have hsq : A ⊆ {Z | ε ^ 2 ≤ (blockAvg s Z - c) ^ 2} := by
      intro Z hZ
      simp only [hA, mem_ofPred_eq] at hZ ⊢
      rw [← sq_abs (blockAvg s Z - c)]
      exact pow_le_pow_left₀ hε.le hZ 2
    have hint : Integrable (fun Z => (blockAvg s Z - c) ^ 2) (Measure.pi fun _ : Fin N => ν) :=
      Integrable.of_bound ((hBm.sub measurable_const).pow_const 2).aestronglyMeasurable 1
        (ae_of_all _ fun Z => by
          have := blockAvg_mem s hL Z
          have hc01 : c ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [this.1, this.2, hc01.1, hc01.2])
    have hMk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun Z => sq_nonneg _) hint (ε ^ 2)
    have hle : (Measure.pi fun _ : Fin N => ν).real A ≤ L⁻¹ / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      calc (Measure.pi fun _ : Fin N => ν).real A * ε ^ 2
          ≤ (Measure.pi fun _ : Fin N => ν).real {Z | ε ^ 2 ≤ (blockAvg s Z - c) ^ 2} * ε ^ 2 := by
            gcongr; exact measure_ne_top _ _
        _ ≤ L⁻¹ := by linarith
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hle


theorem tendsto_div_blocks {k : ℕ → ℕ} (hk1 : ∀ N, 1 ≤ k N)
    (hko : Tendsto (fun N => (k N : ℝ) / N) atTop (𝓝 0)) :
    Tendsto (fun N => ((N / k N : ℕ) : ℝ)) atTop atTop := by
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < (k N : ℝ) / N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have : (1 : ℝ) ≤ k N := by exact_mod_cast hk1 N
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    positivity
  have h1 : Tendsto (fun N => ((k N : ℝ) / N)⁻¹) atTop atTop :=
    (tendsto_nhdsWithin_iff.2 ⟨hko, hpos⟩).inv_tendsto_nhdsGT_zero
  have h2 : Tendsto (fun N => ((k N : ℝ) / N)⁻¹ - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) h1
  refine tendsto_atTop_mono (fun N => ?_) h2
  rw [inv_div]
  have hk : (0 : ℝ) < k N := by exact_mod_cast hk1 N
  have hlt : N < N / k N * k N + k N := Nat.lt_div_mul_add (hk1 N)
  have hlt' : (N : ℝ) < ((N / k N : ℕ) : ℝ) * k N + k N := by exact_mod_cast hlt
  rw [sub_le_iff_le_add, div_le_iff₀ hk]
  linarith

/-- eq:TV, diagonal form (l.1049-1050: "both the observable and the time may vary with `N`"):
contiguity along every time sequence plus symmetry gives the uniform-in-time TV bound for the
`k_N`-marginals, `k_N = o(N)`. -/
theorem etvDist_margLE_eventually_le {ι : Type*} [Nonempty ι]
    (μ : (N : ℕ) → ι → Measure (Config d N)) (hμp : ∀ N t, IsProbabilityMeasure (μ N t))
    (hμs : ∀ N t, IsSymmetric (μ N t)) (ν : ι → Measure (Phase d))
    (hν : ∀ t, IsProbabilityMeasure (ν t))
    (hcont : ∀ tN : ℕ → ι, ContiguousTo (fun N => μ N (tN N))
      (fun N => Measure.pi fun _ : Fin N => ν (tN N)))
    (k : ℕ → ℕ) (hk1 : ∀ N, 1 ≤ k N) (hko : Tendsto (fun N => (k N : ℝ) / N) atTop (𝓝 0))
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ hk : k N ≤ N, ∀ t : ι,
      etvDist (margLE (k N) hk (μ N t)) (Measure.pi fun _ : Fin (k N) => ν t) ≤ ε := by
  classical
  obtain ⟨ε₀, hε₀, hε₀ε⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ENNReal.ofReal (4 * ε₀) < ε := by
    by_cases htop : ε = ⊤
    · exact ⟨1, one_pos, htop ▸ ENNReal.ofReal_lt_top⟩
    · have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
      refine ⟨ε.toReal / 8, by positivity, ?_⟩
      rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) htop]
      linarith
  have hL := tendsto_div_blocks hk1 hko
  have hev1 : ∀ᶠ N in atTop, k N ≤ N ∧ 0 < N / k N := by
    filter_upwards [hL.eventually_ge_atTop 1] with N hN
    have h0 : 0 < N / k N := by exact_mod_cast (zero_lt_one.trans_le hN)
    exact ⟨(Nat.div_pos_iff.1 h0).2, h0⟩
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  simp only [not_forall, not_le] at hcon
  let tN : ℕ → ι := fun N =>
    if h : ∃ hk : k N ≤ N, ∃ t, ε < etvDist (margLE (k N) hk (μ N t))
      (Measure.pi fun _ : Fin (k N) => ν t) then Classical.choose (Classical.choose_spec h)
    else Classical.arbitrary ι
  have hgood : ∀ N, ∀ h : k N ≤ N ∧ 0 < N / k N, ∃ A : Set (Config d N), MeasurableSet A ∧
      etvDist (margLE (k N) h.1 (μ N (tN N))) (Measure.pi fun _ : Fin (k N) => ν (tN N)) ≤
        2 * (ENNReal.ofReal ε₀ + μ N (tN N) A) ∧
      (Measure.pi fun _ : Fin N => ν (tN N)) A ≤
        ENNReal.ofReal (((N / k N : ℕ) : ℝ)⁻¹ / ε₀ ^ 2) := fun N h =>
    have := hμp N (tN N)
    have := hν (tN N)
    etvDist_margLE_le_of_block h.1 h.2 (hμs N (tN N)) (ν (tN N)) hε₀
  let A : (N : ℕ) → Set (Config d N) := fun N =>
    if h : k N ≤ N ∧ 0 < N / k N then Classical.choose (hgood N h) else ∅
  have hAm : ∀ N, MeasurableSet (A N) := by
    intro N
    by_cases h : k N ≤ N ∧ 0 < N / k N
    · simp only [A, dif_pos h]; exact (Classical.choose_spec (hgood N h)).1
    · simp only [A, dif_neg h]; exact MeasurableSet.empty
  have hPA : Tendsto (fun N => (Measure.pi fun _ : Fin N => ν (tN N)) (A N)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun N => ENNReal.ofReal (((N / k N : ℕ) : ℝ)⁻¹ / ε₀ ^ 2)) atTop
        (𝓝 0) := by
      have : Tendsto (fun N => ((N / k N : ℕ) : ℝ)⁻¹ / ε₀ ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp hL).div_const (ε₀ ^ 2)
      simpa using ENNReal.tendsto_ofReal this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hev1] with N h
    simp only [A, dif_pos h]; exact (Classical.choose_spec (hgood N h)).2.2
  have hQA := hcont tN A hAm hPA
  have hev2 : ∀ᶠ N in atTop, μ N (tN N) (A N) < ENNReal.ofReal ε₀ :=
    (tendsto_order.1 hQA).2 _ (ENNReal.ofReal_pos.2 hε₀)
  obtain ⟨N, ⟨hk, t, hlt⟩, hN1, hN2⟩ := (hcon.and_eventually (hev1.and hev2)).exists
  have hex : ∃ hk : k N ≤ N, ∃ t, ε < etvDist (margLE (k N) hk (μ N t))
      (Measure.pi fun _ : Fin (k N) => ν t) := ⟨hk, t, hlt⟩
  have htN : ε < etvDist (margLE (k N) hN1.1 (μ N (tN N)))
      (Measure.pi fun _ : Fin (k N) => ν (tN N)) := by
    have := Classical.choose_spec (Classical.choose_spec hex)
    simp only [tN, dif_pos hex]
    exact this
  have hbound := (Classical.choose_spec (hgood N hN1)).2.1
  have hAN : A N = Classical.choose (hgood N hN1) := by simp only [A, dif_pos hN1]
  rw [← hAN] at hbound
  have : etvDist (margLE (k N) hN1.1 (μ N (tN N))) (Measure.pi fun _ : Fin (k N) => ν (tN N))
      < ε := by
    calc _ ≤ 2 * (ENNReal.ofReal ε₀ + μ N (tN N) (A N)) := hbound
      _ ≤ 2 * (ENNReal.ofReal ε₀ + ENNReal.ofReal ε₀) := by gcongr
      _ = ENNReal.ofReal (4 * ε₀) := by
          rw [← ENNReal.ofReal_add hε₀.le hε₀.le, ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_mul (by norm_num)]
          ring_nf
      _ < ε := hε₀ε
  exact absurd htN (not_lt.2 this.le)

end KineticRiesz.Impl.LaneE.Criterion
