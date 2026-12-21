module

public import KineticRiesz.Impl.LaneG.FailFiv5DefsA
public import KineticRiesz.Impl.LaneG.FailFiv5Chart
public import KineticRiesz.Impl.LaneD.FivInjPkg2

/-!
# th:failure (iv), node Fiv5g (DENS_A): output coordinates and the restricted set (source l.6700-6733)

Pieces of 5g between the chart layer (F's FailFiv5Chart v3) and DENS_A (FIV5_IFACES v3):
* `endS`, `selOut`, `selLin`, `selEquiv`, `selCoord`: the selected phases of the one-pair marginal (labels `0, 1` =
  centre ± half difference of pair `0`, label `i ≥ 2` = observed single `i - 2`), through `S` at the outgoing endpoint
  `σ = 1`; a linear isomorphism from the coordinates of `fiv5F` ("passing from half differences to individual phases has
  fixed Jacobian cost", l.6723-6724);
* `exists_addHaar_preimage_eq`: a continuous linear equivalence scales Haar measure by a finite constant;
* `measurableSet_fiv5SIn`, `measurableSet_fiv5S`, `norm_le_of_mem_fiv5SIn`: the restricted set is measurable and bounded
  (inputs of the cube lemma `map_le_of_pkg_v2`).
UNCONDITIONAL. Proof-internal helpers for th:failure; no frozen statement. Author D; reviewer B.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.Fiv5

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
  KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The endpoint phase map: `S` for the outgoing endpoint `σ = 1` (the `+h` branch of `failMix`), else the identity. -/
def endS (d : ℕ) (σ : ℝ) (v : Pos d) : Pos d := if σ = 1 then srcS d v else v

theorem endS_add (σ : ℝ) (v w : Pos d) : endS d σ (v + w) = endS d σ v + endS d σ w := by
  unfold endS; split_ifs <;> simp

theorem endS_sub (σ : ℝ) (v w : Pos d) : endS d σ (v - w) = endS d σ v - endS d σ w := by
  unfold endS; split_ifs <;> simp

theorem endS_smul (σ c : ℝ) (v : Pos d) : endS d σ (c • v) = c • endS d σ v := by
  unfold endS; split_ifs <;> simp

theorem endS_injective (σ : ℝ) : Function.Injective (endS d σ) := by
  intro v w h; unfold endS at h; split_ifs at h
  · exact (srcS d).injective h
  · exact h

/-- The selected phases from the chart output: labels `0, 1` are the two members of pair `0`
(centre ± half difference), label `i ≥ 2` is the observed single `i - 2`; all through `endS σ`. -/
def selOut (σ : ℝ) {k : ℕ} (o : Fiv5Out d k) : Config d k := fun i =>
  if i.val < 2 then
    (if i.val = 0 then (endS d σ (o.1.1 + o.2.2.2), endS d σ (o.1.2 + o.2.2.1))
      else (endS d σ (o.1.1 - o.2.2.2), endS d σ (o.1.2 - o.2.2.1)))
  else if h : i.val - 2 < k - 2 then (endS d σ (o.2.1 ⟨i.val - 2, h⟩).1, endS d σ (o.2.1 ⟨i.val - 2, h⟩).2)
  else 0

/-- `selOut σ` as a linear map. -/
def selLin (d : ℕ) (σ : ℝ) (k : ℕ) : Fiv5Out d k →ₗ[ℝ] Config d k where
  toFun := selOut σ
  map_add' o o' := by
    funext i
    simp only [selOut, Pi.add_apply, Prod.fst_add, Prod.snd_add]
    split_ifs <;> simp only [Prod.mk_add_mk, ← endS_add, Prod.mk.injEq, add_zero] <;>
      constructor <;> congr 1 <;> abel
  map_smul' c o := by
    funext i
    simp only [selOut, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    split_ifs <;> simp [smul_add, smul_sub, endS_smul, endS_add, endS_sub, Prod.smul_mk]

theorem selLin_apply (σ : ℝ) {k : ℕ} (o : Fiv5Out d k) : selLin d σ k o = selOut σ o := rfl

theorem selOut_injective (σ : ℝ) {k : ℕ} (hk : 2 ≤ k) : Function.Injective (selOut (d := d) σ (k := k)) := by
  intro o o' h
  have h0 := congrFun h ⟨0, by omega⟩
  have h1 := congrFun h ⟨1, by omega⟩
  simp only [selOut, ite_true, show (0 : ℕ) < 2 by norm_num, show (1 : ℕ) < 2 by norm_num,
    show (1 : ℕ) ≠ 0 by norm_num, ite_false, Prod.mk.injEq] at h0 h1
  obtain ⟨hx0, hv0⟩ := h0
  obtain ⟨hx1, hv1⟩ := h1
  replace hx0 := endS_injective σ hx0
  replace hv0 := endS_injective σ hv0
  replace hx1 := endS_injective σ hx1
  replace hv1 := endS_injective σ hv1
  have hcx : o.1.1 = o'.1.1 := by
    have : (2 : ℝ) • o.1.1 = (2 : ℝ) • o'.1.1 := by
      rw [two_smul, two_smul]
      calc o.1.1 + o.1.1 = (o.1.1 + o.2.2.2) + (o.1.1 - o.2.2.2) := by abel
        _ = (o'.1.1 + o'.2.2.2) + (o'.1.1 - o'.2.2.2) := by rw [hx0, hx1]
        _ = o'.1.1 + o'.1.1 := by abel
    exact smul_right_injective _ (by norm_num) this
  have hcv : o.1.2 = o'.1.2 := by
    have : (2 : ℝ) • o.1.2 = (2 : ℝ) • o'.1.2 := by
      rw [two_smul, two_smul]
      calc o.1.2 + o.1.2 = (o.1.2 + o.2.2.1) + (o.1.2 - o.2.2.1) := by abel
        _ = (o'.1.2 + o'.2.2.1) + (o'.1.2 - o'.2.2.1) := by rw [hv0, hv1]
        _ = o'.1.2 + o'.1.2 := by abel
    exact smul_right_injective _ (by norm_num) this
  have hY : o.2.2.2 = o'.2.2.2 := by
    have := hx0; rw [hcx] at this; exact add_left_cancel this
  have hY' : o.2.2.1 = o'.2.2.1 := by
    have := hv0; rw [hcv] at this; exact add_left_cancel this
  have hs : o.2.1 = o'.2.1 := by
    funext j
    have hj := congrFun h ⟨j.val + 2, by omega⟩
    simp only [selOut, show ¬ (j.val + 2 < 2) by omega, ite_false, Nat.add_sub_cancel] at hj
    simp only [j.isLt, ↓reduceDIte, Prod.mk.injEq] at hj
    exact Prod.ext (endS_injective σ hj.1) (endS_injective σ hj.2)
  exact Prod.ext (Prod.ext hcx hcv) (Prod.ext hs (Prod.ext hY' hY))

theorem finrank_fiv5Out_config (d k : ℕ) (hk : 2 ≤ k) :
    Module.finrank ℝ (Fiv5Out d k) = Module.finrank ℝ (Config d k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  simp only [Module.finrank_prod, finrank_euclideanSpace_fin,
    Fintype.card_fin, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [show m + 2 - 2 = m by omega]
  ring

/-- `selOut σ` as a linear equivalence (`k ≥ 2`). -/
def selEquiv (d : ℕ) (σ : ℝ) {k : ℕ} (hk : 2 ≤ k) : Fiv5Out d k ≃ₗ[ℝ] Config d k :=
  (selLin d σ k).linearEquivOfInjective (selOut_injective σ hk) (finrank_fiv5Out_config d k hk)

/-- The selected phases in the coordinates of `fiv5F`. -/
def selCoord (d : ℕ) (σ : ℝ) {k : ℕ} (hk : 2 ≤ k) : (Fin (2 * d * k) → ℝ) ≃L[ℝ] Config d k :=
  (fiv5OutE d k hk).trans (selEquiv d σ hk).toContinuousLinearEquiv

theorem selCoord_apply (σ : ℝ) {k : ℕ} (hk : 2 ≤ k) (x : Fin (2 * d * k) → ℝ) :
    selCoord d σ hk x = selOut σ (fiv5OutE d k hk x) := rfl

/-- A continuous linear equivalence scales Haar measure by a finite constant. -/
theorem exists_addHaar_preimage_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure] (T : E ≃L[ℝ] F) :
    ∃ c : ℝ≥0, ∀ A : Set F, μ (T ⁻¹' A) = c * ν A := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, μ.map T = c • ν :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul (μ.map T) ν⟩
  refine ⟨c, fun A => ?_⟩
  have hT : μ (T ⁻¹' A) = (μ.map T) A :=
    ((T.toHomeomorph.toMeasurableEquiv).map_apply (μ := μ) A).symm
  rw [hT, hc]
  rfl


/-- `chartK` is measurable in `w`. -/
theorem measurable_chartK (σ : ℝ) (e : Pos d) (b u₀ : ℝ) (c : Pos d) :
    Measurable (fun w : Pos d => chartK σ e b u₀ c w) := by
  unfold chartK hhFrame
  fun_prop

theorem measurable_chartC {n k : ℕ} (l : Fin n) (ρ : Fin n → Pos d × Pos d × PairParam d) (j : Fin n) :
    Measurable (fun z : Fiv5In d k => chartC l ρ z j) := by
  unfold chartC; split_ifs <;> fun_prop

theorem measurable_chartP {n k : ℕ} (ρ : Fin n → Pos d × Pos d × PairParam d) (j : Fin n) :
    Measurable (fun z : Fiv5In d k => chartP ρ z j) := by
  unfold chartP; split_ifs <;> fun_prop

theorem measurableSet_fiv5SIn {n k : ℕ} (hk : 2 ≤ k) (l : Fin n) (σ : ℝ)
    (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) {K : Set (PairParam d)}
    (hK : IsCompact K) (R δa : ℝ) : MeasurableSet (fiv5SIn hk l σ ρ pr K R δa) := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  unfold fiv5SIn
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun j => ?_) (MeasurableSet.inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_)
    (MeasurableSet.inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.const _)
    (MeasurableSet.inter (MeasurableSet.const _) (MeasurableSet.inter (MeasurableSet.const _)
    (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)))))))
  · exact (measurableSet_le ((measurable_chartC l ρ j).norm) measurable_const).inter
      (measurableSet_le ((measurable_chartP ρ j).norm) measurable_const)
  · exact measurableSet_lt measurable_const ((measurable_chartC l ρ i).sub (measurable_chartC l ρ j)).norm
  · exact measurableSet_le (by fun_prop) measurable_const
  · exact hKm.preimage ((measurable_chartK σ _ _ _ _).comp (by fun_prop))
  · exact measurableSet_lt measurable_const (by fun_prop)
  · exact measurableSet_lt measurable_const (by fun_prop)

theorem measurableSet_fiv5S {n k : ℕ} (hk : 2 ≤ k) (l : Fin n) (σ : ℝ)
    (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) {K : Set (PairParam d)}
    (hK : IsCompact K) (R δa : ℝ) : MeasurableSet (fiv5S hk l σ ρ pr K R δa) :=
  (measurableSet_fiv5SIn hk l σ ρ pr hK R δa).preimage (fiv5InE d k hk).continuous.measurable

/-- The restricted set is bounded (`k ≤ n`, `l` unobserved): centres/boosts by `R`, `w` through `K`. -/
theorem norm_le_of_mem_fiv5SIn {n k : ℕ} (hk : 2 ≤ k) {l : Fin n} (hl : k - 1 ≤ l.val) {σ : ℝ}
    {ρ : Fin n → Pos d × Pos d × PairParam d} {pr : ℝ × ℝ × Pos d} {K : Set (PairParam d)} {R δa RK : ℝ}
    (hRK : ∀ κ ∈ K, ‖κ‖ ≤ RK) {z : Fiv5In d k} (hz : z ∈ fiv5SIn hk l σ ρ pr K R δa) :
    ‖z‖ ≤ max R RK := by
  obtain ⟨hb, -, -, -, -, -, hKz, -, -⟩ := hz
  have hw : ‖z.2.1‖ ≤ RK := by
    have h1 := hRK _ hKz
    have h2 : ‖(chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1).1‖ ≤
        ‖chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1‖ := norm_fst_le _
    simp only [chartK, Real.norm_eq_abs, abs_norm] at h2
    exact h2.trans h1
  have hl' : ‖z.2.2‖ ≤ R := by
    have := (hb l).1
    simp only [chartC, show ¬ (l.val < k - 1) by omega, ↓reduceDIte, ↓reduceIte] at this
    exact this
  refine (Prod.norm_def _).le.trans (max_le ?_ ((Prod.norm_def _).le.trans (max_le ?_ ?_)))
  · refine (pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg _) hl' |>.trans (le_max_left _ _))).2
      fun i => ?_
    have hi := hb ⟨i.val, by omega⟩
    simp only [chartC, chartP, show i.val < k - 1 from i.isLt, ↓reduceDIte] at hi
    exact ((Prod.norm_def _).le.trans (max_le hi.1 hi.2)).trans (le_max_left _ _)
  · exact hw.trans (le_max_right _ _)
  · exact hl'.trans (le_max_left _ _)

end KineticRiesz.Impl.LaneD.Fiv5
