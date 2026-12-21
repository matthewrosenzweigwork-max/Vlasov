module

public import KineticRiesz.Impl.LaneA.RieszUniqLip
public import KineticRiesz.Impl.LaneA.RieszConcat
public import KineticRiesz.Frozen.LaneF.BumpWith
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# A: uniqueness for bump data and identification with a concatenated flow (R3 node N5)

* `slab_sums_lt_top`: eq:slabs is finite for a bounded, Lipschitz, boundedly supported `g`.
* `bumpWith_*`: the bump datum of eq:bump is nonnegative, `C^∞`, boundedly supported, Lipschitz, integrable.
* `rieszCharSol_eqOn_of_bump`: uniqueness of the rough class for bump data, `0 ≤ s < d - 1`.
* `rieszCharSol_eq_concat`: a given solution on `[0, Tst]` equals the concatenation of itself on `[0, T₁]`
  with any restarted solution on `[0, h]`, on `[0, T₁ + h] ⊆ [0, Tst]`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.LaneA

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

theorem slab_sums_lt_top {d : ℕ} {g : Phase d → ℝ} {R M : ℝ} {Lg : ℝ≥0}
    (hR : ∀ z, g z ≠ 0 → ‖z‖ ≤ R) (hM : ∀ z, g z ≤ M) (hL : LipschitzWith Lg g) :
    (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤ ∧
    (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
      ⨆ (_ : z ≠ z'), edist (g z) (g z') / edist z z') < ⊤ := by
  set N : ℤ := ⌈R⌉ + 1 with hN
  set S : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ => Finset.Icc (-N) N) with hS
  -- outside `S`, `g` vanishes on the slab
  have hzero : ∀ ν ∉ S, ∀ z ∈ velocitySlab ν, g z = 0 := by
    intro ν hν z hz
    by_contra hg
    have hzR := hR z hg
    rw [hS, Fintype.mem_piFinset] at hν
    push Not at hν
    obtain ⟨i, hi⟩ := hν
    rw [Finset.mem_Icc] at hi
    have hνi : (N : ℝ) + 1 ≤ |(ν i : ℝ)| := by
      have : N + 1 ≤ |ν i| := by
        have := le_abs_self (ν i)
        have := neg_abs_le (ν i)
        omega
      exact_mod_cast this
    have hzi : |z.2.ofLp i| ≤ ‖z‖ :=
      (KineticRiesz.Impl.IntFlow.abs_coord_le z.2 i).trans (norm_snd_le z)
    have hslab := hz i
    have h3 : |(ν i : ℝ)| ≤ |z.2.ofLp i| + 1 := by
      have := abs_sub_abs_le_abs_sub (ν i : ℝ) (z.2.ofLp i)
      rw [abs_sub_comm] at this
      linarith
    have hNR : R < (N : ℝ) := by
      rw [hN]; push_cast; linarith [Int.le_ceil R]
    linarith
  have hM0 : ∀ ν, (⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) ≠ ⊤ := fun ν =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup₂_le fun z _ => ENNReal.ofReal_le_ofReal (hM z))
  have hL0 : ∀ ν, (⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
      ⨆ (_ : z ≠ z'), edist (g z) (g z') / edist z z') ≠ ⊤ := by
    intro ν
    refine ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := Lg)) ?_
    refine iSup₂_le fun z _ => iSup₂_le fun z' _ => iSup_le fun hzz => ?_
    exact ENNReal.div_le_of_le_mul (hL.edist_le_mul z z')
  constructor
  · rw [tsum_eq_sum (s := S) (fun ν hν => by
      refine le_antisymm (iSup₂_le fun z hz => ?_) bot_le
      rw [hzero ν hν z hz, ENNReal.ofReal_zero])]
    exact ENNReal.sum_lt_top.2 fun ν _ => (hM0 ν).lt_top
  · rw [tsum_eq_sum (s := S) (fun ν hν => by
      refine le_antisymm (iSup₂_le fun z hz => iSup₂_le fun z' hz' => iSup_le fun _ => ?_) bot_le
      rw [hzero ν hν z hz, hzero ν hν z' hz', edist_self, ENNReal.zero_div])]
    exact ENNReal.sum_lt_top.2 fun ν _ => (hL0 ν).lt_top

section bump

variable {d : ℕ} {q : ℕ} {hq : 2 * q ≤ d} {c : ℝ} {h f₀ : Phase d → ℝ}

theorem bumpWith_eq (hb : LaneF.BumpWith q hq c h f₀) : f₀ = fun z => c * expNegInvGlue (h z) := by
  funext z
  rw [hb.2.2.1 z]
  unfold expNegInvGlue
  by_cases hz : 0 < h z
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hz),
      ite_eq_right_of_eq_false _ _ (eq_false (not_le.2 hz)), neg_div, one_div]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz),
      ite_eq_left_of_eq_true _ _ (eq_true (not_lt.1 hz)), mul_zero]

theorem bumpWith_const_nonneg (hb : LaneF.BumpWith q hq c h f₀) : 0 ≤ c := by
  by_contra hc
  push Not at hc
  have h0 : ∀ z, ENNReal.ofReal (f₀ z) = 0 := by
    intro z
    rw [bumpWith_eq hb]
    exact ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hc.le (expNegInvGlue.nonneg _))
  have := hb.2.2.2.2.2.2
  simp only [h0, lintegral_zero] at this
  exact zero_ne_one this

theorem bumpWith_nonneg (hb : LaneF.BumpWith q hq c h f₀) (z : Phase d) : 0 ≤ f₀ z := by
  rw [bumpWith_eq hb]; exact mul_nonneg (bumpWith_const_nonneg hb) (expNegInvGlue.nonneg _)

theorem bumpWith_contDiff (hb : LaneF.BumpWith q hq c h f₀) {n : ℕ∞} : ContDiff ℝ n f₀ := by
  rw [bumpWith_eq hb]
  exact contDiff_const.mul (expNegInvGlue.contDiff.comp (hb.1.of_le (by exact_mod_cast le_top)))

theorem bumpWith_support (hb : LaneF.BumpWith q hq c h f₀) :
    ∃ R, ∀ z, f₀ z ≠ 0 → ‖z‖ ≤ R := by
  obtain ⟨R, hR⟩ := hb.2.2.2.2.1.isBounded.subset_closedBall (0 : Phase d)
  refine ⟨R, fun z hz => ?_⟩
  have hpos : 0 < h z := by
    by_contra hn
    apply hz
    rw [hb.2.2.1 z, ite_eq_right_of_eq_false _ _ (eq_false hn)]
  exact mem_closedBall_zero_iff.1 (hR (subset_closure hpos))

theorem bumpWith_hasCompactSupport (hb : LaneF.BumpWith q hq c h f₀) : HasCompactSupport f₀ := by
  obtain ⟨R, hR⟩ := bumpWith_support hb
  exact HasCompactSupport.intro (isCompact_closedBall (0 : Phase d) R) (fun z hz => by
    by_contra h'
    exact hz (mem_closedBall_zero_iff.2 (hR z h')))

theorem bumpWith_integrable (hb : LaneF.BumpWith q hq c h f₀) : Integrable f₀ :=
  (bumpWith_contDiff hb (n := 0)).continuous.integrable_of_hasCompactSupport
    (bumpWith_hasCompactSupport hb)

theorem bumpWith_slab (hb : LaneF.BumpWith q hq c h f₀) :
    (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (f₀ z)) < ⊤ ∧
    (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
      ⨆ (_ : z ≠ z'), edist (f₀ z) (f₀ z') / edist z z') < ⊤ := by
  obtain ⟨R, hR⟩ := bumpWith_support hb
  have hcs := bumpWith_hasCompactSupport hb
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous (bumpWith_contDiff hb (n := 0)).continuous
  obtain ⟨Lg, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcs
    (bumpWith_contDiff hb (n := 1)) one_ne_zero
  exact slab_sums_lt_top hR (fun z => (le_abs_self _).trans (hM z)) hL

/-- Uniqueness of the rough Riesz class for bump data (eq:bump), `0 ≤ s < d - 1`. -/
theorem rieszCharSol_eqOn_of_bump (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1)
    (hb : LaneF.BumpWith q hq c h f₀) {T : ℝ} {Φ Φ' : ℝ → Phase d → Phase d}
    (hΦ : IsRieszCharSol s f₀ T Φ) (hΦ' : IsRieszCharSol s f₀ T Φ') :
    ∀ t ∈ Icc (0 : ℝ) T, Φ t = Φ' t := by
  by_cases hs2 : s ≤ (d : ℝ) - 2
  · exact rieszCharSol_eqOn_of_le hd hs0 hs2 (bumpWith_integrable hb) hΦ hΦ'
  · push Not at hs2
    obtain ⟨h1, h2⟩ := bumpWith_slab hb
    exact rieszCharSol_eqOn_of_gt hd hs0 hsd hs2 (bumpWith_integrable hb) (bumpWith_nonneg hb)
      (Filter.EventuallyEq.refl _ _) h1 h2 hΦ hΦ'

end bump

/-- Restriction of a rough Riesz characteristic solution to a shorter interval. -/
theorem rieszCharSol_mono {d : ℕ} {s : ℝ} {f₀ : Phase d → ℝ} {T T' : ℝ} {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsRieszCharSol s f₀ T Φ) (hT : T' ≤ T) : IsRieszCharSol s f₀ T' Φ := by
  have hsub : Icc (0 : ℝ) T' ⊆ Icc 0 T := Icc_subset_Icc_right hT
  obtain ⟨R, hR⟩ := hΦ.density_bound
  exact
    { flow_continuous := hΦ.flow_continuous.mono (prod_mono hsub subset_rfl)
      force_integrable := fun t ht => hΦ.force_integrable t (hsub ht)
      field_integrable := fun z t ht => hΦ.field_integrable z t (hsub ht)
      flow_eq := fun z t ht => hΦ.flow_eq z t (hsub ht)
      density_bound := ⟨R, fun t ht => hR t (hsub ht)⟩
      lip_force := fun hs => by
        obtain ⟨L, hL⟩ := hΦ.lip_force hs
        exact ⟨L, fun t ht => hL t (hsub ht)⟩ }

/-- **N5.** Identification: on `[0, T₁ + h]` the given solution equals the concatenation of itself on
`[0, T₁]` with any solution restarted at `T₁` from the time-`T₁` density. -/
theorem rieszCharSol_eq_concat {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1)
    {q : ℕ} {hq : 2 * q ≤ d} {c : ℝ} {hh f₀ f₁ : Phase d → ℝ} (hb : LaneF.BumpWith q hq c hh f₀)
    {Tst T₁ h : ℝ} {Φ Ψ : ℝ → Phase d → Phase d} (hΦ : IsRieszCharSol s f₀ Tst Φ)
    (hT₁ : 0 ≤ T₁) (hle : T₁ + h ≤ Tst)
    (hf₁ : pushDensity f₀ Φ T₁ = volume.withDensity (fun z => ENNReal.ofReal (f₁ z)))
    (hΨ : IsRieszCharSol s f₁ h Ψ) :
    ∀ t ∈ Icc (0 : ℝ) (T₁ + h), Φ t = concatFlow T₁ Φ Ψ t := by
  have hh0 : 0 ≤ h ∨ h < 0 := le_or_gt 0 h
  have hT₁le : T₁ ≤ Tst ∨ Tst < T₁ := le_or_gt T₁ Tst
  rcases hh0 with hh0 | hh0
  · have hΦ1 : IsRieszCharSol s f₀ T₁ Φ := rieszCharSol_mono hΦ (by linarith)
    exact rieszCharSol_eqOn_of_bump hd hs0 hsd hb (rieszCharSol_mono hΦ hle) (rieszCharSol_concat hT₁ hΦ1 hf₁ hΨ)
  · intro t ht
    exact (concatFlow_of_le (by linarith [ht.2])).symm

end KineticRiesz.LaneA
