module

public import KineticRiesz.Impl.LaneP.LemEst.LE20Geom
public import KineticRiesz.Impl.LaneF.DyadicMeans
public import KineticRiesz.Impl.LaneA.LemEstPair
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# lem:est LE-20 (lane P, helper S3), the fixed-trajectory slice estimate (generic, no 14c/17b content)

Abstract form of the estimate `E[(1 + D(x,x')^{-a}) I_u] ≲ min(1,(b/u)^p) ρ^{p-a}` of eq:same (l.4203-4212) for one fixed
trajectory `z'`: if the set `S` of admissible moving phases lies in `K × B_{R_b}`, the transported-position map `Φ` of the
moving particle satisfies the localization `D(Φ z, Φ' z') ≤ 2b ⟹ D(x,x') ≤ ρ` on `S`, and the velocity slice
`{v : |v| ≤ Rb, D(Φ(x,v), Φ' z') ≤ 2b}` has measure `≤ C14` for every `x ∈ K`, then
`∫ 1_S 1_{D(Φ z, Φ' z') ≤ 2b} (1 + D(z.1,z'.1)^{-a}) dz ≤ C14 (A ρ^p + A' ρ^{p-a})`.
Here `C14` is the output of T's 14c-vel node (`C min(1,(b/u)^p)`), discharged in the assembly.
Proof: Tonelli (`lintegral_prod_le`, no measurability needed) in `z = (x,v)`, the slice hypothesis for the inner `v`-integral,
then `volume_gridDist_le` (F) and the localized dyadic estimate `lintegral_rpow_neg_loc_le` for the outer `x`-integral.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneP.LemEst

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

theorem continuous_gridDist_snd {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (x' : Pos d) :
    Continuous (fun x : Pos d => gridDist q hq x x') := by
  unfold gridDist planeRadius
  fun_prop

/-- Tonelli in `z = (x, v)` with a velocity slice bound (needs no measurability). -/
theorem lintegral_prod_indicator_le {d : ℕ} (g : Pos d → ℝ≥0∞) (hg : ∀ x, g x ≠ ⊤) (V : Pos d → Set (Pos d))
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (hV : ∀ x, g x ≠ 0 → volume (V x) ≤ c) :
    ∫⁻ z : Phase d, g z.1 * (V z.1).indicator 1 z.2 ≤ (∫⁻ x, g x) * c := by
  rw [Measure.volume_eq_prod]
  refine (lintegral_prod_le (fun z : Phase d => g z.1 * (V z.1).indicator 1 z.2)).trans ?_
  rw [← lintegral_mul_const' _ _ hc]
  refine lintegral_mono fun x => ?_
  rw [lintegral_const_mul' _ _ (hg x)]
  by_cases hx : g x = 0
  · simp [hx]
  · exact mul_le_mul' le_rfl ((lintegral_indicator_one_le _).trans (hV x hx))

theorem volume_gridDist_le_rpow {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) {Rr r : ℝ} (hRr : 0 ≤ Rr) (x' : Pos d)
    (hx'r : ∀ l, planeRadius q hq l x' ≤ Rr) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    volume {x : Pos d | gridDist q hq x x' ≤ r} ≤
      ENNReal.ofReal ((4 * Real.pi * (Rr + 1)) ^ q * 2 ^ (d - 2 * q) * r ^ (((d - q : ℕ) : ℝ))) := by
  have h := volume_gridDist_le q hq x' hRr hx'r hr hr1
  have hset : {x : Pos d | gridDist q hq x x' ≤ r} = {y : Pos d | gridDist q hq x' y ≤ r} := by
    ext x; simp only [mem_ofPred_eq]; rw [KineticRiesz.Impl.LaneA.LemEst.gridDist_comm q hq x x']
  rw [hset, Real.rpow_natCast]
  exact h

theorem lintegral_ofReal_one_add {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : Set X) (f : X → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∫⁻ x in S, ENNReal.ofReal (1 + f x) ∂μ = μ S + ∫⁻ x in S, ENNReal.ofReal (f x) ∂μ := by
  have h : ∀ x, ENNReal.ofReal (1 + f x) = 1 + ENNReal.ofReal (f x) := fun x => by
    rw [ENNReal.ofReal_add zero_le_one (hf x), ENNReal.ofReal_one]
  simp_rw [h]
  rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ, one_mul]

/-- The outer `x`-integral: `∫_{D(x,x') ≤ ρ} (1 + D^{-a}) dx ≲ ρ^p + ρ^{p-a}`. -/
theorem slice_outer {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) {a ρ Rr : ℝ} (ha0 : 0 ≤ a)
    (hap : a < ((d - q : ℕ) : ℝ)) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hRr : 0 ≤ Rr) (x' : Pos d)
    (hx'r : ∀ l, planeRadius q hq l x' ≤ Rr) :
    ∫⁻ x in {x : Pos d | gridDist q hq x x' ≤ ρ}, ENNReal.ofReal (1 + gridDist q hq x x' ^ (-a)) ≤
      ENNReal.ofReal ((4 * Real.pi * (Rr + 1)) ^ q * 2 ^ (d - 2 * q) * ρ ^ (((d - q : ℕ) : ℝ)) +
        (4 * Real.pi * (Rr + 1)) ^ q * 2 ^ (d - 2 * q) * (1 + 2 ^ a / (1 - (2 : ℝ) ^ (a - ((d - q : ℕ) : ℝ)))) *
          ρ ^ (((d - q : ℕ) : ℝ) - a)) := by
  have hA0 : 0 ≤ (4 * Real.pi * (Rr + 1)) ^ q * 2 ^ (d - 2 * q) :=
    mul_nonneg (pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (by linarith)) q)
      (pow_nonneg (by norm_num) _)
  have hDc : Continuous (fun x : Pos d => gridDist q hq x x') := continuous_gridDist_snd q hq x'
  have hvolD : ∀ r : ℝ, 0 ≤ r → r ≤ ρ → volume {x : Pos d | gridDist q hq x x' ≤ r} ≤
      ENNReal.ofReal ((4 * Real.pi * (Rr + 1)) ^ q * 2 ^ (d - 2 * q) * r ^ (((d - q : ℕ) : ℝ))) :=
    fun r hr hrρ => volume_gridDist_le_rpow q hq hRr x' hx'r hr (hrρ.trans hρ1)
  have hmain := lintegral_rpow_neg_loc_le volume hDc.measurable (fun x => gridDist_nonneg q hq x x') hA0 ha0 hap
    hρ hvolD
  have hθ0 : 0 ≤ 1 - (2 : ℝ) ^ (a - ((d - q : ℕ) : ℝ)) := by
    have := Real.rpow_lt_one_of_one_lt_of_neg (one_lt_two : (1 : ℝ) < 2)
      (show a - ((d - q : ℕ) : ℝ) < 0 by linarith)
    linarith
  have hu : 0 ≤ (4 * Real.pi * (Rr + 1)) ^ q * 2 ^ (d - 2 * q) * ρ ^ (((d - q : ℕ) : ℝ)) :=
    mul_nonneg hA0 (Real.rpow_nonneg hρ.le _)
  have hv : 0 ≤ (4 * Real.pi * (Rr + 1)) ^ q * 2 ^ (d - 2 * q) *
      (1 + 2 ^ a / (1 - (2 : ℝ) ^ (a - ((d - q : ℕ) : ℝ)))) * ρ ^ (((d - q : ℕ) : ℝ) - a) :=
    mul_nonneg (mul_nonneg hA0 (add_nonneg zero_le_one (div_nonneg (Real.rpow_nonneg (by norm_num) _) hθ0)))
      (Real.rpow_nonneg hρ.le _)
  rw [lintegral_ofReal_one_add volume _ (fun x => gridDist q hq x x' ^ (-a))
    (fun x => Real.rpow_nonneg (gridDist_nonneg q hq x x') _), ENNReal.ofReal_add hu hv]
  exact add_le_add (hvolD ρ hρ.le le_rfl) hmain

theorem slice_core {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (S : Set (Phase d)) (K : Set (Pos d)) (Rb : ℝ)
    (hS : ∀ z ∈ S, z.1 ∈ K ∧ ‖z.2‖ ≤ Rb) (Φ Φ' : Phase d → Pos d) {a b ρ Rr C14 : ℝ} (ha0 : 0 ≤ a)
    (hap : a < ((d - q : ℕ) : ℝ)) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hC14 : 0 ≤ C14) (hRr : 0 ≤ Rr)
    (z' : Phase d) (hz'r : ∀ l, planeRadius q hq l z'.1 ≤ Rr)
    (hloc : ∀ z ∈ S, gridDist q hq (Φ z) (Φ' z') ≤ 2 * b → gridDist q hq z.1 z'.1 ≤ ρ)
    (hvel : ∀ x ∈ K, volume {v : Pos d | ‖v‖ ≤ Rb ∧ gridDist q hq (Φ (x, v)) (Φ' z') ≤ 2 * b} ≤
      ENNReal.ofReal C14) :
    ∫⁻ z : Phase d, {z : Phase d | z ∈ S ∧ gridDist q hq (Φ z) (Φ' z') ≤ 2 * b}.indicator
        (fun z => ENNReal.ofReal (1 + gridDist q hq z.1 z'.1 ^ (-a))) z ≤
      ENNReal.ofReal (C14 * ((4 * Real.pi * (Rr + 1)) ^ q * 2 ^ (d - 2 * q) * ρ ^ (((d - q : ℕ) : ℝ)) +
        (4 * Real.pi * (Rr + 1)) ^ q * 2 ^ (d - 2 * q) * (1 + 2 ^ a / (1 - (2 : ℝ) ^ (a - ((d - q : ℕ) : ℝ)))) *
          ρ ^ (((d - q : ℕ) : ℝ) - a))) := by
  have hDm : MeasurableSet {x : Pos d | gridDist q hq x z'.1 ≤ ρ} :=
    measurableSet_le (continuous_gridDist_snd q hq z'.1).measurable measurable_const
  have hgtop : ∀ x : Pos d, ({x : Pos d | gridDist q hq x z'.1 ≤ ρ} ∩ K).indicator
      (fun x => ENNReal.ofReal (1 + gridDist q hq x z'.1 ^ (-a))) x ≠ ⊤ := fun x => by
    simp only [Set.indicator]; split_ifs
    · exact ENNReal.ofReal_ne_top
    · exact ENNReal.zero_ne_top
  have hdom : ∀ z : Phase d, {z : Phase d | z ∈ S ∧ gridDist q hq (Φ z) (Φ' z') ≤ 2 * b}.indicator
      (fun z => ENNReal.ofReal (1 + gridDist q hq z.1 z'.1 ^ (-a))) z ≤
      ({x : Pos d | gridDist q hq x z'.1 ≤ ρ} ∩ K).indicator
        (fun x => ENNReal.ofReal (1 + gridDist q hq x z'.1 ^ (-a))) z.1 *
      {v : Pos d | ‖v‖ ≤ Rb ∧ gridDist q hq (Φ (z.1, v)) (Φ' z') ≤ 2 * b}.indicator 1 z.2 := by
    intro z
    by_cases hz : z ∈ {z : Phase d | z ∈ S ∧ gridDist q hq (Φ z) (Φ' z') ≤ 2 * b}
    · rw [Set.indicator_of_mem hz]
      obtain ⟨hzS, hzI⟩ := hz
      obtain ⟨hzK, hzR⟩ := hS z hzS
      have h1 : z.1 ∈ {x : Pos d | gridDist q hq x z'.1 ≤ ρ} ∩ K := ⟨hloc z hzS hzI, hzK⟩
      have h2 : z.2 ∈ {v : Pos d | ‖v‖ ≤ Rb ∧ gridDist q hq (Φ (z.1, v)) (Φ' z') ≤ 2 * b} := ⟨hzR, hzI⟩
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem hz]; exact bot_le
  refine (lintegral_mono hdom).trans ?_
  refine (lintegral_prod_indicator_le _ hgtop
    (fun x => {v : Pos d | ‖v‖ ≤ Rb ∧ gridDist q hq (Φ (x, v)) (Φ' z') ≤ 2 * b})
    (c := ENNReal.ofReal C14) ENNReal.ofReal_ne_top fun x hx => ?_).trans ?_
  · have hxK : x ∈ K := by
      by_contra hK
      exact hx (by rw [Set.indicator_of_notMem (fun h => hK h.2)])
    exact hvel x hxK
  · have h1 : ∫⁻ x : Pos d, ({x : Pos d | gridDist q hq x z'.1 ≤ ρ} ∩ K).indicator
        (fun x => ENNReal.ofReal (1 + gridDist q hq x z'.1 ^ (-a))) x ≤
        ∫⁻ x in {x : Pos d | gridDist q hq x z'.1 ≤ ρ}, ENNReal.ofReal (1 + gridDist q hq x z'.1 ^ (-a)) := by
      rw [← lintegral_indicator hDm]
      exact lintegral_mono fun x =>
        Set.indicator_le_indicator_of_subset inter_subset_left (fun _ => bot_le) x
    have h2 := slice_outer q hq ha0 hap hρ hρ1 hRr z'.1 hz'r
    rw [mul_comm C14, ENNReal.ofReal_mul' hC14]
    exact mul_le_mul' (h1.trans h2) le_rfl

end KineticRiesz.Impl.LaneP.LemEst
