module

public import KineticRiesz.Impl.LaneF.EstBasic
public import KineticRiesz.Frozen.LaneF.AngMom

/-!
# lem:est LE-3 (part b): away from the axes, given conserved angular momenta (l.3970-3973)

"Each `ℓ_j` is conserved, while speeds remain bounded." With `|ℓ_j(x,v)| ≤ r_j(x) |v|`, the bounded image of the compact
set `[0,T_*] × supp f₀` under a continuous flow, and the compact set `closure {h > 0} ⊆ {∀ j, ℓ_j ≠ 0}` of eq:bump
(BumpWith), conservation of every `ℓ_j` along the flow on `supp f₀` gives `‖x‖ ≤ R` and `r_j(x) ≥ δ > 0` for all
positions `x = (Φ_t z).1`, `z ∈ supp f₀`, `t ∈ [0,T_*]`. This is the `hbd` input of F's LE-5 `exists_compCutoff_of`.

Conservation itself (`hcons`) is LE-3 part a, and is still to be proved. This file is a helper on the lem:est path. It is
not conditional on another lane's result, because `hcons` is discharged inside lem:est by LE-3a.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneA.LemEst

open MeasureTheory Set
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

theorem sq_add_sq_le_norm_sq {d : ℕ} (v : Pos d) {i k : Fin d} (hik : i ≠ k) :
    v.ofLp i ^ 2 + v.ofLp k ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun c => ‖v.ofLp c‖ ^ 2)
    (Finset.subset_univ ({i, k} : Finset (Fin d))) (fun _ _ _ => by positivity)
  rw [Finset.sum_pair hik] at h
  simpa only [Real.norm_eq_abs, sq_abs] using h

/-- `|ℓ_j(x,v)| ≤ r_j(x) ‖v‖`. -/
theorem abs_angMom_le {d q : ℕ} (hq : 2 * q ≤ d) (j : Fin q) (z : Phase d) :
    |angMom q hq j z| ≤ planeRadius q hq j z.1 * ‖z.2‖ := by
  set a := z.1.ofLp ⟨2 * j.val, by omega⟩
  set b := z.1.ofLp ⟨2 * j.val + 1, by omega⟩
  set c := z.2.ofLp ⟨2 * j.val, by omega⟩
  set e := z.2.ofLp ⟨2 * j.val + 1, by omega⟩
  have hne : (⟨2 * j.val, by omega⟩ : Fin d) ≠ ⟨2 * j.val + 1, by omega⟩ := by
    intro h; simp only [Fin.mk.injEq] at h; omega
  have hv : c ^ 2 + e ^ 2 ≤ ‖z.2‖ ^ 2 := sq_add_sq_le_norm_sq z.2 hne
  have hr : planeRadius q hq j z.1 ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ planeRadius q hq j z.1 := Real.sqrt_nonneg _
  have hl : angMom q hq j z = a * e - b * c := rfl
  rw [hl]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |> fun h => abs_le.2 h
  have : (a * e - b * c) ^ 2 ≤ (planeRadius q hq j z.1 * ‖z.2‖) ^ 2 := by
    rw [mul_pow, hr]
    nlinarith [sq_nonneg (a * c + b * e), mul_le_mul_of_nonneg_left hv (by positivity : (0 : ℝ) ≤ a ^ 2 + b ^ 2)]
  exact this

/-- On the compact set `closure {h > 0}`, each `|ℓ_j|` is bounded below by a common `m > 0`. -/
theorem exists_angMom_lower {d q : ℕ} {hq : 2 * q ≤ d} {c : ℝ} {h f₀ : Phase d → ℝ}
    (hb : BumpWith q hq c h f₀) :
    ∃ m : ℝ, 0 < m ∧ ∀ j, ∀ z ∈ closure {z | 0 < h z}, m ≤ |angMom q hq j z| := by
  have hK : IsCompact (closure {z | 0 < h z}) := hb.2.2.2.2.1
  have hax : closure {z | 0 < h z} ⊆ {z | ∀ j, angMom q hq j z ≠ 0} := hb.2.2.2.2.2.1
  have hcont : ∀ j, Continuous (fun z : Phase d => |angMom q hq j z|) := by
    intro j
    have h1 : ∀ i : Fin d, Continuous (fun z : Phase d => (z.1.ofLp i : ℝ)) := fun i =>
      ((EuclideanSpace.proj i : Pos d →L[ℝ] ℝ).continuous).comp continuous_fst
    have h2 : ∀ i : Fin d, Continuous (fun z : Phase d => (z.2.ofLp i : ℝ)) := fun i =>
      ((EuclideanSpace.proj i : Pos d →L[ℝ] ℝ).continuous).comp continuous_snd
    have hA : Continuous (fun z : Phase d => (z.1.ofLp ⟨2 * j.val, by omega⟩ : ℝ) *
        (z.2.ofLp ⟨2 * j.val + 1, by omega⟩ : ℝ)) := (h1 _).mul (h2 _)
    have hB : Continuous (fun z : Phase d => (z.1.ofLp ⟨2 * j.val + 1, by omega⟩ : ℝ) *
        (z.2.ofLp ⟨2 * j.val, by omega⟩ : ℝ)) := (h1 _).mul (h2 _)
    have hAB : Continuous (fun z : Phase d => (z.1.ofLp ⟨2 * j.val, by omega⟩ : ℝ) *
        (z.2.ofLp ⟨2 * j.val + 1, by omega⟩ : ℝ) - (z.1.ofLp ⟨2 * j.val + 1, by omega⟩ : ℝ) *
        (z.2.ofLp ⟨2 * j.val, by omega⟩ : ℝ)) := Continuous.sub (G := ℝ) hA hB
    exact hAB.abs
  have hj : ∀ j, ∃ m : ℝ, 0 < m ∧ ∀ z ∈ closure {z | 0 < h z}, m ≤ |angMom q hq j z| := by
    intro j
    rcases (closure {z | 0 < h z}).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun z hz => by simp [he] at hz⟩
    obtain ⟨z0, hz0, hmin⟩ := hK.exists_isMinOn hne (hcont j).continuousOn
    exact ⟨|angMom q hq j z0|, abs_pos.2 (hax hz0 j), fun z hz => hmin hz⟩
  choose m hm0 hm using hj
  have hS0 : 0 ≤ ∑ j, (m j)⁻¹ := Finset.sum_nonneg (fun j _ => (inv_pos.2 (hm0 j)).le)
  refine ⟨(1 + ∑ j, (m j)⁻¹)⁻¹, inv_pos.2 (by linarith), fun j z hz => ?_⟩
  have hsum : (m j)⁻¹ ≤ 1 + ∑ j, (m j)⁻¹ := by
    have := Finset.single_le_sum (f := fun j => (m j)⁻¹) (fun j _ => (inv_pos.2 (hm0 j)).le)
      (Finset.mem_univ j)
    linarith
  calc (1 + ∑ j, (m j)⁻¹)⁻¹ ≤ ((m j)⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 (hm0 j)) hsum
    _ = m j := inv_inv _
    _ ≤ _ := hm j z hz

/-- **LE-3b.** Conserved angular momenta along a continuous flow on `supp f₀` (bump data) keep the positions bounded and
away from the axes on `[0,T_*]`; this is the `hbd` input of `exists_compCutoff_of`. -/
theorem axes_of_angMom_conserved {d q : ℕ} {hq : 2 * q ≤ d} {c : ℝ} {h f₀ : Phase d → ℝ}
    (hb : BumpWith q hq c h f₀) {Φ : ℝ → Phase d → Phase d} {Tst : ℝ}
    (hΦc : ContinuousOn (Function.uncurry Φ) (Icc 0 Tst ×ˢ univ))
    (hcons : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ z ∈ tsupport f₀, ∀ j,
      angMom q hq j (Φ t z) = angMom q hq j z) :
    ∃ δ R : ℝ, 0 < δ ∧ ∀ t ∈ Icc (0 : ℝ) Tst, ∀ z ∈ tsupport f₀,
      ‖(Φ t z).1‖ ≤ R ∧ ∀ j, δ ≤ planeRadius q hq j (Φ t z).1 := by
  have hS : IsCompact (Icc (0 : ℝ) Tst ×ˢ tsupport f₀) :=
    isCompact_Icc.prod (bump_hasCompactSupport hb)
  obtain ⟨R0, hR0⟩ := hS.exists_bound_of_continuousOn
    (hΦc.mono (prod_mono subset_rfl (subset_univ _)))
  set R : ℝ := max R0 1
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨m, hm0, hm⟩ := exists_angMom_lower hb
  refine ⟨m / R, R, div_pos hm0 hR, fun t ht z hz => ?_⟩
  have hbd : ‖Φ t z‖ ≤ R := (hR0 (t, z) ⟨ht, hz⟩).trans (le_max_left _ _)
  refine ⟨(norm_fst_le _).trans hbd, fun j => ?_⟩
  have hl : m ≤ |angMom q hq j (Φ t z)| := by
    rw [hcons t ht z hz j]; exact hm j z (bump_tsupport_subset hb hz)
  have h2 := abs_angMom_le hq j (Φ t z)
  have hv : ‖(Φ t z).2‖ ≤ R := (norm_snd_le _).trans hbd
  have hr0 : 0 ≤ planeRadius q hq j (Φ t z).1 := Real.sqrt_nonneg _
  rw [div_le_iff₀ hR]
  calc m ≤ planeRadius q hq j (Φ t z).1 * ‖(Φ t z).2‖ := hl.trans h2
    _ ≤ planeRadius q hq j (Φ t z).1 * R := mul_le_mul_of_nonneg_left hv hr0

end KineticRiesz.Impl.LaneA.LemEst
