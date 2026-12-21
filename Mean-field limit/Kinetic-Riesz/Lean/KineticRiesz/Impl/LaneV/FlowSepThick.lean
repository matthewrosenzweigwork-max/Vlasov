module

public import KineticRiesz.Impl.LaneV.FlowSepChart
public import KineticRiesz.Impl.LaneV.FlowSepFrame
public import KineticRiesz.Impl.LaneG.FailFiv5VarExport

/-!
# [FLOW-CD] node V3b: the `N^-4`-thickening of `fiv5S` lies in the enlarged set (lane V)

* `exists_Kprime`: a compact `K' ⊆` pair domain containing every unit-orthogonal parameter within `ε₀` of `K`.
* `thick_sub_SE`: eventually in `n`, every point of `thickening ((2n)^-4) (fiv5S … K R δa)` is mapped by `fiv5InE` into
  `fiv5SE … K' (R + 1)` (separation `> 8B - 2δ ≥ 6B`, the cap and `w ≠ 0` survive, `chartK` moves by
  `≤ (1 + 18/p₁) δ ≤ ε₀`), where `δ = ‖fiv5InE‖ (2n)^-4`.
Author V.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneV

open Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG
open KineticRiesz.Impl.LaneG.FailEnt

variable {d : ℕ}

/-- The enlarged compact parameter set. -/
theorem exists_Kprime {K : Set (PairParam d)} (hK : IsCompact K) (hdom : ∀ κ ∈ K, IsPairParamDomain 0 κ) :
    ∃ K' : Set (PairParam d), IsCompact K' ∧ (∀ κ ∈ K', IsPairParamDomain 0 κ) ∧ K ⊆ K' ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ p₁ : ℝ, 0 < p₁ ∧ (∀ κ ∈ K, p₁ ≤ κ.1) ∧
        ∀ κ ∈ K, ∀ κ' : PairParam d, ‖κ' - κ‖ ≤ ε₀ → ‖κ'.2.2.1‖ = 1 → ‖κ'.2.2.2.1‖ = 1 →
          inner ℝ κ'.2.2.1 κ'.2.2.2.1 = 0 → κ' ∈ K' := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, isCompact_empty, by simp, by simp, 1, one_pos, 1, one_pos, by simp, by simp⟩
  obtain ⟨k₁, hk₁K, hk₁⟩ := hK.exists_isMinOn hne (continuous_fst.continuousOn (s := K))
  obtain ⟨k₂, hk₂K, hk₂⟩ := hK.exists_isMinOn hne ((continuous_fst.comp continuous_snd).continuousOn (s := K))
  have hp₁ : 0 < k₁.1 := (hdom k₁ hk₁K).1
  have hb₁ : 0 < k₂.2.1 := (hdom k₂ hk₂K).2.2.1 rfl
  set ε₀ := min k₁.1 k₂.2.1 / 2 with hε₀
  have hε₀p : 0 < ε₀ := by positivity
  have hε₀1 : ε₀ < k₁.1 := by have := min_le_left k₁.1 k₂.2.1; rw [hε₀]; linarith
  have hε₀2 : ε₀ < k₂.2.1 := by have := min_le_right k₁.1 k₂.2.1; rw [hε₀]; linarith
  set S : Set (PairParam d) := {κ | ‖κ.2.2.1‖ = 1 ∧ ‖κ.2.2.2.1‖ = 1 ∧ inner ℝ κ.2.2.1 κ.2.2.2.1 = 0} with hS
  have hSc : IsClosed S := by
    refine IsClosed.inter (isClosed_eq (by fun_prop) continuous_const)
      (IsClosed.inter (isClosed_eq (by fun_prop) continuous_const) (isClosed_eq ?_ continuous_const))
    exact Continuous.inner (by fun_prop) (by fun_prop)
  have hcth := hK.cthickening_eq_biUnion_closedBall hε₀p.le
  refine ⟨Metric.cthickening ε₀ K ∩ S, (hK.cthickening).inter_right hSc, ?_, ?_, ε₀, hε₀p, k₁.1, hp₁,
    fun κ hκ => hk₁ hκ, ?_⟩
  · rintro κ' ⟨hκ', hS'⟩
    rw [hcth] at hκ'
    simp only [mem_iUnion, Metric.mem_closedBall, dist_eq_norm] at hκ'
    obtain ⟨κ, hκK, hd⟩ := hκ'
    have h1 : ‖κ'.1 - κ.1‖ ≤ ε₀ := (norm_fst_le (κ' - κ)).trans hd
    have h2 : ‖κ'.2.1 - κ.2.1‖ ≤ ε₀ := ((norm_fst_le (κ' - κ).2).trans (norm_snd_le (κ' - κ))).trans hd
    rw [Real.norm_eq_abs] at h1 h2
    have hκ1 : k₁.1 ≤ κ.1 := hk₁ hκK
    have hκ2 : k₂.2.1 ≤ κ.2.1 := hk₂ hκK
    refine ⟨by linarith [neg_abs_le (κ'.1 - κ.1)], fun h => absurd h (lt_irrefl 0), fun _ => by
      linarith [neg_abs_le (κ'.2.1 - κ.2.1)], hS'.1, hS'.2.1, hS'.2.2⟩
  · intro κ hκ
    exact ⟨Metric.self_subset_cthickening K hκ, (hdom κ hκ).2.2.2⟩
  · intro κ hκ κ' hd hA hB hAB
    refine ⟨?_, hA, hB, hAB⟩
    rw [hcth]
    simp only [mem_iUnion, Metric.mem_closedBall, dist_eq_norm]
    exact ⟨κ, hκ, hd⟩

theorem chartP_sub_le {n k : ℕ} (ρ : Fin n → Pos d × Pos d × PairParam d) (z z' : Fiv5In d k) (j : Fin n) :
    ‖chartP ρ z' j - chartP ρ z j‖ ≤ ‖z' - z‖ := by
  unfold chartP
  split_ifs with h
  · calc ‖(z'.1 ⟨j.val, h⟩).2 - (z.1 ⟨j.val, h⟩).2‖ = ‖((z' - z).1 ⟨j.val, h⟩).2‖ := by simp
      _ ≤ ‖(z' - z).1 ⟨j.val, h⟩‖ := norm_snd_le _
      _ ≤ ‖(z' - z).1‖ := norm_le_pi_norm _ _
      _ ≤ ‖z' - z‖ := norm_fst_le _
  · simp

theorem chartC_sub_le {n k : ℕ} (l : Fin n) (ρ : Fin n → Pos d × Pos d × PairParam d) (z z' : Fiv5In d k)
    (j : Fin n) : ‖chartC l ρ z' j - chartC l ρ z j‖ ≤ ‖z' - z‖ := by
  unfold chartC
  split_ifs with h h'
  · calc ‖(z'.1 ⟨j.val, h⟩).1 - (z.1 ⟨j.val, h⟩).1‖ = ‖((z' - z).1 ⟨j.val, h⟩).1‖ := by simp
      _ ≤ ‖(z' - z).1 ⟨j.val, h⟩‖ := norm_fst_le _
      _ ≤ ‖(z' - z).1‖ := norm_le_pi_norm _ _
      _ ≤ ‖z' - z‖ := norm_fst_le _
  · calc ‖z'.2.2 - z.2.2‖ = ‖(z' - z).2.2‖ := by simp
      _ ≤ ‖(z' - z).2‖ := norm_snd_le _
      _ ≤ ‖z' - z‖ := norm_snd_le _
  · simp

theorem w_sub_le {k : ℕ} (z z' : Fiv5In d k) : ‖z'.2.1 - z.2.1‖ ≤ ‖z' - z‖ :=
  calc ‖z'.2.1 - z.2.1‖ = ‖(z' - z).2.1‖ := by simp
    _ ≤ ‖(z' - z).2‖ := norm_fst_le _
    _ ≤ ‖z' - z‖ := norm_snd_le _

/-- The radius `δ = M (2n)^-4` is eventually below `sepB 3 (2n)` and below `1/C₁`. -/
theorem eventually_delta_le {M C₁ : ℝ} (hM : 0 ≤ M) (hC₁ : 1 ≤ C₁) :
    ∀ᶠ n : ℕ in atTop, M * (((2 * n : ℕ) : ℝ)) ^ (-(4 : ℝ)) ≤ sepB 3 (2 * n) ∧
      M * (((2 * n : ℕ) : ℝ)) ^ (-(4 : ℝ)) ≤ 1 / C₁ := by
  filter_upwards [eventually_ge_atTop (⌈M * C₁⌉₊ + 1)] with n hn
  set X : ℝ := ((2 * n : ℕ) : ℝ) with hX
  have hC₀ : 0 < C₁ := by linarith
  have hMC : M * C₁ ≤ X := by
    have h1 := Nat.le_ceil (M * C₁)
    have h2 : (⌈M * C₁⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn
    rw [hX]; push_cast; linarith
  have hX1 : 1 ≤ X := by
    have : (1 : ℝ) ≤ n := by
      have : 1 ≤ n := by omega
      exact_mod_cast this
    rw [hX]; push_cast; linarith
  have hX0 : 0 < X := by linarith
  have hX3 : X ^ (-(3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by norm_num)
  have hX3p : 0 ≤ X ^ (-(3 : ℝ)) := by positivity
  have hsplit : X ^ (-(4 : ℝ)) = X ^ (-(3 : ℝ)) * X⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hX0]; norm_num
  have hMX : M * X⁻¹ ≤ 1 / C₁ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hX0 hC₀]; linarith
  have hMX1 : 1 / C₁ ≤ 1 := by rw [div_le_one hC₀]; exact hC₁
  have hMX0 : 0 ≤ M * X⁻¹ := by positivity
  have hδ : M * X ^ (-(4 : ℝ)) = M * X⁻¹ * X ^ (-(3 : ℝ)) := by rw [hsplit]; ring
  rw [hδ]
  constructor
  · show M * X⁻¹ * X ^ (-(3 : ℝ)) ≤ X ^ (-(3 : ℝ))
    nlinarith
  · nlinarith

/-- **The thickening lies in the enlarged set** (eventually in `n`). -/
theorem thick_sub_SE (hd : 2 ≤ d) {k : ℕ} (hk : 2 ≤ k) {K K' : Set (PairParam d)}
    (hKdom : ∀ κ ∈ K, IsPairParamDomain 0 κ) (hKK' : K ⊆ K') {ε₀ p₁ : ℝ} (hε₀ : 0 < ε₀) (hp₁ : 0 < p₁)
    (hp : ∀ κ ∈ K, p₁ ≤ κ.1)
    (hK' : ∀ κ ∈ K, ∀ κ' : PairParam d, ‖κ' - κ‖ ≤ ε₀ → ‖κ'.2.2.1‖ = 1 → ‖κ'.2.2.2.1‖ = 1 →
      inner ℝ κ'.2.2.1 κ'.2.2.2.1 = 0 → κ' ∈ K') (R δa : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (l : Fin n) (σ : ℝ), (σ = 1 ∨ σ = -1) →
      ∀ (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d),
      ∀ x ∈ Metric.thickening ((((2 * n : ℕ) : ℝ)) ^ (-(4 : ℝ))) (fiv5S hk l σ ρ pr K R δa),
        fiv5InE d k hk x ∈ fiv5SE l σ ρ pr K' (R + 1) := by
  set M := ‖(fiv5InE d k hk : (Fin (2 * d * k) → ℝ) →L[ℝ] Fiv5In d k)‖ with hMdef
  set C₁ := max 1 (max (8 / p₁) ((1 + 18 / p₁) / ε₀)) with hC₁
  have hC₁1 : 1 ≤ C₁ := le_max_left _ _
  have hC₀ : 0 < C₁ := by linarith
  filter_upwards [eventually_delta_le (M := M) (norm_nonneg _) hC₁1] with n hn
  intro l σ hσ ρ pr x hx
  obtain ⟨hδB, hδC⟩ := hn
  set δ := M * (((2 * n : ℕ) : ℝ)) ^ (-(4 : ℝ)) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := hδC.trans (by rw [div_le_one hC₀]; exact hC₁1)
  have hδp : δ ≤ p₁ / 8 := by
    refine hδC.trans ?_
    rw [div_le_div_iff₀ hC₀ (by norm_num)]
    have : 8 / p₁ ≤ C₁ := (le_max_left _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hp₁] at this; linarith
  have hδe : (1 + 18 / p₁) * δ ≤ ε₀ := by
    have h1 : (1 + 18 / p₁) / ε₀ ≤ C₁ := (le_max_right _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hε₀] at h1
    have h2 : δ * C₁ ≤ 1 := by rw [le_div_iff₀ hC₀] at hδC; linarith
    have h3 : 0 ≤ 1 + 18 / p₁ := by positivity
    nlinarith
  rw [Metric.mem_thickening_iff] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  set z := fiv5InE d k hk y with hz
  set z' := fiv5InE d k hk x with hz'
  have hzz : ‖z' - z‖ ≤ δ := by
    rw [hz, hz', ← map_sub]
    refine ((fiv5InE d k hk : (Fin (2 * d * k) → ℝ) →L[ℝ] Fiv5In d k).le_opNorm (x - y)).trans ?_
    rw [hδ, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left hxy.le (norm_nonneg _)
  have hS : z ∈ fiv5SIn hk l σ ρ pr K R δa := hy
  obtain ⟨hbd, hsep, hρK, hc1, hce, hcap, hκ, -, -⟩ := hS
  have he := norm_capRef hd σ
  have hb : 0 < pr.1 := (hKdom _ hκ).2.2.1 rfl
  have hwp : p₁ ≤ ‖z.2.1‖ := hp _ hκ
  have hw0 : z.2.1 ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hp₁ hwp)
  have hww := (w_sub_le z z').trans hzz
  have hw'p : p₁ / 2 ≤ ‖z'.2.1‖ := by
    have := norm_sub_norm_le z.2.1 (z.2.1 - z'.2.1)
    rw [sub_sub_cancel, norm_sub_rev] at this
    linarith
  have hw'0 : z'.2.1 ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by linarith) hw'p)
  have hnn := v_normalize_sub_le z'.2.1 z.2.1 hw0
  have hnn' : ‖‖z'.2.1‖⁻¹ • z'.2.1 - ‖z.2.1‖⁻¹ • z.2.1‖ ≤ 1 / 4 := by
    refine hnn.trans ?_
    rw [div_le_iff₀ (lt_of_lt_of_le hp₁ hwp)]
    nlinarith
  have hne' : ‖z'.2.1‖⁻¹ • z'.2.1 + capRef d σ ≠ 0 := by
    intro h0
    have h1 : ‖z'.2.1‖⁻¹ • z'.2.1 - capRef d σ = (-2 : ℝ) • capRef d σ := by
      rw [eq_neg_of_add_eq_zero_left h0]; module
    have h2 := norm_sub_le (‖z'.2.1‖⁻¹ • z'.2.1 - ‖z.2.1‖⁻¹ • z.2.1) (capRef d σ - ‖z.2.1‖⁻¹ • z.2.1)
    rw [show ‖z'.2.1‖⁻¹ • z'.2.1 - ‖z.2.1‖⁻¹ • z.2.1 - (capRef d σ - ‖z.2.1‖⁻¹ • z.2.1) =
      ‖z'.2.1‖⁻¹ • z'.2.1 - capRef d σ by abel, h1, norm_smul, he] at h2
    rw [norm_sub_rev (capRef d σ)] at h2
    norm_num at h2
    linarith
  have hm : 1 ≤ ‖‖z.2.1‖⁻¹ • z.2.1 + capRef d σ‖ := by
    have h1 := norm_sub_norm_le ((2 : ℝ) • capRef d σ) (‖z.2.1‖⁻¹ • z.2.1 + capRef d σ)
    rw [show (2 : ℝ) • capRef d σ - (‖z.2.1‖⁻¹ • z.2.1 + capRef d σ) =
      -(‖z.2.1‖⁻¹ • z.2.1 - capRef d σ) by module, norm_neg, norm_smul, he] at h1
    norm_num at h1
    linarith
  have hσ1 : |σ| ≤ 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨fun j => ?_, fun i j hij => ?_, fun j hj => hKK' (hρK j hj), hb, hw'0, hne', ?_⟩
  · have := norm_le_norm_add_norm_sub' (chartP ρ z' j) (chartP ρ z j)
    linarith [(hbd j).2, chartP_sub_le ρ z z' j]
  · have h8 := hsep i j hij
    have hi := (chartC_sub_le l ρ z z' i).trans hzz
    have hj := (chartC_sub_le l ρ z z' j).trans hzz
    have hid : chartC l ρ z i - chartC l ρ z j = (chartC l ρ z' i - chartC l ρ z' j) -
        (chartC l ρ z' i - chartC l ρ z i) + (chartC l ρ z' j - chartC l ρ z j) := by abel
    have h3 : ‖chartC l ρ z i - chartC l ρ z j‖ ≤ ‖chartC l ρ z' i - chartC l ρ z' j‖ + δ + δ := by
      rw [hid]
      exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl hi)) hj)
    linarith
  · refine hK' _ hκ _ ?_ ?_ ?_ ?_
    · refine (v_chartK_sub_le hσ1 (capRef d σ) pr.1 pr.2.1 hc1 z'.2.1 hw0 hm).trans ?_
      have h18 : 18 / ‖z.2.1‖ ≤ 18 / p₁ := div_le_div_of_nonneg_left (by norm_num) hp₁ hwp
      calc (1 + 18 / ‖z.2.1‖) * ‖z'.2.1 - z.2.1‖ ≤ (1 + 18 / p₁) * δ := by
            gcongr
        _ ≤ ε₀ := hδe
    · exact (v_chartK_sphere hσ pr.1 pr.2.1 he hc1 hce hw'0 hne').1
    · exact (v_chartK_sphere hσ pr.1 pr.2.1 he hc1 hce hw'0 hne').2.1
    · exact (v_chartK_sphere hσ pr.1 pr.2.1 he hc1 hce hw'0 hne').2.2

end KineticRiesz.Impl.LaneV
