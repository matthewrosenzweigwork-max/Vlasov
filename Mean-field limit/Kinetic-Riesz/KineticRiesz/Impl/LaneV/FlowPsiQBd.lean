module

public import KineticRiesz.Impl.LaneV.FlowChartQBd
public import KineticRiesz.Impl.LaneG.I1C2Crude
public import KineticRiesz.Impl.LaneG.I1C2Window

/-!
# [FLOW-CD] v2 node V6 (part b): eq:logcrude through the chart, for the pair-0 orbit (lane V)

Writing `F(q) = Psi λ N (q.1, b, q.2.1, q.2.2, u₀) t 0` (member 0), `Psi_crude` bounds `D^j F.1` by `C N² |y|` and
`D^j F.2` by `C N²` (`j ≤ 2`) at `q = chartQ σ e b c w`, uniformly over `chartK … w ∈ K'`. `chartQ_iter_bound` (part a)
bounds `D chartQ` and `D² chartQ` on the capped annulus. Faà di Bruno (`norm_iteratedFDerivWithin_comp_le`) then gives
`‖D^i (w ↦ F.1(chartQ w))‖ ≤ 2 D² C N² |y|` and `‖D^i (w ↦ F.2(chartQ w))‖ ≤ 2 D² C N²` for `i ≤ 2`.
Input for V6-c (FLOWCD_D_SPLIT_v2). Author V.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneV

open Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG KineticRiesz.Impl.LaneG.FailEnt

variable {d : ℕ}

/-- `Q = chartQ` is `C²` on its open domain and maps it into `{q.1 > 0}`. -/
theorem contDiffOn_chartQ (σ : ℝ) (e : Pos d) (b : ℝ) (c : Pos d) :
    ContDiffOn ℝ 2 (chartQ σ e b c) {w : Pos d | w ≠ 0 ∧ ‖w‖⁻¹ • w + e ≠ 0} :=
  fun _ hw => (contDiffAt_chartQ σ e b c hw.1 hw.2).contDiffWithinAt

theorem isOpen_chartQ_dom (e : Pos d) : IsOpen {w : Pos d | w ≠ 0 ∧ ‖w‖⁻¹ • w + e ≠ 0} := by
  have hc : ContinuousOn (fun w : Pos d => ‖w‖⁻¹ • w + e) {w : Pos d | w ≠ 0} := fun w hw =>
    (((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hw)).smul continuousAt_id).add
      continuousAt_const).continuousWithinAt
  exact hc.isOpen_inter_preimage (isOpen_ne_fun continuous_id continuous_const)
    (isOpen_ne_fun continuous_id continuous_const)

/-- **[V6 part b]** Uniform crude bounds for the pair-0 orbit through the chart. -/
theorem psiQ_iter_bound {lam H : ℝ} (hlam : 0 < lam) (hH : 0 < H) {K' : Set (PairParam d)} (hK' : IsCompact K')
    (hdom : ∀ κ ∈ K', IsPairParamDomain 0 κ) (e : Pos d) (he : ‖e‖ = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ σ : ℝ, |σ| ≤ 1 → ∀ (b u₀ : ℝ) (c w : Pos d), ‖c‖ ≤ 1 →
      chartK σ e b u₀ c w ∈ K' → ‖‖w‖⁻¹ • w - e‖ ≤ 3 / 4 → ∀ t : ℝ, |t| ≤ (N : ℝ) ^ (-H) → ∀ i : ℕ, i ≤ 2 →
        ‖iteratedFDeriv ℝ i (fun w' => (I1C2.Psi lam N (chartK σ e b u₀ c w') t 0).1) w‖ ≤
          C * (N : ℝ) ^ 2 * ‖(I1C2.Psi lam N (chartK σ e b u₀ c w) t 0).1‖ ∧
        ‖iteratedFDeriv ℝ i (fun w' => (I1C2.Psi lam N (chartK σ e b u₀ c w') t 0).2) w‖ ≤
          C * (N : ℝ) ^ 2 := by
  obtain ⟨p₁, hp₁, hK1⟩ := I1C2.compact_p_lower hK' hdom
  obtain ⟨p₂, b₁, b₂, U, -, -, -, hK2⟩ := I1C2.compact_param_bounds hK' hdom
  obtain ⟨D, hD1, hD⟩ := chartQ_iter_bound e he hp₁ (p₂ := p₂)
  obtain ⟨Cc, hCc⟩ := I1C2.Psi_crude hlam hH hK' hdom
  set C := 2 * D ^ 2 * max Cc 0 with hC
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [hCc] with N hN
  intro σ hσ b u₀ c w hc hκ hcap t ht i hi
  set κ := chartK σ e b u₀ c w with hκdef
  have hb : 0 < b := (hdom κ hκ).2.2.1 rfl
  have hw1 : p₁ ≤ ‖w‖ := hK1 κ hκ
  have hw2 : ‖w‖ ≤ p₂ := (hK2 κ hκ).1
  have hwp : 0 < ‖w‖ := hp₁.trans_le hw1
  have hne : ‖w‖⁻¹ • w + e ≠ 0 := by
    intro h0
    have : ‖w‖⁻¹ • w - e = (-2 : ℝ) • e := by rw [eq_neg_of_add_eq_zero_left h0]; module
    rw [this, norm_smul, he] at hcap
    norm_num at hcap
  set s := {w : Pos d | w ≠ 0 ∧ ‖w‖⁻¹ • w + e ≠ 0} with hs
  have hso := isOpen_chartQ_dom e
  have hws : w ∈ s := ⟨norm_pos_iff.1 hwp, hne⟩
  set T := {q : ℝ × Pos d × Pos d | 0 < q.1} with hT
  have hTo : IsOpen T := isOpen_lt continuous_const continuous_fst
  have hP := I1C2.contDiffOn_Psi (d := d) lam N hb u₀ t
  have hmaps : MapsTo (chartQ σ e b c) s T := fun w' hw' => norm_pos_iff.2 hw'.1
  have hQT : chartQ σ e b c w ∈ T := hmaps hws
  have hDQ : ∀ j : ℕ, 1 ≤ j → j ≤ i → ‖iteratedFDerivWithin ℝ j (chartQ σ e b c) s w‖ ≤ D ^ j := by
    intro j hj1 hj2
    rw [iteratedFDerivWithin_of_isOpen j hso hws]
    exact hD σ hσ b c hc w hw1 hw2 hcap j hj1 (hj2.trans hi)
  have hfac : (i.factorial : ℝ) ≤ 2 := by interval_cases i <;> norm_num
  have hDi : D ^ i ≤ D ^ 2 := pow_le_pow_right₀ hD1 hi
  have hCm : Cc ≤ max Cc 0 := le_max_left _ _
  have hCm0 : 0 ≤ max Cc 0 := le_max_right _ _
  constructor
  · have hg : ContDiffOn ℝ 2 (fun q : ℝ × Pos d × Pos d => (I1C2.Psi lam N (q.1, b, q.2.1, q.2.2, u₀) t 0).1) T :=
      contDiff_fst.comp_contDiffOn hP
    set Y := ‖(I1C2.Psi lam N κ t 0).1‖ with hY
    have hY0 : 0 ≤ Y := norm_nonneg _
    have hFdB := norm_iteratedFDerivWithin_comp_le (n := i) (N := 2) hg (contDiffOn_chartQ σ e b c)
      (by exact_mod_cast hi) hTo.uniqueDiffOn hso.uniqueDiffOn hmaps hws (C := max Cc 0 * (N : ℝ) ^ 2 * Y) (D := D)
      (fun j hj => by
        rw [iteratedFDerivWithin_of_isOpen j hTo hQT]
        exact (hN κ hκ t ht j (hj.trans hi)).1.trans (by gcongr)) hDQ
    rw [iteratedFDerivWithin_of_isOpen i hso hws] at hFdB
    refine hFdB.trans ?_
    have hN2 : 0 ≤ (N : ℝ) ^ 2 := by positivity
    have hDi0 : 0 ≤ D ^ i := by positivity
    calc (i.factorial : ℝ) * (max Cc 0 * (N : ℝ) ^ 2 * Y) * D ^ i ≤ 2 * (max Cc 0 * (N : ℝ) ^ 2 * Y) * D ^ 2 := by
          gcongr
      _ = C * (N : ℝ) ^ 2 * Y := by rw [hC]; ring
  · have hg : ContDiffOn ℝ 2 (fun q : ℝ × Pos d × Pos d => (I1C2.Psi lam N (q.1, b, q.2.1, q.2.2, u₀) t 0).2) T :=
      contDiff_snd.comp_contDiffOn hP
    have hFdB := norm_iteratedFDerivWithin_comp_le (n := i) (N := 2) hg (contDiffOn_chartQ σ e b c)
      (by exact_mod_cast hi) hTo.uniqueDiffOn hso.uniqueDiffOn hmaps hws (C := max Cc 0 * (N : ℝ) ^ 2) (D := D)
      (fun j hj => by
        rw [iteratedFDerivWithin_of_isOpen j hTo hQT]
        exact (hN κ hκ t ht j (hj.trans hi)).2.trans (by gcongr)) hDQ
    rw [iteratedFDerivWithin_of_isOpen i hso hws] at hFdB
    refine hFdB.trans ?_
    have hN2 : 0 ≤ (N : ℝ) ^ 2 := by positivity
    have hDi0 : 0 ≤ D ^ i := by positivity
    calc (i.factorial : ℝ) * (max Cc 0 * (N : ℝ) ^ 2) * D ^ i ≤ 2 * (max Cc 0 * (N : ℝ) ^ 2) * D ^ 2 := by
          gcongr
      _ = C * (N : ℝ) ^ 2 := by rw [hC]; ring

end KineticRiesz.Impl.LaneV
