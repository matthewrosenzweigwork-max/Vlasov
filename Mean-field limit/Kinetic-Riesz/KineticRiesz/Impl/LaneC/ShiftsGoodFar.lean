module

public import KineticRiesz.Impl.LaneC.ShiftsAdd

/-!
# S2 (eq:good): the far region (l.1951-1955)

"Outside their union, for each source either the endpoint relative position precludes a hit on this
time interval, or the relative speed is at least `N^{D₀}/2`. In the latter case the length bound costs
`C H N^{-D₀} M^{-α}` besides the bounded part, since the speed derivatives vanish."

If `‖z - z'‖ ≥ R` (with `R ≥ R₀` from the flow's drift and row bounds) then on the window either the
relative position exceeds `3` or the relative speed is at least `R/4`; then
`J^H, J_far ≤ H² + #scales · 72 k M^{-α} / R`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.ShiftsAux

open MeasureTheory Set KineticRiesz KineticRiesz.LaneC.Sec2
open scoped ENNReal NNReal

variable {d : ℕ}

section Far

variable {K : Pos d → Pos d} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
  {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

/-- Generic far-region time integral: a kernel bounded, whenever the pair is far in position or fast,
by `H + Σ c_m 1{|Δx| ≤ 3 L_m}`, integrates along a window on which the pair stays far or fast to at
most `H² + Σ c_m k (72 L_m / R)`. -/
theorem timeInt_far_le (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hfc : Continuous fun q : ℝ × ℝ × Phase d => flowAt Zf q.1 q.2.1 q.2.2)
    {Λ : ℝ≥0} (hΛ : ∀ u ∈ Icc (0 : ℝ) T, LipschitzWith Λ (vlasovForce K (f u))) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) {H R : ℝ} (hH : 0 < H) (hR : 0 < R) {k : ℕ} (hk : 0 < k)
    (hsmall : (Λ : ℝ) * ((t - max (t - H) 0) / k) ^ 2 ≤ 1 / 8)
    (g : Phase d → Phase d → ℝ) (hgc : Continuous fun p : Phase d × Phase d => g p.1 p.2)
    (hg0 : ∀ y y', 0 ≤ g y y') (F : Finset ℕ) (c Lm : ℕ → ℝ) (hc : ∀ m, 0 ≤ c m)
    (hL : ∀ m ∈ F, 0 < Lm m ∧ Lm m ≤ 1)
    (hgle : ∀ y y' : Phase d, (3 < ‖y.1 - y'.1‖ ∨ R / 4 ≤ ‖y.2 - y'.2‖) →
      g y y' ≤ H + ∑ m ∈ F, c m * (if ‖y.1 - y'.1‖ ≤ 3 * Lm m then 1 else 0))
    (z z' : Phase d)
    (hwin : ∀ s ∈ Icc (max (t - H) 0) t, 3 < ‖(flowAt Zf s t z).1 - (flowAt Zf s t z').1‖ ∨
      R / 4 ≤ ‖(flowAt Zf s t z).2 - (flowAt Zf s t z').2‖) :
    (∫ s in (max (t - H) 0)..t, g (flowAt Zf s t z) (flowAt Zf s t z')) ≤
      H ^ 2 + ∑ m ∈ F, c m * (k * (72 * Lm m / R)) := by
  set a := max (t - H) 0 with ha
  have ha0 : 0 ≤ a := le_max_right _ _
  have hat : a ≤ t := max_le (by linarith) ht.1
  have hta : t - a ≤ H := by have := le_max_left (t - H) 0; linarith
  have hXc : ∀ y : Phase d, Continuous fun s : ℝ => flowAt Zf s t y := fun y =>
    hfc.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hGc : Continuous fun s => g (flowAt Zf s t z) (flowAt Zf s t z') :=
    (hgc.comp ((hXc z).prodMk (hXc z'))).congr fun s => rfl
  set E : ℕ → Set ℝ := fun m =>
    {s | ‖(flowAt Zf s t z).1 - (flowAt Zf s t z').1‖ ≤ 2 * (3 * Lm m / 2)} with hE
  have hEm : ∀ m, MeasurableSet (E m) := fun m =>
    (isClosed_le (((hXc z).fst.sub (hXc z').fst).norm) continuous_const).measurableSet
  set G : ℝ → ℝ≥0∞ := (Ioc a t).indicator
    (fun s => ENNReal.ofReal (g (flowAt Zf s t z) (flowAt Zf s t z'))) with hGdef
  have hG : ∀ s, G s ≤ ENNReal.ofReal H + ∑ m ∈ F,
      (ENNReal.ofReal (c m) * (E m).indicator 1 s + (fun _ => (0 : ℝ≥0∞)) m) := by
    intro s
    by_cases hs : s ∈ Ioc a t
    · rw [hGdef, indicator_of_mem hs]
      have h1 := hgle _ _ (hwin s (Ioc_subset_Icc_self hs))
      refine (ENNReal.ofReal_le_ofReal h1).trans ?_
      refine ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_)
      refine (ofReal_sum_le_sum _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      rw [add_zero]
      by_cases hm : ‖(flowAt Zf s t z).1 - (flowAt Zf s t z').1‖ ≤ 3 * Lm m
      · have hsE : s ∈ E m := by
          show ‖(flowAt Zf s t z).1 - (flowAt Zf s t z').1‖ ≤ 2 * (3 * Lm m / 2)
          linarith
        rw [if_pos hm, indicator_of_mem hsE, Pi.one_apply, mul_one, mul_one]
      · rw [if_neg hm, mul_zero, ENNReal.ofReal_zero]; positivity
    · rw [hGdef, indicator_of_notMem hs]; positivity
  have hv : ∀ m, volume (E m ∩ Ioc a t) ≤
      (if m ∈ F then ENNReal.ofReal (k * (24 * (3 * Lm m / 2) / (R / 2))) else ⊤) := by
    intro m
    split_ifs with hmF
    · have hsub : E m ∩ Ioc a t ⊆ {s | s ∈ Icc a t ∧
          ‖(flowAt Zf s t z).1 - (flowAt Zf s t z').1‖ ≤ 2 * (3 * Lm m / 2) ∧
          R / 2 / 2 ≤ ‖(flowAt Zf s t z).2 - (flowAt Zf s t z').2‖} := by
        intro s ⟨hsE, hs⟩
        refine ⟨Ioc_subset_Icc_self hs, hsE, ?_⟩
        rcases hwin s (Ioc_subset_Icc_self hs) with h | h
        · exfalso
          have : ‖(flowAt Zf s t z).1 - (flowAt Zf s t z').1‖ ≤ 2 * (3 * Lm m / 2) := hsE
          have := (hL m hmF).2
          linarith
        · linarith
      exact (measure_mono hsub).trans
        (pair_occupation_long hZ hΛ ht z z' ha0 hat hk hsmall (by linarith))
    · exact le_top
  have hint := lintegral_occ_le hta F E hEm (fun m => ENNReal.ofReal (c m)) (fun _ => 0) _ hv hG
  have hGint : ∫⁻ s in Ioc a t, G s =
      ∫⁻ s in Ioc a t, ENNReal.ofReal (g (flowAt Zf s t z) (flowAt Zf s t z')) := by
    rw [hGdef, lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_self]
  rw [hGint, ← ofReal_intervalIntegral_eq hGc (fun s => hg0 _ _) hat] at hint
  have hR' : ∀ m ∈ F, (if m ∈ F then ENNReal.ofReal (k * (24 * (3 * Lm m / 2) / (R / 2))) else ⊤) =
      ENNReal.ofReal (k * (72 * Lm m / R)) := fun m hm => by
    rw [if_pos hm]; congr 1; field_simp; ring
  have hrhs : ENNReal.ofReal H * ENNReal.ofReal H + ∑ m ∈ F,
      (ENNReal.ofReal (c m) * (if m ∈ F then ENNReal.ofReal (k * (24 * (3 * Lm m / 2) / (R / 2)))
        else ⊤) + (fun _ => (0 : ℝ≥0∞)) m * ENNReal.ofReal H) =
      ENNReal.ofReal (H ^ 2 + ∑ m ∈ F, c m * (k * (72 * Lm m / R))) := by
    have hterm : ∀ m ∈ F, ENNReal.ofReal (c m) * (if m ∈ F then
        ENNReal.ofReal (k * (24 * (3 * Lm m / 2) / (R / 2))) else ⊤) +
        (fun _ => (0 : ℝ≥0∞)) m * ENNReal.ofReal H = ENNReal.ofReal (c m * (k * (72 * Lm m / R))) :=
      fun m hm => by
        have hLm := (hL m hm).1
        rw [hR' m hm, zero_mul, add_zero, ← ENNReal.ofReal_mul (hc m)]
    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun m hm => by
        have := (hL m hm).1; have := hc m; positivity),
      ← ENNReal.ofReal_mul hH.le, ← ENNReal.ofReal_add (by positivity)
        (Finset.sum_nonneg fun m hm => by have := (hL m hm).1; have := hc m; positivity), sq]
  rw [hrhs] at hint
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (sq_nonneg H) (Finset.sum_nonneg fun m hm => by
    have := (hL m hm).1; have := hc m; positivity))).1 hint

/-- Window lemma: if `‖z - z'‖ ≥ R ≥ 8P + 4Cr + 13` (drift bound `P`, row bound `Cr`) and the window has
length at most `1`, then on the window the pair is far (`> 3`) or fast (`≥ R/4`). -/
theorem window_far {P Cr : ℝ}
    (hdrift : ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖(flowAt Zf u t z).2 - z.2‖ ≤ P)
    (hrow : ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ z,
      ‖(flowAt Zf u t z).1 - z.1 - (u - t) • z.2‖ ≤ Cr * (u - t) ^ 2) (hCr : 0 ≤ Cr)
    {t H R : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hH1 : H ≤ 1) (hR : 8 * P + 4 * Cr + 13 ≤ R)
    (z z' : Phase d) (hzz : R ≤ ‖z - z'‖) :
    ∀ s ∈ Icc (max (t - H) 0) t, 3 < ‖(flowAt Zf s t z).1 - (flowAt Zf s t z').1‖ ∨
      R / 4 ≤ ‖(flowAt Zf s t z).2 - (flowAt Zf s t z').2‖ := by
  intro s hs
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨(le_max_right _ _).trans hs.1, hs.2.trans ht.2⟩
  have hst : |s - t| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [le_max_left (t - H) 0, hs.1, hs.2]
  by_cases hv : R / 2 ≤ ‖z.2 - z'.2‖
  · right
    have h1 := hdrift s hsT t ht z
    have h2 := hdrift s hsT t ht z'
    have e : (flowAt Zf s t z).2 - (flowAt Zf s t z').2 =
        (z.2 - z'.2) + ((flowAt Zf s t z).2 - z.2) - ((flowAt Zf s t z').2 - z'.2) := by abel
    have h3 := norm_sub_norm_le (z.2 - z'.2) ((flowAt Zf s t z).2 - (flowAt Zf s t z').2)
    rw [e] at h3 ⊢
    have h4 : ‖((flowAt Zf s t z).2 - z.2) - ((flowAt Zf s t z').2 - z'.2)‖ ≤ 2 * P := by
      refine (norm_sub_le _ _).trans ?_; linarith
    have e2 : z.2 - z'.2 + ((flowAt Zf s t z).2 - z.2) - ((flowAt Zf s t z').2 - z'.2) =
        z.2 - z'.2 + (((flowAt Zf s t z).2 - z.2) - ((flowAt Zf s t z').2 - z'.2)) := by abel
    rw [e2]
    have h5 := norm_sub_norm_le (z.2 - z'.2)
      (-(((flowAt Zf s t z).2 - z.2) - ((flowAt Zf s t z').2 - z'.2)))
    rw [sub_neg_eq_add, norm_neg] at h5
    have hP0 : 0 ≤ P := (norm_nonneg _).trans (hdrift 0 ⟨le_rfl, T.2⟩ 0 ⟨le_rfl, T.2⟩ z)
    linarith
  · left
    push Not at hv
    have hP0' : 0 ≤ P := (norm_nonneg _).trans (hdrift 0 ⟨le_rfl, T.2⟩ 0 ⟨le_rfl, T.2⟩ z)
    have hx : R ≤ ‖z.1 - z'.1‖ := by
      have hzz' : ‖z - z'‖ = max ‖z.1 - z'.1‖ ‖z.2 - z'.2‖ := Prod.norm_def _
      rw [hzz'] at hzz
      rcases le_max_iff.1 hzz with h | h
      · exact h
      · linarith
    have h1 := hrow s hsT t ht z
    have h2 := hrow s hsT t ht z'
    have hst2 : (s - t) ^ 2 ≤ 1 := by
      have := sq_abs (s - t); nlinarith [abs_nonneg (s - t)]
    have e : (flowAt Zf s t z).1 - (flowAt Zf s t z').1 = (z.1 - z'.1) + (s - t) • (z.2 - z'.2) +
        (((flowAt Zf s t z).1 - z.1 - (s - t) • z.2) -
          ((flowAt Zf s t z').1 - z'.1 - (s - t) • z'.2)) := by
      rw [smul_sub]; abel
    rw [e]
    have hA : ‖(s - t) • (z.2 - z'.2)‖ ≤ R / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |s - t| * ‖z.2 - z'.2‖ ≤ 1 * (R / 2) :=
            mul_le_mul hst hv.le (norm_nonneg _) zero_le_one
        _ = R / 2 := one_mul _
    have hB : ‖((flowAt Zf s t z).1 - z.1 - (s - t) • z.2) -
        ((flowAt Zf s t z').1 - z'.1 - (s - t) • z'.2)‖ ≤ 2 * Cr := by
      refine (norm_sub_le _ _).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left hst2 hCr]
    have hP0 : 0 ≤ P := (norm_nonneg _).trans (hdrift 0 ⟨le_rfl, T.2⟩ 0 ⟨le_rfl, T.2⟩ z)
    have h3 := norm_sub_norm_le (z.1 - z'.1) (-((s - t) • (z.2 - z'.2) +
      (((flowAt Zf s t z).1 - z.1 - (s - t) • z.2) - ((flowAt Zf s t z').1 - z'.1 - (s - t) • z'.2))))
    rw [sub_neg_eq_add, norm_neg, ← add_assoc] at h3
    have h4 := norm_add_le ((s - t) • (z.2 - z'.2))
      (((flowAt Zf s t z).1 - z.1 - (s - t) • z.2) - ((flowAt Zf s t z').1 - z'.1 - (s - t) • z'.2))
    linarith

end Far

/-- Pointwise far form of `g`: when far (`> 3`) or fast (`≥ R/4 ≥ 3 δ_L`), the band term vanishes and
`g ≤ H + Σ H L^{-α-1} 1{|Δx| ≤ 3L}`. -/
theorem gMaj_far_pt {N δ H α M r₀ R : ℝ} (hr₀ : r₀ ≤ 1)
    (hδL : ∀ L : ℝ, M ≤ L → deltaL N δ H α L ≤ R / 12) (hH : 0 < H) (hN : 0 < N) {n : ℕ}
    (hn : ∀ m : ℕ, n ≤ m → (2 : ℝ) ^ (-(m : ℝ)) < M) (y y' : Phase d)
    (hyy : 3 < ‖y.1 - y'.1‖ ∨ R / 4 ≤ ‖y.2 - y'.2‖) :
    gMaj N δ H α M r₀ y y' ≤ H + ∑ m ∈ (Finset.range n).filter
      (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀),
      H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) *
        (if ‖y.1 - y'.1‖ ≤ 3 * (2 : ℝ) ^ (-(m : ℝ)) then 1 else 0) := by
  rw [gMaj_eq_sum N δ H α r₀ hn]
  refine add_le_add le_rfl (Finset.sum_le_sum fun m hm => ?_)
  have hm' := (Finset.mem_filter.1 hm).2
  set L := (2 : ℝ) ^ (-(m : ℝ))
  have hL : 0 < L := by positivity
  have hL1 : L ≤ 1 := hm'.2.trans hr₀
  have hδ : 0 < deltaL N δ H α L := by unfold deltaL; positivity
  have ha : 0 ≤ H * L ^ (-α - 1) := by positivity
  by_cases hx : ‖y.1 - y'.1‖ ≤ 3 * L
  · rw [if_pos hx, mul_one]
    have hv : R / 4 ≤ ‖y.2 - y'.2‖ := by
      rcases hyy with h | h
      · exfalso; linarith
      · exact h
    have hb : bandMaj (deltaL N δ H α L) (y.2 - y'.2) = 0 :=
      bandMaj_eq_zero_of_ge hδ (by linarith [hδL L hm'.1])
    rw [hb, mul_zero, add_zero]
    have hP1 := posMaj_le_one L (y.1 - y'.1); have hP0 := posMaj_nonneg L (y.1 - y'.1)
    have hF1 := fastMaj_le_one (deltaL N δ H α L) (y.2 - y'.2)
    have hF0 := fastMaj_nonneg (deltaL N δ H α L) (y.2 - y'.2)
    calc posMaj L (y.1 - y'.1) * (H * L ^ (-α - 1) * fastMaj (deltaL N δ H α L) (y.2 - y'.2))
        ≤ 1 * (H * L ^ (-α - 1) * 1) := by gcongr
      _ = H * L ^ (-α - 1) := by ring
  · push Not at hx
    rw [if_neg (not_le.2 hx), mul_zero, posMaj_eq_zero hL hx.le, zero_mul]

/-- Pointwise form of `g_far`: `g_far ≤ H + Σ L^{-α} 1{|Δx| ≤ 3L}` over the scales `H < L ≤ r₀`. -/
theorem gFar_pt {H α r₀ M : ℝ} (hH : 0 ≤ H) (hMH : M ≤ H) {n : ℕ}
    (hn : ∀ m : ℕ, n ≤ m → (2 : ℝ) ^ (-(m : ℝ)) < M) (y y' : Phase d) :
    gFar H α r₀ y y' ≤ H + ∑ m ∈ (Finset.range n).filter
      (fun m : ℕ => H < (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀),
      ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) *
        (if ‖y.1 - y'.1‖ ≤ 3 * (2 : ℝ) ^ (-(m : ℝ)) then 1 else 0) := by
  have e : gFar H α r₀ y y' = ∑ m ∈ (Finset.range n).filter
      (fun m : ℕ => H < (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀),
      ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * posMaj ((2 : ℝ) ^ (-(m : ℝ))) (y.1 - y'.1) := by
    unfold gFar
    rw [Finset.sum_filter]
    refine tsum_eq_sum fun m hm => ?_
    have hmn : n ≤ m := by simpa using hm
    rw [ite_eq_right_iff.2]
    exact fun h => absurd (hn m hmn) (not_lt.2 (hMH.trans h.1.le))
  rw [e]
  refine le_add_of_nonneg_of_le hH (Finset.sum_le_sum fun m _ => ?_)
  set L := (2 : ℝ) ^ (-(m : ℝ))
  have hL : 0 < L := by positivity
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  split_ifs with hx
  · exact posMaj_le_one _ _
  · push Not at hx; rw [posMaj_eq_zero hL hx.le]

end KineticRiesz.Impl.LaneC.ShiftsAux
