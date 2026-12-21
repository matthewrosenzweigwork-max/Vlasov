module

public import KineticRiesz.Impl.LaneC.PropGradientInterEnd2
public import KineticRiesz.Impl.LaneC.PropGradientHilbertHit

/-!
**v2 (vacuity fix, coordinator ruling 2026-12-15):** `M` is quantified after `N₀`, inside `∀ N ≥ N₀, ∀ H M, ShiftRegime … M → …`,
so no constant depends on `M` and the hypothesis is satisfiable for large `N` (the frozen `M = N^{-m₀}` varies with `N`).
Derived from the v1 file of the same name without the `2` suffix by `Workers/B/tools/mk_v2.py`.

# prop:gradient, node G5 (part e): pair bounds for the intersecting pair terms

Author B. Tonelli in `(Y, u, u')` for `E|T_p T_q|` and `E|Q_p Q_q|` over intersecting pairs `p, q`:
one shared label (`tPair_pair_one_shared`, `qPair_pair_one_shared`, through `one_shared_pair`) and two shared
labels (`tPair_pair_two_shared`, `qPair_pair_two_shared`, through `two_shared_pair` and the time kernel
`lintegral_time_kernel_le`). The `Q^{col}` hits use the velocity shift `X̃` (kind `Sum.inr (Sum.inl ζ)`, lags
`≤ τ₀`); the endpoint lemmas for that kind (`*_vel`) are the position-kind proofs of PropGradientInterEnd
with `tree_estimate` / `two_hit` called on the velocity kind.
Source l.2519-2546. Gated as the combination probes/g5g/Combo26.lean (InterEnd + this body).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal

variable {d : ℕ}

theorem shiftRegime_H_pos {e κ K₀ r₀ δ N H M : ℝ} (hR : ShiftRegime d e κ K₀ r₀ δ N H M) : 0 < H :=
  (Real.rpow_pos_of_pos (by linarith [hR.1]) _).trans_le (hR.2.2.2.2.2.1.trans hR.2.2.2.2.2.2.1)

theorem vel_window {t τ₀ v : ℝ} (hv : v ∈ Icc (max (t - τ₀) 0) t) : v ∈ Icc (0 : ℝ) t ∧ t - v ≤ τ₀ :=
  ⟨⟨(le_max_right _ _).trans hv.1, hv.2⟩, by linarith [le_max_left (t - τ₀) 0, hv.1]⟩

section Regular

variable (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)

theorem ofReal_mul_le_sq_add_sq {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    ENNReal.ofReal x * ENNReal.ofReal y ≤ ENNReal.ofReal (x ^ 2) + ENNReal.ofReal (y ^ 2) := by
  rw [← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (x - y), sq_nonneg y])

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5e-3 (c), one shared label (l.2531-2541).** For pairs `(i,j)`, `(k,l)` sharing exactly one label,
all outside `ext`: `E|T_{ij} T_{kl}| ≤ c² |t-u₀|² · 2 (C r^{2d} + b⁻² P(¬ good(ext)))`, with
`c = (N-1)⁻¹ h⁻¹ Cσ ‖K_r‖_∞`. Tonelli in `(Y, u, u')` through `hitPos_meas_version`. -/
theorem tPair_pair_one_shared (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ Cσ : ℝ, 0 ≤ Cσ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ,
      ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ i j k l : Fin N, i ≠ j → k ≠ l → (k = i ∨ k = j ∨ l = i ∨ l = j) →
      ¬ ((k = i ∧ l = j) ∨ (k = j ∧ l = i)) →
      i ∉ ext → j ∉ ext → k ∉ ext → l ∉ ext →
      ∀ src : Finset (Fin N), (src \ ext).card ≤ 10 → ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      ∀ h : ℝ, 0 < h → ∀ ξ : ℝ → ℝ, (∀ u, |ξ u| ≤ 1) →
      ∀ u₀ : ℝ, max (t - H) 0 ≤ u₀ → u₀ ≤ t →
      ∫⁻ Y, ENNReal.ofReal |tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ Y i j| *
          ENNReal.ofReal |tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ Y k l|
          ∂densAtN f t N ≤
        ENNReal.ofReal ((((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s))))) ^ 2) *
          ENNReal.ofReal (t - u₀) ^ 2 *
          (2 * (ENNReal.ofReal (C * r ^ (2 * d)) +
            ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y})) := by
  obtain ⟨Cσ, hCσ, hmul⟩ := tPair_mul_le_hit hd hs hK2 hKb hr hχ hw hf₀ hsol hZ ha₀ hT hψ
  obtain ⟨C, hC0, N₀, hK1⟩ := one_shared_pair hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs
    ha₀ hT δ hδ0 hδ1
  refine ⟨Cσ, hCσ, C, hC0, max N₀ 2, fun N hN H M hR t ht b hb ext i j k l hij hkl hsh hnot hiE hjE hkE
    hlE src hsrc r hrp hr1 h hh ξ hξ u₀ hu₀ hu₀t => ?_⟩
  have hN₀ : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 < (N : ℝ) := by
    have : (2 : ℕ) ≤ N := (le_max_right _ _).trans hN
    exact_mod_cast (by omega : 1 < N)
  have := isProbabilityMeasure_densAt hf₀ hsol ht
  have hSF : SFinite (densAtN f t N) := by unfold densAtN; infer_instance
  set c : ℝ := ((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s)))) with hc
  set W : Set ℝ := Ioc u₀ t with hWd
  set B : ℝ≥0∞ := ENNReal.ofReal (C * r ^ (2 * d)) +
    ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} with hBd
  have hW : ∀ u ∈ W, u ∈ Icc (max (t - H) 0) t := fun u hu => ⟨hu₀.trans hu.1.le, hu.2⟩
  have hW0 : ∀ u ∈ W, u ∈ Icc (0 : ℝ) T := fun u hu =>
    ⟨(le_max_right _ _).trans (hW u hu).1, hu.2.trans ht.2⟩
  obtain ⟨G₁, hG₁m, hG₁⟩ := hitPos_meas_version hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ H
    (alpha d e) (2 * r) src i j ht
  obtain ⟨G₂, hG₂m, hG₂⟩ := hitPos_meas_version hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ H
    (alpha d e) (2 * r) src k l ht
  obtain ⟨CG, LG, hG⟩ := KineticRiesz.Impl.LaneB.Vacuum.glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  obtain ⟨hLa, -⟩ := hG t ht
  set σ : Phase d → ℝ := fun z => KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) z with hσd
  have hσm : Measurable σ := by
    simp only [hσd, KineticRiesz.Impl.LaneB.Vacuum.regSigma]
    exact (hLa.continuous.measurable.add_const b).inv
  have ha01 : ∀ z, aAt a₀ Zf t z ∈ Icc (0 : ℝ) 1 := fun z => ha₀.2.1 _
  have hσ0 : ∀ z, 0 ≤ σ z := fun z => by
    simp only [hσd, KineticRiesz.Impl.LaneB.Vacuum.regSigma]
    exact inv_nonneg.2 (by linarith [(ha01 z).1])
  set sw : Config d N → ℝ≥0∞ := fun Y => ENNReal.ofReal (σ (Y i) ^ 2) + ENNReal.ofReal (σ (Y k) ^ 2)
    with hswd
  have hswm : Measurable sw :=
    (ENNReal.measurable_ofReal.comp ((hσm.comp (measurable_pi_apply i)).pow_const 2)).add
      (ENNReal.measurable_ofReal.comp ((hσm.comp (measurable_pi_apply k)).pow_const 2))
  set F : Config d N → ℝ → ℝ → ℝ≥0∞ := fun Y u u' => sw Y * (G₁ (u, Y) * G₂ (u', Y)) with hFd
  have hFm : Measurable fun q : (Config d N × ℝ) × ℝ => F q.1.1 q.1.2 q.2 :=
    (hswm.comp (measurable_fst.comp measurable_fst)).mul
      ((hG₁m.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))).mul
        (hG₂m.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))))
  -- pointwise bound
  have hpt : ∀ Y : Config d N,
      ENNReal.ofReal |tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ Y i j| *
          ENNReal.ofReal |tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ Y k l| ≤
        ENNReal.ofReal (c ^ 2) * ∫⁻ u in W, ∫⁻ u' in W, F Y u u' := by
    intro Y
    refine (hmul r₀ M δ H (alpha d e) r b h u₀ t N src ξ Y i j k l hrp hr1 hb hh hN1 hξ ht
      ((le_max_right _ _).trans hu₀) hu₀t).trans ?_
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ?_
    have hsw : sw Y ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
    have hrw : ∫⁻ u in W, ∫⁻ u' in W, F Y u u' = sw Y * ∫⁻ u in W, ∫⁻ u' in W, G₁ (u, Y) * G₂ (u', Y) := by
      rw [← lintegral_const_mul' _ _ hsw]
      refine lintegral_congr fun u => ?_
      rw [← lintegral_const_mul' _ _ hsw]
    rw [hrw]
    refine mul_le_mul' (ofReal_mul_le_sq_add_sq (hσ0 _) _) (le_of_eq ?_)
    refine setLIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
    refine setLIntegral_congr_fun measurableSet_Ioc (fun u' hu' => ?_)
    rw [hG₁ u (hW0 u hu) Y, hG₂ u' (hW0 u' hu') Y]
  -- the integrated bound for fixed times
  have hin : ∀ u ∈ W, ∀ u' ∈ W, ∫⁻ Y, F Y u u' ∂densAtN f t N ≤ 2 * B := by
    intro u hu u' hu'
    have e1 : ∀ Y, G₁ (u, Y) = (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
        (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) Y i j t u) :=
      fun Y => (hG₁ u (hW0 u hu) Y).symm
    have e2 : ∀ Y, G₂ (u', Y) = (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
        (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) Y k l t u') :=
      fun Y => (hG₂ u' (hW0 u' hu') Y).symm
    have hm1 : Measurable fun Y : Config d N => ENNReal.ofReal (σ (Y i) ^ 2) * (G₁ (u, Y) * G₂ (u', Y)) :=
      (ENNReal.measurable_ofReal.comp ((hσm.comp (measurable_pi_apply i)).pow_const 2)).mul
        ((hG₁m.comp (measurable_const.prodMk measurable_id)).mul
          (hG₂m.comp (measurable_const.prodMk measurable_id)))
    have hsplit : ∫⁻ Y, F Y u u' ∂densAtN f t N =
        ∫⁻ Y, ENNReal.ofReal (σ (Y i) ^ 2) * (G₁ (u, Y) * G₂ (u', Y)) ∂densAtN f t N +
          ∫⁻ Y, ENNReal.ofReal (σ (Y k) ^ 2) * (G₂ (u', Y) * G₁ (u, Y)) ∂densAtN f t N := by
      rw [← lintegral_add_left hm1]
      refine lintegral_congr fun Y => ?_
      simp only [hFd, hswd]
      ring
    have hsh' : i = k ∨ i = l ∨ j = k ∨ j = l := by
      rcases hsh with h' | h' | h' | h'
      · exact Or.inl h'.symm
      · exact Or.inr (Or.inr (Or.inl h'.symm))
      · exact Or.inr (Or.inl h'.symm)
      · exact Or.inr (Or.inr (Or.inr h'.symm))
    have hnot' : ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hnot (Or.inl ⟨h1.symm, h2.symm⟩)
      · exact hnot (Or.inr ⟨h2.symm, h1.symm⟩)
    have b1 := hK1 N hN₀ H M hR t ht b hb ext i j k l hij hkl hsh hnot hiE hjE hkE hlE src hsrc r hrp
      (by linarith) u (hW u hu) u' (hW u' hu')
    have b2 := hK1 N hN₀ H M hR t ht b hb ext k l i j hkl hij hsh' hnot' hkE hlE hiE hjE src hsrc r hrp
      (by linarith) u' (hW u' hu') u (hW u hu)
    rw [hsplit, two_mul]
    refine add_le_add ?_ ?_
    · simp only [e1, e2]
      exact b1
    · simp only [e1, e2]
      exact b2
  -- Tonelli
  have hswap : ∫⁻ Y, (∫⁻ u in W, ∫⁻ u' in W, F Y u u') ∂densAtN f t N =
      ∫⁻ u in W, ∫⁻ u' in W, ∫⁻ Y, F Y u u' ∂densAtN f t N := by
    rw [lintegral_lintegral_swap (hFm.lintegral_prod_right').aemeasurable]
    refine lintegral_congr fun u => ?_
    exact lintegral_lintegral_swap
      ((hFm.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable)
  calc ∫⁻ Y, ENNReal.ofReal |tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ Y i j| *
          ENNReal.ofReal |tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ Y k l| ∂densAtN f t N
      ≤ ∫⁻ Y, ENNReal.ofReal (c ^ 2) * (∫⁻ u in W, ∫⁻ u' in W, F Y u u') ∂densAtN f t N :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (c ^ 2) * ∫⁻ u in W, ∫⁻ u' in W, ∫⁻ Y, F Y u u' ∂densAtN f t N := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hswap]
    _ ≤ ENNReal.ofReal (c ^ 2) * ∫⁻ _ in W, ∫⁻ _ in W, 2 * B := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioc (fun u hu => ?_))
        exact setLIntegral_mono' measurableSet_Ioc (fun u' hu' => hin u hu u' hu')
    _ = ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (t - u₀) ^ 2 * (2 * B) := by
        rw [setLIntegral_const, setLIntegral_const, hWd, Real.volume_Ioc]
        ring

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5e-3 (two shared labels, fixed times).** For `{k,l} = {i,j}` and a score label `m ∈ {i,j}`:
`E[σ_t(z_m)² 1{hit ij}(u) 1{hit kl}(u')] ≤ min(C r^d, C r^d r^d/|u'-u|^d) + b⁻² P(bad)` for `u ≠ u'`. -/
theorem two_shared_pair (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ i j k l m : Fin N, i ≠ j → ((k = i ∧ l = j) ∨ (k = j ∧ l = i)) → (m = i ∨ m = j) →
      i ∉ ext → j ∉ ext →
      ∀ src : Finset (Fin N), (src \ ext).card ≤ 10 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ u ∈ Icc (max (t - H) 0) t, ∀ u' ∈ Icc (max (t - H) 0) t, u ≠ u' →
      ∫⁻ Y, ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Y m) ^ 2) *
            ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) Y i j t u) *
              (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) Y k l t u'))
          ∂densAtN f t N ≤
        ENNReal.ofReal (min (C * r ^ d) (C * r ^ d * r ^ d / |u' - u| ^ d)) +
          ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} := by
  obtain ⟨C, hC0, N₀, h2⟩ := two_shared_pi hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs
    ha₀ hT δ hδ0 hδ1
  refine ⟨C, hC0, N₀, fun N hN H M hR t ht b hb ext i j k l m hij hq hm hiE hjE src hsrc r hrp hr1
    u hu u' hu' hne => ?_⟩
  have hker : C * r ^ (2 * d) / |u - u'| ^ d = C * r ^ d * r ^ d / |u' - u| ^ d := by
    rw [abs_sub_comm, two_mul, pow_add, mul_assoc]
  -- `key a c`: the bound for score label `a` and the pair `(c,a)` at both times
  have key : ∀ a c : Fin N, c ≠ a → a ∉ ext → c ∉ ext →
      ∫⁻ Y, ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Y a) ^ 2) *
            ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) Y c a t u) *
              (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) Y c a t u'))
          ∂densAtN f t N ≤
        ENNReal.ofReal (min (C * r ^ d) (C * r ^ d * r ^ d / |u' - u| ^ d)) +
          ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} := by
    intro a c hca haE hcE
    have hb2 := h2 N hN H M hR t ht b hb ext a c hca haE hcE src hsrc r hrp hr1 u hu u' hu'
    rcases le_total (C * r ^ d) (C * r ^ d * r ^ d / |u' - u| ^ d) with hle | hle
    · rw [min_eq_left hle]
      exact hb2.1
    · rw [min_eq_right hle, ← hker]
      exact hb2.2 hne
  rcases hq with ⟨hk, hl⟩ | ⟨hk, hl⟩ <;> rcases hm with hm | hm <;> subst k l m
  · -- (k,l) = (i,j), m = i: a = i, c = j
    refine (le_of_eq (lintegral_congr fun Y => ?_)).trans (key i j hij.symm hiE hjE)
    rw [ind_hitDiff_swap src _ Y j i t u, ind_hitDiff_swap src _ Y j i t u']
  · -- (k,l) = (i,j), m = j: a = j, c = i
    exact key j i hij hjE hiE
  · -- (k,l) = (j,i), m = i: a = i, c = j
    refine (le_of_eq (lintegral_congr fun Y => ?_)).trans (key i j hij.symm hiE hjE)
    rw [ind_hitDiff_swap src _ Y j i t u]
  · -- (k,l) = (j,i), m = j: a = j, c = i
    refine (le_of_eq (lintegral_congr fun Y => ?_)).trans (key j i hij hjE hiE)
    rw [ind_hitDiff_swap src _ Y i j t u']

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5e-3 (d), two shared labels (l.2541-2546).** For `{k,l} = {i,j}` outside `ext`:
`E|T_{ij} T_{kl}| ≤ c² · 2 (|t-u₀| C r^d · 2π r + |t-u₀|² b⁻² P(¬ good(ext)))`, from `eq:twohit` and the
time kernel `∫ min(1, (r/|u-u'|)^d) du' ≤ 2π r`. -/
theorem tPair_pair_two_shared (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ Cσ : ℝ, 0 ≤ Cσ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ,
      ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ i j k l : Fin N, i ≠ j → ((k = i ∧ l = j) ∨ (k = j ∧ l = i)) → i ∉ ext → j ∉ ext →
      ∀ src : Finset (Fin N), (src \ ext).card ≤ 10 → ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      ∀ h : ℝ, 0 < h → ∀ ξ : ℝ → ℝ, (∀ u, |ξ u| ≤ 1) →
      ∀ u₀ : ℝ, max (t - H) 0 ≤ u₀ → u₀ ≤ t →
      ∫⁻ Y, ENNReal.ofReal |tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ Y i j| *
          ENNReal.ofReal |tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ Y k l|
          ∂densAtN f t N ≤
        ENNReal.ofReal ((((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s))))) ^ 2) *
          (2 * (ENNReal.ofReal (t - u₀) * ENNReal.ofReal (C * r ^ d * (2 * Real.pi * r)) +
            ENNReal.ofReal (t - u₀) ^ 2 *
              (ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y}))) := by
  obtain ⟨Cσ, hCσ, hmul⟩ := tPair_mul_le_hit hd hs hK2 hKb hr hχ hw hf₀ hsol hZ ha₀ hT hψ
  obtain ⟨C, hC0, N₀, hK2p⟩ := two_shared_pair hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs
    ha₀ hT δ hδ0 hδ1
  refine ⟨Cσ, hCσ, C, hC0, max N₀ 2, fun N hN H M hR t ht b hb ext i j k l hij hq hiE hjE src hsrc r hrp
    hr1 h hh ξ hξ u₀ hu₀ hu₀t => ?_⟩
  have hN₀ : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 < (N : ℝ) := by
    have : (2 : ℕ) ≤ N := (le_max_right _ _).trans hN
    exact_mod_cast (by omega : 1 < N)
  have := isProbabilityMeasure_densAt hf₀ hsol ht
  have hSF : SFinite (densAtN f t N) := by unfold densAtN; infer_instance
  set c : ℝ := ((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s)))) with hc
  set W : Set ℝ := Ioc u₀ t with hWd
  set Bad : ℝ≥0∞ := ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y}
    with hBadd
  set mk : ℝ → ℝ → ℝ≥0∞ := fun u u' => ENNReal.ofReal (min (C * r ^ d) (C * r ^ d * r ^ d / |u' - u| ^ d))
    with hmkd
  have hW : ∀ u ∈ W, u ∈ Icc (max (t - H) 0) t := fun u hu => ⟨hu₀.trans hu.1.le, hu.2⟩
  have hW0 : ∀ u ∈ W, u ∈ Icc (0 : ℝ) T := fun u hu =>
    ⟨(le_max_right _ _).trans (hW u hu).1, hu.2.trans ht.2⟩
  obtain ⟨G₁, hG₁m, hG₁⟩ := hitPos_meas_version hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ H
    (alpha d e) (2 * r) src i j ht
  obtain ⟨G₂, hG₂m, hG₂⟩ := hitPos_meas_version hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ H
    (alpha d e) (2 * r) src k l ht
  obtain ⟨CG, LG, hG⟩ := KineticRiesz.Impl.LaneB.Vacuum.glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  obtain ⟨hLa, -⟩ := hG t ht
  set σ : Phase d → ℝ := fun z => KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) z with hσd
  have hσm : Measurable σ := by
    simp only [hσd, KineticRiesz.Impl.LaneB.Vacuum.regSigma]
    exact (hLa.continuous.measurable.add_const b).inv
  have ha01 : ∀ z, aAt a₀ Zf t z ∈ Icc (0 : ℝ) 1 := fun z => ha₀.2.1 _
  have hσ0 : ∀ z, 0 ≤ σ z := fun z => by
    simp only [hσd, KineticRiesz.Impl.LaneB.Vacuum.regSigma]
    exact inv_nonneg.2 (by linarith [(ha01 z).1])
  set sw : Config d N → ℝ≥0∞ := fun Y => ENNReal.ofReal (σ (Y i) ^ 2) + ENNReal.ofReal (σ (Y k) ^ 2)
    with hswd
  have hswm : Measurable sw :=
    (ENNReal.measurable_ofReal.comp ((hσm.comp (measurable_pi_apply i)).pow_const 2)).add
      (ENNReal.measurable_ofReal.comp ((hσm.comp (measurable_pi_apply k)).pow_const 2))
  set F : Config d N → ℝ → ℝ → ℝ≥0∞ := fun Y u u' => sw Y * (G₁ (u, Y) * G₂ (u', Y)) with hFd
  have hFm : Measurable fun q : (Config d N × ℝ) × ℝ => F q.1.1 q.1.2 q.2 :=
    (hswm.comp (measurable_fst.comp measurable_fst)).mul
      ((hG₁m.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))).mul
        (hG₂m.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))))
  -- pointwise bound
  have hpt : ∀ Y : Config d N,
      ENNReal.ofReal |tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ Y i j| *
          ENNReal.ofReal |tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ Y k l| ≤
        ENNReal.ofReal (c ^ 2) * ∫⁻ u in W, ∫⁻ u' in W, F Y u u' := by
    intro Y
    refine (hmul r₀ M δ H (alpha d e) r b h u₀ t N src ξ Y i j k l hrp hr1 hb hh hN1 hξ ht
      ((le_max_right _ _).trans hu₀) hu₀t).trans ?_
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ?_
    have hsw : sw Y ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
    have hrw : ∫⁻ u in W, ∫⁻ u' in W, F Y u u' = sw Y * ∫⁻ u in W, ∫⁻ u' in W, G₁ (u, Y) * G₂ (u', Y) := by
      rw [← lintegral_const_mul' _ _ hsw]
      refine lintegral_congr fun u => ?_
      rw [← lintegral_const_mul' _ _ hsw]
    rw [hrw]
    refine mul_le_mul' (ofReal_mul_le_sq_add_sq (hσ0 _) _) (le_of_eq ?_)
    refine setLIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
    refine setLIntegral_congr_fun measurableSet_Ioc (fun u' hu' => ?_)
    rw [hG₁ u (hW0 u hu) Y, hG₂ u' (hW0 u' hu') Y]
  -- the integrated bound for fixed times
  have hin : ∀ u ∈ W, ∀ u' ∈ W, u ≠ u' → ∫⁻ Y, F Y u u' ∂densAtN f t N ≤ 2 * (mk u u' + Bad) := by
    intro u hu u' hu' hne
    have e1 : ∀ Y, G₁ (u, Y) = (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
        (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) Y i j t u) :=
      fun Y => (hG₁ u (hW0 u hu) Y).symm
    have e2 : ∀ Y, G₂ (u', Y) = (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
        (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) Y k l t u') :=
      fun Y => (hG₂ u' (hW0 u' hu') Y).symm
    have hm1 : Measurable fun Y : Config d N => ENNReal.ofReal (σ (Y i) ^ 2) * (G₁ (u, Y) * G₂ (u', Y)) :=
      (ENNReal.measurable_ofReal.comp ((hσm.comp (measurable_pi_apply i)).pow_const 2)).mul
        ((hG₁m.comp (measurable_const.prodMk measurable_id)).mul
          (hG₂m.comp (measurable_const.prodMk measurable_id)))
    have hsplit : ∫⁻ Y, F Y u u' ∂densAtN f t N =
        ∫⁻ Y, ENNReal.ofReal (σ (Y i) ^ 2) * (G₁ (u, Y) * G₂ (u', Y)) ∂densAtN f t N +
          ∫⁻ Y, ENNReal.ofReal (σ (Y k) ^ 2) * (G₁ (u, Y) * G₂ (u', Y)) ∂densAtN f t N := by
      rw [← lintegral_add_left hm1]
      refine lintegral_congr fun Y => ?_
      simp only [hFd, hswd]
      ring
    have hk : k = i ∨ k = j := by rcases hq with ⟨h', -⟩ | ⟨h', -⟩ <;> simp [h']
    have b1 := hK2p N hN₀ H M hR t ht b hb ext i j k l i hij hq (Or.inl rfl) hiE hjE src hsrc r hrp
      (by linarith) u (hW u hu) u' (hW u' hu') hne
    have b2 := hK2p N hN₀ H M hR t ht b hb ext i j k l k hij hq hk hiE hjE src hsrc r hrp
      (by linarith) u (hW u hu) u' (hW u' hu') hne
    rw [hsplit, two_mul]
    refine add_le_add ?_ ?_
    · simp only [e1, e2]
      exact b1
    · simp only [e1, e2]
      exact b2
  -- Tonelli
  have hswap : ∫⁻ Y, (∫⁻ u in W, ∫⁻ u' in W, F Y u u') ∂densAtN f t N =
      ∫⁻ u in W, ∫⁻ u' in W, ∫⁻ Y, F Y u u' ∂densAtN f t N := by
    rw [lintegral_lintegral_swap (hFm.lintegral_prod_right').aemeasurable]
    refine lintegral_congr fun u => ?_
    exact lintegral_lintegral_swap
      ((hFm.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable)
  calc ∫⁻ Y, ENNReal.ofReal |tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ Y i j| *
          ENNReal.ofReal |tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ Y k l| ∂densAtN f t N
      ≤ ∫⁻ Y, ENNReal.ofReal (c ^ 2) * (∫⁻ u in W, ∫⁻ u' in W, F Y u u') ∂densAtN f t N :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (c ^ 2) * ∫⁻ u in W, ∫⁻ u' in W, ∫⁻ Y, F Y u u' ∂densAtN f t N := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hswap]
    _ ≤ ENNReal.ofReal (c ^ 2) * ∫⁻ u in W, ∫⁻ u' in W, 2 * (mk u u' + Bad) := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioc (fun u hu => ?_))
        refine setLIntegral_mono_ae' measurableSet_Ioc
          (((Set.countable_singleton u).ae_notMem volume).mono fun u' hne hu' => ?_)
        exact hin u hu u' hu' (fun h' => hne (by simp [h']))
    _ ≤ ENNReal.ofReal (c ^ 2) * ∫⁻ _ in W, 2 * (ENNReal.ofReal (C * r ^ d * (2 * Real.pi * r)) +
          Bad * ENNReal.ofReal (t - u₀)) := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioc (fun u hu => ?_))
        have hmkm : Measurable (mk u) := by
          simp only [hmkd]
          exact ENNReal.measurable_ofReal.comp (measurable_const.min (measurable_const.div
            (((measurable_id.sub_const u).abs).pow_const d)))
        rw [lintegral_const_mul' 2 _ (by norm_num), lintegral_add_right _ measurable_const,
          setLIntegral_const, hWd, Real.volume_Ioc]
        refine mul_le_mul' le_rfl (add_le_add ?_ le_rfl)
        refine (setLIntegral_le_lintegral _ _).trans ?_
        exact lintegral_time_kernel_le hd (mul_nonneg hC0 (pow_nonneg hrp.le d)) hrp u
    _ = _ := by
        rw [setLIntegral_const, hWd, Real.volume_Ioc]
        ring


include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM in
/-- Velocity-shifted hit indicators are jointly Borel in `(u, Y)` (`X̃` is jointly continuous). -/
theorem measurable_hitVel_joint (δ : ℝ) {H : ℝ} (hH : 0 < H) (α ρ : ℝ) {N : ℕ} (src : Finset (Fin N))
    (i j : Fin N) (ζ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Measurable fun q : ℝ × Config d N => (Metric.closedBall (0 : Pos d) ρ).indicator (1 : Pos d → ℝ≥0∞)
      (hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inl ζ)) q.2 i j t q.1) := by
  have hc : Continuous fun q : ℝ × Config d N =>
      Xtilde K χ r₀ M δ H α f Zf src q.2 i j ζ t q.1 - Xtilde K χ r₀ M δ H α f Zf src q.2 j i ζ t q.1 :=
    (Xtilde_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH α src i j ζ ht).sub
      (Xtilde_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH α src j i ζ ht)
  exact (measurable_const.indicator Metric.isClosed_closedBall.measurableSet).comp hc.measurable

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM in
/-- Velocity-shifted hit indicators are Borel in the configuration. -/
theorem measurable_hitVel (δ : ℝ) {H : ℝ} (hH : 0 < H) (α ρ : ℝ) {N : ℕ} (src : Finset (Fin N))
    (i j : Fin N) (ζ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (u : ℝ) :
    Measurable fun Y : Config d N => (Metric.closedBall (0 : Pos d) ρ).indicator (1 : Pos d → ℝ≥0∞)
      (hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inl ζ)) Y i j t u) := by
  have hc : Continuous fun Y : Config d N =>
      Xtilde K χ r₀ M δ H α f Zf src Y i j ζ t u - Xtilde K χ r₀ M δ H α f Zf src Y j i ζ t u :=
    ((Xtilde_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH α src i j ζ ht).sub
      (Xtilde_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH α src j i ζ ht)).comp
      (continuous_const.prodMk continuous_id)
  exact (measurable_const.indicator Metric.isClosed_closedBall.measurableSet).comp hc.measurable


include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5 (velocity kind `X̃`, Q-version)d (one shared label, l.2536-2541).** Endpoint marginal over a two-edge tree rooted at the score
label `a`: `∫∫∫ f σ_t[b]² (a) f(c₁) f(c₂) 1{hit c₁a}(u) 1{hit c₂p₂}(u') ≤ C r^{2d}` on the exterior good
event, uniformly in `b > 0` and the other labels. -/
theorem one_shared_end_vel (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ (ext : Finset (Fin N)) (x : Config d N),
      GoodEvent 1 e r₀ δ H M Zf t ext x →
      ∀ a c₁ c₂ p₂ : Fin N, c₁ ≠ a → c₂ ≠ a → c₂ ≠ c₁ → (p₂ = a ∨ p₂ = c₁) →
      a ∉ ext → c₁ ∉ ext → c₂ ∉ ext →
      ∀ src : Finset (Fin N), (src \ ext).card ≤ 10 → ∀ ζ : ℝ, ζ ∈ Icc (0 : ℝ) 1 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ u ∈ Icc (max (t - τ₀) 0) t, ∀ u' ∈ Icc (max (t - τ₀) 0) t,
      (∫⋯∫⁻_(insert a {c₁, c₂}), (fun Y : Config d N =>
          ENNReal.ofReal (f t (Y a) * KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Y a) ^ 2) *
            (ENNReal.ofReal (f t (Y c₁)) * ENNReal.ofReal (f t (Y c₂)) *
              ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                  (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c₁ a t u) *
                (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                  (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c₂ p₂ t u'))))
        ∂(fun _ => (volume : Measure (Phase d)))) x ≤ ENNReal.ofReal (C * r ^ (2 * d)) := by
  obtain ⟨τ₀, hτ₀, Ct, hCt, N₀, htree⟩ := tree_estimate hd35 K s hs hK2 CK hKb hr w f₀ hw hf₀ T hT f Φ
    hsol Zf hZ χ hχ r₀ hr₀ hr₀d e κ K₀ hκ hαs δ hδ0 hδ1
  obtain ⟨Cg, hCg0, hCg⟩ := dens_regSigma_pow_le hd hs hK2 hKb hr hw hf₀ hsol hZ ha₀ hT
  obtain ⟨CG, LG, hG⟩ := KineticRiesz.Impl.LaneB.Vacuum.glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  set Wm : ℝ := (∫⁻ z : Phase d, ENNReal.ofReal (w z)).toReal with hWm
  have hWm0 : 0 ≤ Wm := ENNReal.toReal_nonneg
  have hwint : ∫⁻ z : Phase d, ENNReal.ofReal (w z) ≠ ⊤ := by
    have hi : Integrable w := by
      refine hw.2.2.2.mono' hw.2.1.continuous.aestronglyMeasurable (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (hw.1 z)]
      have : 0 ≤ ‖z.2‖ ^ 2 * w z := mul_nonneg (sq_nonneg _) (hw.1 z).le
      nlinarith
    exact ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => (hw.1 z).le)).1 hi.2).ne
  refine ⟨τ₀, hτ₀, Cg ^ 3 * Wm * (Ct * 2 ^ d) ^ 2, by positivity, N₀, fun N hN H M hR t ht b hb ext x hGx a c₁ c₂
    p₂ h1a h2a h21 hp2 haE h1E h2E src hsrc ζ hζ r hrp hr1 u hu u' hu' => ?_⟩
  have hwin : ∀ v ∈ Icc (max (t - τ₀) 0) t, v ∈ Icc (0 : ℝ) T := fun v hv =>
    ⟨(le_max_right _ _).trans hv.1, hv.2.trans ht.2⟩
  set I₁ : Config d N → ℝ≥0∞ := fun Y => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c₁ a t u) with hI₁d
  set I₂ : Config d N → ℝ≥0∞ := fun Y => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c₂ p₂ t u') with hI₂d
  have hI₁ : Measurable I₁ := measurable_hitVel hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ (shiftRegime_H_pos hR) (alpha d e) (2 * r) src c₁ a ζ ht u
  have hI₂ : Measurable I₂ := measurable_hitVel hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ (shiftRegime_H_pos hR) (alpha d e) (2 * r) src c₂ p₂ ζ ht u'
  have hfc : Continuous (f t) := (hsol.regular t ht).1.continuous
  have hfm : Measurable fun z => ENNReal.ofReal (f t z) := ENNReal.measurable_ofReal.comp hfc.measurable
  obtain ⟨hLa, -⟩ := hG t ht
  have hσm : Measurable fun z => KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) z := by
    unfold KineticRiesz.Impl.LaneB.Vacuum.regSigma
    exact (hLa.continuous.measurable.add_const b).inv
  have hωc : Continuous fun z : Phase d => shearWeight w t z := by
    unfold shearWeight
    exact hw.2.1.continuous.comp (by fun_prop)
  have hωm : Measurable fun z => ENNReal.ofReal (shearWeight w t z) :=
    ENNReal.measurable_ofReal.comp hωc.measurable
  set φ : Phase d → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (f t z * KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) z ^ 2) with hφd
  have hφm : Measurable φ :=
    ENNReal.measurable_ofReal.comp (hfc.measurable.mul (hσm.pow_const 2))
  set G : Config d N → ℝ≥0∞ := fun Y =>
    ENNReal.ofReal (f t (Y c₁)) * ENNReal.ofReal (f t (Y c₂)) * (I₁ Y * I₂ Y) with hGd
  have hGm : Measurable G :=
    ((hfm.comp (measurable_pi_apply c₁)).mul (hfm.comp (measurable_pi_apply c₂))).mul (hI₁.mul hI₂)
  have hFm : Measurable fun Y : Config d N => φ (Y a) * G Y :=
    (hφm.comp (measurable_pi_apply a)).mul hGm
  have haS : a ∉ ({c₁, c₂} : Finset (Fin N)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm h1a, Ne.symm h2a⟩
  change (∫⋯∫⁻_(insert a {c₁, c₂}), (fun Y => φ (Y a) * G Y) ∂(fun _ => volume)) x ≤ _
  rw [lmarginal_insert _ hFm haS x]
  set P : ℝ := Ct * (2 * r) ^ d * (Ct * (2 * r) ^ d) with hPd
  set W : Config d N → ℝ≥0∞ := fun Y => ENNReal.ofReal (shearWeight w t (Y c₁)) *
    ENNReal.ofReal (shearWeight w t (Y c₂)) * (I₁ Y * I₂ Y) with hWd
  have hWm' : Measurable W :=
    ((hωm.comp (measurable_pi_apply c₁)).mul (hωm.comp (measurable_pi_apply c₂))).mul (hI₁.mul hI₂)
  have hfω : ∀ z, ENNReal.ofReal (f t z) ≤ ENNReal.ofReal Cg * ENNReal.ofReal (shearWeight w t z) := by
    intro z
    rw [← ENNReal.ofReal_mul hCg0]
    exact ENNReal.ofReal_le_ofReal (by simpa using hCg t ht b hb 0 (by norm_num) z)
  have hinner : ∀ y, (∫⋯∫⁻_{c₁, c₂}, (fun Y => φ (Y a) * G Y) ∂(fun _ => volume))
      (Function.update x a y) ≤ φ y * (ENNReal.ofReal Cg ^ 2 * ENNReal.ofReal P) := by
    intro y
    rw [lmarginal_mul_left_of_notMem _ haS φ hGm, Function.update_self]
    gcongr _ * ?_
    have hle : G ≤ fun Y => ENNReal.ofReal Cg ^ 2 * W Y := fun Y => by
      calc G Y = ENNReal.ofReal (f t (Y c₁)) * ENNReal.ofReal (f t (Y c₂)) * (I₁ Y * I₂ Y) := rfl
        _ ≤ (ENNReal.ofReal Cg * ENNReal.ofReal (shearWeight w t (Y c₁))) *
              (ENNReal.ofReal Cg * ENNReal.ofReal (shearWeight w t (Y c₂))) * (I₁ Y * I₂ Y) := by
            gcongr
            · exact hfω _
            · exact hfω _
        _ = ENNReal.ofReal Cg ^ 2 * W Y := by simp only [hWd]; ring
    refine (lmarginal_mono hle _).trans ?_
    rw [lmarginal_const_mul _ _ _ hWm']
    gcongr _ * ?_
    have hGu : GoodEvent 1 e r₀ δ H M Zf t ext (Function.update x a y) :=
      (goodEvent_update_of_notMem haE x y).2 hGx
    have hinj : Function.Injective ![c₁, c₂] := injective_vec_two h21
    have hcard : (Finset.univ.image ![c₁, c₂] ∪ Finset.univ.image ![a, p₂]).card ≤ 4 :=
      (Finset.card_union_le _ _).trans ((add_le_add Finset.card_image_le Finset.card_image_le).trans
        (by simp))
    have hdesc := tree_desc_two h1a h2a hp2
    have hext : ∀ n : Fin 2, ![c₁, c₂] n ∉ ext := by
      intro n; fin_cases n
      · exact h1E
      · exact h2E
    have h := htree N hN H M hR t ht ext (Function.update x a y) hGu 2 (by norm_num) ![c₁, c₂]
      ![a, p₂] (fun _ => Sum.inr (Sum.inl ζ)) (fun _ => src) ![u, u'] (fun _ => 2 * r) hinj hcard hdesc
      hext (fun _ => hsrc) (fun _ => ⟨by positivity, by linarith⟩) (fun n h => by simp at h)
      (fun n ζ' h => by
        simp only [Sum.inr.injEq, Sum.inl.injEq] at h
        subst h
        fin_cases n
        exacts [⟨hζ, (vel_window hu).1, (vel_window hu).2⟩, ⟨hζ, (vel_window hu').1, (vel_window hu').2⟩])
      (fun n h => by simp at h) (Or.inr fun n => by simp)
    have himg := image_vec_two c₁ c₂
    rw [himg] at h
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    exact h
  calc ∫⁻ y, (∫⋯∫⁻_{c₁, c₂}, (fun Y => φ (Y a) * G Y) ∂(fun _ => volume)) (Function.update x a y)
      ≤ ∫⁻ y, φ y * (ENNReal.ofReal Cg ^ 2 * ENNReal.ofReal P) := lintegral_mono hinner
    _ = (∫⁻ y, φ y) * (ENNReal.ofReal Cg ^ 2 * ENNReal.ofReal P) := lintegral_mul_const _ hφm
    _ ≤ (ENNReal.ofReal Cg * ENNReal.ofReal Wm) * (ENNReal.ofReal Cg ^ 2 * ENNReal.ofReal P) := by
        gcongr ?_ * _
        calc ∫⁻ y, φ y ≤ ∫⁻ y, ENNReal.ofReal Cg * ENNReal.ofReal (shearWeight w t y) :=
              lintegral_mono fun y => by
                rw [← ENNReal.ofReal_mul hCg0]
                exact ENNReal.ofReal_le_ofReal (hCg t ht b hb 2 le_rfl y)
          _ = ENNReal.ofReal Cg * ∫⁻ y, ENNReal.ofReal (shearWeight w t y) :=
              lintegral_const_mul _ hωm
          _ = ENNReal.ofReal Cg * ENNReal.ofReal Wm := by
              rw [lintegral_shearWeight_eq hw t, hWm, ENNReal.ofReal_toReal hwint]
    _ = ENNReal.ofReal (Cg ^ 3 * Wm * (Ct * 2 ^ d) ^ 2 * r ^ (2 * d)) := by
        rw [← ENNReal.ofReal_pow hCg0, ← ENNReal.ofReal_mul hCg0, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [hPd]
        ring


include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5 (velocity kind `X̃`, Q-version)d (two shared labels, l.2541-2546).** Endpoint marginal for a pair hit twice:
`∫∫ f σ_t[b]² (a) f(c) 1{hit c a}(u) 1{hit c a}(u') ≤ C r^d`, and `≤ C r^{2d}/|u-u'|^d` for `u ≠ u'`. -/
theorem two_shared_end_vel (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ (ext : Finset (Fin N)) (x : Config d N),
      GoodEvent 1 e r₀ δ H M Zf t ext x →
      ∀ a c : Fin N, c ≠ a → a ∉ ext → c ∉ ext →
      ∀ src : Finset (Fin N), (src \ ext).card ≤ 10 → ∀ ζ : ℝ, ζ ∈ Icc (0 : ℝ) 1 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ u ∈ Icc (max (t - τ₀) 0) t, ∀ u' ∈ Icc (max (t - τ₀) 0) t,
      let J : ℝ≥0∞ := (∫⋯∫⁻_(insert a {c}), (fun Y : Config d N =>
          ENNReal.ofReal (f t (Y a) * KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Y a) ^ 2) *
            (ENNReal.ofReal (f t (Y c)) *
              ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                  (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c a t u) *
                (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                  (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c a t u'))))
        ∂(fun _ => (volume : Measure (Phase d)))) x
      J ≤ ENNReal.ofReal (C * r ^ d) ∧ (u ≠ u' → J ≤ ENNReal.ofReal (C * r ^ (2 * d) / |u - u'| ^ d)) := by
  obtain ⟨τ₀, hτ₀, Ct, hCt, N₀, htwo⟩ := two_hit hd35 K s hs hK2 CK hKb hr w f₀ hw hf₀ T hT f Φ
    hsol Zf hZ χ hχ r₀ hr₀ hr₀d e κ K₀ hκ hαs δ hδ0 hδ1
  obtain ⟨Cg, hCg0, hCg⟩ := dens_regSigma_pow_le hd hs hK2 hKb hr hw hf₀ hsol hZ ha₀ hT
  obtain ⟨CG, LG, hG⟩ := KineticRiesz.Impl.LaneB.Vacuum.glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  set Wm : ℝ := (∫⁻ z : Phase d, ENNReal.ofReal (w z)).toReal with hWm
  have hWm0 : 0 ≤ Wm := ENNReal.toReal_nonneg
  have hwint : ∫⁻ z : Phase d, ENNReal.ofReal (w z) ≠ ⊤ := by
    have hi : Integrable w := by
      refine hw.2.2.2.mono' hw.2.1.continuous.aestronglyMeasurable (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (hw.1 z)]
      have : 0 ≤ ‖z.2‖ ^ 2 * w z := mul_nonneg (sq_nonneg _) (hw.1 z).le
      nlinarith
    exact ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => (hw.1 z).le)).1 hi.2).ne
  refine ⟨τ₀, hτ₀, Cg ^ 2 * Wm * Ct * 2 ^ (2 * d), by positivity, N₀, fun N hN H M hR t ht b hb ext x hGx a c hca
    haE hcE src hsrc ζ hζ r hrp hr1 u hu u' hu' => ?_⟩
  intro J
  have hwin : ∀ v ∈ Icc (max (t - τ₀) 0) t, v ∈ Icc (0 : ℝ) T := fun v hv =>
    ⟨(le_max_right _ _).trans hv.1, hv.2.trans ht.2⟩
  set I₁ : Config d N → ℝ≥0∞ := fun Y => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c a t u) with hI₁d
  set I₂ : Config d N → ℝ≥0∞ := fun Y => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c a t u') with hI₂d
  have hI₁ : Measurable I₁ := measurable_hitVel hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ (shiftRegime_H_pos hR) (alpha d e) (2 * r) src c a ζ ht u
  have hI₂ : Measurable I₂ := measurable_hitVel hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ (shiftRegime_H_pos hR) (alpha d e) (2 * r) src c a ζ ht u'
  have hfc : Continuous (f t) := (hsol.regular t ht).1.continuous
  have hfm : Measurable fun z => ENNReal.ofReal (f t z) := ENNReal.measurable_ofReal.comp hfc.measurable
  obtain ⟨hLa, -⟩ := hG t ht
  have hσm : Measurable fun z => KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) z := by
    unfold KineticRiesz.Impl.LaneB.Vacuum.regSigma
    exact (hLa.continuous.measurable.add_const b).inv
  have hωc : Continuous fun z : Phase d => shearWeight w t z := by
    unfold shearWeight
    exact hw.2.1.continuous.comp (by fun_prop)
  have hωm : Measurable fun z => ENNReal.ofReal (shearWeight w t z) :=
    ENNReal.measurable_ofReal.comp hωc.measurable
  set φ : Phase d → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (f t z * KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) z ^ 2) with hφd
  have hφm : Measurable φ :=
    ENNReal.measurable_ofReal.comp (hfc.measurable.mul (hσm.pow_const 2))
  set G : Config d N → ℝ≥0∞ := fun Y => ENNReal.ofReal (f t (Y c)) * (I₁ Y * I₂ Y) with hGd
  have hGm : Measurable G := (hfm.comp (measurable_pi_apply c)).mul (hI₁.mul hI₂)
  have hFm : Measurable fun Y : Config d N => φ (Y a) * G Y :=
    (hφm.comp (measurable_pi_apply a)).mul hGm
  have haS : a ∉ ({c} : Finset (Fin N)) := by
    simpa only [Finset.mem_singleton] using hca.symm
  have hfω : ∀ z, ENNReal.ofReal (f t z) ≤ ENNReal.ofReal Cg * ENNReal.ofReal (shearWeight w t z) := by
    intro z
    rw [← ENNReal.ofReal_mul hCg0]
    exact ENNReal.ofReal_le_ofReal (by simpa using hCg t ht b hb 0 (by norm_num) z)
  have hφint : ∫⁻ y, φ y ≤ ENNReal.ofReal Cg * ENNReal.ofReal Wm := by
    calc ∫⁻ y, φ y ≤ ∫⁻ y, ENNReal.ofReal Cg * ENNReal.ofReal (shearWeight w t y) :=
          lintegral_mono fun y => by
            rw [← ENNReal.ofReal_mul hCg0]
            exact ENNReal.ofReal_le_ofReal (hCg t ht b hb 2 le_rfl y)
      _ = ENNReal.ofReal Cg * ∫⁻ y, ENNReal.ofReal (shearWeight w t y) := lintegral_const_mul _ hωm
      _ = ENNReal.ofReal Cg * ENNReal.ofReal Wm := by
          rw [lintegral_shearWeight_eq hw t, hWm, ENNReal.ofReal_toReal hwint]
  -- the inner `c`-integral at a fixed `a`-value is `Cg ×` the two-hit integral
  have hinner : ∀ y, (∫⋯∫⁻_{c}, (fun Y => φ (Y a) * G Y) ∂(fun _ => volume)) (Function.update x a y) ≤
      φ y * (ENNReal.ofReal Cg * ∫⁻ z, ENNReal.ofReal (shearWeight w t z) *
        I₁ (Function.update (Function.update x a y) c z) * I₂ (Function.update (Function.update x a y) c z)) := by
    intro y
    rw [lmarginal_mul_left_of_notMem _ haS φ hGm, Function.update_self]
    gcongr _ * ?_
    rw [lmarginal_singleton]
    show ∫⁻ z, G (Function.update (Function.update x a y) c z) ≤ _
    calc ∫⁻ z, G (Function.update (Function.update x a y) c z)
        ≤ ∫⁻ z, ENNReal.ofReal Cg * (ENNReal.ofReal (shearWeight w t z) *
            I₁ (Function.update (Function.update x a y) c z) *
              I₂ (Function.update (Function.update x a y) c z)) := by
          refine lintegral_mono fun z => ?_
          simp only [hGd, Function.update_self]
          calc ENNReal.ofReal (f t z) * (I₁ (Function.update (Function.update x a y) c z) *
                I₂ (Function.update (Function.update x a y) c z))
              ≤ (ENNReal.ofReal Cg * ENNReal.ofReal (shearWeight w t z)) *
                (I₁ (Function.update (Function.update x a y) c z) *
                  I₂ (Function.update (Function.update x a y) c z)) := by gcongr; exact hfω z
            _ = _ := by ring
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hJ : J ≤ ∫⁻ y, φ y * (ENNReal.ofReal Cg * ∫⁻ z, ENNReal.ofReal (shearWeight w t z) *
        I₁ (Function.update (Function.update x a y) c z) *
          I₂ (Function.update (Function.update x a y) c z)) := by
    change (∫⋯∫⁻_(insert a {c}), (fun Y => φ (Y a) * G Y) ∂(fun _ => volume)) x ≤ _
    rw [lmarginal_insert _ hFm haS x]
    exact lintegral_mono hinner
  have hpt : ∀ y, ∫⁻ z, ENNReal.ofReal (shearWeight w t z) *
        I₁ (Function.update (Function.update x a y) c z) *
          I₂ (Function.update (Function.update x a y) c z) ≤ ENNReal.ofReal (Ct * (2 * r) ^ d) ∧
      (u ≠ u' → ∫⁻ z, ENNReal.ofReal (shearWeight w t z) *
        I₁ (Function.update (Function.update x a y) c z) *
          I₂ (Function.update (Function.update x a y) c z) ≤
        ENNReal.ofReal (Ct * (2 * r) ^ (2 * d) / |u - u'| ^ d)) := by
    intro y
    have hGu : GoodEvent 1 e r₀ δ H M Zf t ext (Function.update x a y) :=
      (goodEvent_update_of_notMem haE x y).2 hGx
    exact htwo N hN H M hR t ht ext (Function.update x a y) hGu a c hca.symm hcE src hsrc
      (Sum.inr (Sum.inl ζ)) u u' (2 * r) (by positivity) (by linarith) (by simp)
      (fun ζ' h => by
        simp only [Sum.inr.injEq, Sum.inl.injEq] at h
        subst h
        exact ⟨hζ, (vel_window hu).1, (vel_window hu').1, (vel_window hu).2, (vel_window hu').2⟩)
      (fun h => by simp at h)
  have hfin : ∀ B : ℝ, 0 ≤ B → (∀ y, ∫⁻ z, ENNReal.ofReal (shearWeight w t z) *
        I₁ (Function.update (Function.update x a y) c z) *
          I₂ (Function.update (Function.update x a y) c z) ≤ ENNReal.ofReal B) →
      J ≤ ENNReal.ofReal (Cg ^ 2 * Wm * B) := by
    intro B hB hy
    calc J ≤ _ := hJ
      _ ≤ ∫⁻ y, φ y * (ENNReal.ofReal Cg * ENNReal.ofReal B) :=
          lintegral_mono fun y => by gcongr; exact hy y
      _ = (∫⁻ y, φ y) * (ENNReal.ofReal Cg * ENNReal.ofReal B) := lintegral_mul_const _ hφm
      _ ≤ (ENNReal.ofReal Cg * ENNReal.ofReal Wm) * (ENNReal.ofReal Cg * ENNReal.ofReal B) := by
          gcongr
      _ = ENNReal.ofReal (Cg ^ 2 * Wm * B) := by
          rw [← ENNReal.ofReal_mul hCg0, ← ENNReal.ofReal_mul hCg0, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  constructor
  · refine (hfin _ (by positivity) fun y => (hpt y).1).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_pow]
    have h2 : (2 : ℝ) ^ d ≤ 2 ^ (2 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h0 : 0 ≤ Cg ^ 2 * Wm * Ct * r ^ d := by positivity
    calc Cg ^ 2 * Wm * (Ct * (2 ^ d * r ^ d)) = (Cg ^ 2 * Wm * Ct * r ^ d) * 2 ^ d := by ring
      _ ≤ (Cg ^ 2 * Wm * Ct * r ^ d) * 2 ^ (2 * d) := mul_le_mul_of_nonneg_left h2 h0
      _ = Cg ^ 2 * Wm * Ct * 2 ^ (2 * d) * r ^ d := by ring
  · intro hne
    refine (hfin _ (by positivity) fun y => (hpt y).2 hne).trans (le_of_eq ?_)
    congr 1
    rw [mul_pow]
    ring


include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5 (velocity kind `X̃`, Q-version)e-2 (one shared label, integrated).** Under the law `f_t^{⊗N}`, a two-edge tree rooted at the
score label: `E[σ_t(z_a)² 1{hit c₁a}(u) 1{hit c₂p₂}(u')] ≤ C r^{2d} + b⁻² P(¬ good(ext))`. -/
theorem one_shared_pi_vel (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ a c₁ c₂ p₂ : Fin N, c₁ ≠ a → c₂ ≠ a → c₂ ≠ c₁ → (p₂ = a ∨ p₂ = c₁) →
      a ∉ ext → c₁ ∉ ext → c₂ ∉ ext →
      ∀ src : Finset (Fin N), (src \ ext).card ≤ 10 → ∀ ζ : ℝ, ζ ∈ Icc (0 : ℝ) 1 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ u ∈ Icc (max (t - τ₀) 0) t, ∀ u' ∈ Icc (max (t - τ₀) 0) t,
      ∫⁻ Y, ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Y a) ^ 2) *
            ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c₁ a t u) *
              (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c₂ p₂ t u'))
          ∂densAtN f t N ≤
        ENNReal.ofReal (C * r ^ (2 * d)) +
          ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} := by
  obtain ⟨τ₀, hτ₀, C, hC0, N₀, hend⟩ := one_shared_end_vel hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs
    ha₀ hT δ hδ0 hδ1
  refine ⟨τ₀, hτ₀, C, hC0, N₀, fun N hN H M hR t ht b hb ext a c₁ c₂ p₂ h1a h2a h21 hp2 haE h1E h2E src hsrc ζ hζ r hrp hr1
    u hu u' hu' => ?_⟩
  have := isProbabilityMeasure_densAt hf₀ hsol ht
  have hwin : ∀ v ∈ Icc (max (t - τ₀) 0) t, v ∈ Icc (0 : ℝ) T := fun v hv =>
    ⟨(le_max_right _ _).trans hv.1, hv.2.trans ht.2⟩
  set I₁ : Config d N → ℝ≥0∞ := fun Y => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c₁ a t u) with hI₁d
  set I₂ : Config d N → ℝ≥0∞ := fun Y => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c₂ p₂ t u') with hI₂d
  have hI₁ : Measurable I₁ := measurable_hitVel hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ (shiftRegime_H_pos hR) (alpha d e) (2 * r) src c₁ a ζ ht u
  have hI₂ : Measurable I₂ := measurable_hitVel hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ (shiftRegime_H_pos hR) (alpha d e) (2 * r) src c₂ p₂ ζ ht u'
  obtain ⟨CG, LG, hG⟩ := KineticRiesz.Impl.LaneB.Vacuum.glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  obtain ⟨hLa, -⟩ := hG t ht
  set σ : Phase d → ℝ := fun z => KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) z with hσd
  have hσm : Measurable σ := by
    simp only [hσd, KineticRiesz.Impl.LaneB.Vacuum.regSigma]
    exact (hLa.continuous.measurable.add_const b).inv
  have ha01 : ∀ z, aAt a₀ Zf t z ∈ Icc (0 : ℝ) 1 := fun z => ha₀.2.1 _
  have hσ0 : ∀ z, 0 ≤ σ z := fun z => by
    simp only [hσd, KineticRiesz.Impl.LaneB.Vacuum.regSigma]
    exact inv_nonneg.2 (by linarith [(ha01 z).1])
  have hσb : ∀ z, σ z ≤ b⁻¹ := fun z => by
    simp only [hσd, KineticRiesz.Impl.LaneB.Vacuum.regSigma]
    exact inv_anti₀ hb (by linarith [(ha01 z).1])
  set F : Config d N → ℝ≥0∞ := fun Y => ENNReal.ofReal (σ (Y a) ^ 2) * (I₁ Y * I₂ Y) with hFd
  have hFm : Measurable F :=
    (ENNReal.measurable_ofReal.comp ((hσm.comp (measurable_pi_apply a)).pow_const 2)).mul (hI₁.mul hI₂)
  have hfm : Measurable fun z => ENNReal.ofReal (f t z) :=
    ENNReal.measurable_ofReal.comp (hsol.regular t ht).1.continuous.measurable
  have : SigmaFinite ((volume : Measure (Phase d)).withDensity fun z => ENNReal.ofReal (f t z)) := by
    change SigmaFinite (densAt f t); infer_instance
  show ∫⁻ Y, F Y ∂Measure.pi (fun _ : Fin N => densAt f t) ≤ _
  refine lintegral_pi_le_good_split (fun _ => densAt f t) (insert a {c₁, c₂}) hFm
    (GoodEvent 1 e r₀ δ H M Zf t ext) _ _ (fun x hx => ?_) (fun x => ?_)
  · have haS : a ∉ ({c₁, c₂} : Finset (Fin N)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm h1a, Ne.symm h2a⟩
    have h1S : c₁ ∉ ({c₂} : Finset (Fin N)) := by simpa using h21.symm
    refine le_trans (le_of_eq ?_) (hend N hN H M hR t ht b hb ext x hx a c₁ c₂ p₂ h1a h2a h21 hp2 haE h1E h2E
      src hsrc ζ hζ r hrp hr1 u hu u' hu')
    unfold densAt
    rw [lmarginal_withDensity _ hfm _ hFm]
    congr 1
    funext Y
    rw [Finset.prod_insert haS, Finset.prod_insert h1S, Finset.prod_singleton]
    simp only [hFd, hσd]
    rw [ENNReal.ofReal_mul' (sq_nonneg _)]
    ring
  · refine (lmarginal_mono (fun Y => ?_) x).trans (le_of_eq (lmarginal_const_prob _ _ _ x))
    simp only [hFd]
    calc ENNReal.ofReal (σ (Y a) ^ 2) * (I₁ Y * I₂ Y) ≤ ENNReal.ofReal (b⁻¹ ^ 2) * (1 * 1) := by
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hσ0 _) (hσb _) 2))
            (mul_le_mul' (indicator_one_le _ _) (indicator_one_le _ _))
      _ = ENNReal.ofReal (b⁻¹ ^ 2) := by rw [mul_one, mul_one]


include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5 (velocity kind `X̃`, Q-version)e-2 (two shared labels, integrated).** `E[σ_t(z_a)² 1{hit ca}(u) 1{hit ca}(u')] ≤ C r^d + b⁻² P(bad)`,
and `≤ C r^{2d}/|u-u'|^d + b⁻² P(bad)` for `u ≠ u'`. -/
theorem two_shared_pi_vel (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ a c : Fin N, c ≠ a → a ∉ ext → c ∉ ext →
      ∀ src : Finset (Fin N), (src \ ext).card ≤ 10 → ∀ ζ : ℝ, ζ ∈ Icc (0 : ℝ) 1 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ u ∈ Icc (max (t - τ₀) 0) t, ∀ u' ∈ Icc (max (t - τ₀) 0) t,
      let J : ℝ≥0∞ := ∫⁻ Y, ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Y a) ^ 2) *
            ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c a t u) *
              (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c a t u'))
          ∂densAtN f t N
      let Bad : ℝ≥0∞ := ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y}
      J ≤ ENNReal.ofReal (C * r ^ d) + Bad ∧
        (u ≠ u' → J ≤ ENNReal.ofReal (C * r ^ (2 * d) / |u - u'| ^ d) + Bad) := by
  obtain ⟨τ₀, hτ₀, C, hC0, N₀, hend⟩ := two_shared_end_vel hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs
    ha₀ hT δ hδ0 hδ1
  refine ⟨τ₀, hτ₀, C, hC0, N₀, fun N hN H M hR t ht b hb ext a c hca haE hcE src hsrc ζ hζ r hrp hr1 u hu u' hu' => ?_⟩
  intro J Bad
  have := isProbabilityMeasure_densAt hf₀ hsol ht
  have hwin : ∀ v ∈ Icc (max (t - τ₀) 0) t, v ∈ Icc (0 : ℝ) T := fun v hv =>
    ⟨(le_max_right _ _).trans hv.1, hv.2.trans ht.2⟩
  set I₁ : Config d N → ℝ≥0∞ := fun Y => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c a t u) with hI₁d
  set I₂ : Config d N → ℝ≥0∞ := fun Y => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c a t u') with hI₂d
  have hI₁ : Measurable I₁ := measurable_hitVel hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ (shiftRegime_H_pos hR) (alpha d e) (2 * r) src c a ζ ht u
  have hI₂ : Measurable I₂ := measurable_hitVel hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ (shiftRegime_H_pos hR) (alpha d e) (2 * r) src c a ζ ht u'
  obtain ⟨CG, LG, hG⟩ := KineticRiesz.Impl.LaneB.Vacuum.glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  obtain ⟨hLa, -⟩ := hG t ht
  set σ : Phase d → ℝ := fun z => KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) z with hσd
  have hσm : Measurable σ := by
    simp only [hσd, KineticRiesz.Impl.LaneB.Vacuum.regSigma]
    exact (hLa.continuous.measurable.add_const b).inv
  have ha01 : ∀ z, aAt a₀ Zf t z ∈ Icc (0 : ℝ) 1 := fun z => ha₀.2.1 _
  have hσ0 : ∀ z, 0 ≤ σ z := fun z => by
    simp only [hσd, KineticRiesz.Impl.LaneB.Vacuum.regSigma]
    exact inv_nonneg.2 (by linarith [(ha01 z).1])
  have hσb : ∀ z, σ z ≤ b⁻¹ := fun z => by
    simp only [hσd, KineticRiesz.Impl.LaneB.Vacuum.regSigma]
    exact inv_anti₀ hb (by linarith [(ha01 z).1])
  set F : Config d N → ℝ≥0∞ := fun Y => ENNReal.ofReal (σ (Y a) ^ 2) * (I₁ Y * I₂ Y) with hFd
  have hFm : Measurable F :=
    (ENNReal.measurable_ofReal.comp ((hσm.comp (measurable_pi_apply a)).pow_const 2)).mul (hI₁.mul hI₂)
  have hfm : Measurable fun z => ENNReal.ofReal (f t z) :=
    ENNReal.measurable_ofReal.comp (hsol.regular t ht).1.continuous.measurable
  have : SigmaFinite ((volume : Measure (Phase d)).withDensity fun z => ENNReal.ofReal (f t z)) := by
    change SigmaFinite (densAt f t); infer_instance
  have haS : a ∉ ({c} : Finset (Fin N)) := by simpa using hca.symm
  have hJ : J = ∫⁻ Y, F Y ∂Measure.pi (fun _ : Fin N => densAt f t) := rfl
  have hmarg : ∀ x, (∫⋯∫⁻_(insert a {c}), F ∂(fun _ => densAt f t)) x =
      (∫⋯∫⁻_(insert a {c}), (fun Y : Config d N =>
          ENNReal.ofReal (f t (Y a) * KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Y a) ^ 2) *
            (ENNReal.ofReal (f t (Y c)) * (I₁ Y * I₂ Y))) ∂(fun _ => (volume : Measure (Phase d)))) x := by
    intro x
    unfold densAt
    rw [lmarginal_withDensity _ hfm _ hFm]
    congr 2
    funext Y
    rw [Finset.prod_insert haS, Finset.prod_singleton]
    simp only [hFd, hσd]
    rw [ENNReal.ofReal_mul' (sq_nonneg _)]
    ring
  have hBd : ∀ x, (∫⋯∫⁻_(insert a {c}), F ∂(fun _ => densAt f t)) x ≤ ENNReal.ofReal (b⁻¹ ^ 2) := by
    intro x
    refine (lmarginal_mono (fun Y => ?_) x).trans (le_of_eq (lmarginal_const_prob _ _ _ x))
    simp only [hFd]
    calc ENNReal.ofReal (σ (Y a) ^ 2) * (I₁ Y * I₂ Y) ≤ ENNReal.ofReal (b⁻¹ ^ 2) * (1 * 1) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hσ0 _) (hσb _) 2))
            (mul_le_mul' (indicator_one_le _ _) (indicator_one_le _ _))
      _ = ENNReal.ofReal (b⁻¹ ^ 2) := by rw [mul_one, mul_one]
  constructor
  · rw [hJ]
    exact lintegral_pi_le_good_split (fun _ => densAt f t) (insert a {c}) hFm
      (GoodEvent 1 e r₀ δ H M Zf t ext) _ _ (fun x hx => (hmarg x).trans_le
        (hend N hN H M hR t ht b hb ext x hx a c hca haE hcE src hsrc ζ hζ r hrp hr1 u hu u' hu').1) hBd
  · intro hne
    rw [hJ]
    exact lintegral_pi_le_good_split (fun _ => densAt f t) (insert a {c}) hFm
      (GoodEvent 1 e r₀ δ H M Zf t ext) _ _ (fun x hx => (hmarg x).trans_le
        ((hend N hN H M hR t ht b hb ext x hx a c hca haE hcE src hsrc ζ hζ r hrp hr1 u hu u' hu').2 hne)) hBd


include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5 (velocity kind `X̃`, Q-version)e-3 (K1).** One shared label between the pairs `(i,j)` and `(k,l)`, score weight at `i`:
`E[σ_t(z_i)² 1{hit ij}(u) 1{hit kl}(u')] ≤ C r^{2d} + b⁻² P(bad)` (the four shared-label configurations). -/
theorem one_shared_pair_vel (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ i j k l : Fin N, i ≠ j → k ≠ l → (k = i ∨ k = j ∨ l = i ∨ l = j) →
      ¬ ((k = i ∧ l = j) ∨ (k = j ∧ l = i)) →
      i ∉ ext → j ∉ ext → k ∉ ext → l ∉ ext →
      ∀ src : Finset (Fin N), (src \ ext).card ≤ 10 → ∀ ζ : ℝ, ζ ∈ Icc (0 : ℝ) 1 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ u ∈ Icc (max (t - τ₀) 0) t, ∀ u' ∈ Icc (max (t - τ₀) 0) t,
      ∫⁻ Y, ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Y i) ^ 2) *
            ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y i j t u) *
              (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y k l t u'))
          ∂densAtN f t N ≤
        ENNReal.ofReal (C * r ^ (2 * d)) +
          ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} := by
  obtain ⟨τ₀, hτ₀, C, hC0, N₀, h1⟩ := one_shared_pi_vel hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs
    ha₀ hT δ hδ0 hδ1
  refine ⟨τ₀, hτ₀, C, hC0, N₀, fun N hN H M hR t ht b hb ext i j k l hij hkl hsh hnot hiE hjE hkE hlE src hsrc ζ hζ r hrp
    hr1 u hu u' hu' => ?_⟩
  rcases hsh with h | h | h | h <;> subst h
  · -- k = i: a = k, c₁ = j, c₂ = l, p₂ = k
    have hlj : l ≠ j := fun h => hnot (Or.inl ⟨rfl, h⟩)
    refine (le_of_eq (lintegral_congr fun Y => ?_)).trans (h1 N hN H M hR t ht b hb ext k j l k hij.symm
      hkl.symm hlj (Or.inl rfl) hiE hjE hlE src hsrc ζ hζ r hrp hr1 u hu u' hu')
    rw [ind_hitDiff_swap src _ Y j k t u, ind_hitDiff_swap src _ Y l k t u']
  · -- k = j: a = i, c₁ = k, c₂ = l, p₂ = k
    have hli : l ≠ i := fun h => hnot (Or.inr ⟨rfl, h⟩)
    refine (le_of_eq (lintegral_congr fun Y => ?_)).trans (h1 N hN H M hR t ht b hb ext i k l k hij.symm
      hli hkl.symm (Or.inr rfl) hiE hjE hlE src hsrc ζ hζ r hrp hr1 u hu u' hu')
    rw [ind_hitDiff_swap src _ Y k i t u, ind_hitDiff_swap src _ Y l k t u']
  · -- l = i: a = l, c₁ = j, c₂ = k, p₂ = l
    have hkj : k ≠ j := fun h => hnot (Or.inr ⟨h, rfl⟩)
    refine (le_of_eq (lintegral_congr fun Y => ?_)).trans (h1 N hN H M hR t ht b hb ext l j k l hij.symm
      hkl hkj (Or.inl rfl) hiE hjE hkE src hsrc ζ hζ r hrp hr1 u hu u' hu')
    rw [ind_hitDiff_swap src _ Y j l t u]
  · -- l = j: a = i, c₁ = l, c₂ = k, p₂ = l
    have hki : k ≠ i := fun h => hnot (Or.inl ⟨h, rfl⟩)
    refine (le_of_eq (lintegral_congr fun Y => ?_)).trans (h1 N hN H M hR t ht b hb ext i l k l hij.symm
      hki hkl (Or.inr rfl) hiE hjE hkE src hsrc ζ hζ r hrp hr1 u hu u' hu')
    rw [ind_hitDiff_swap src _ Y l i t u]



include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5 (velocity kind `X̃`, Q-version)e-3 (two shared labels, fixed times).** For `{k,l} = {i,j}` and a score label `m ∈ {i,j}`:
`E[σ_t(z_m)² 1{hit ij}(u) 1{hit kl}(u')] ≤ min(C r^d, C r^d r^d/|u'-u|^d) + b⁻² P(bad)` for `u ≠ u'`. -/
theorem two_shared_pair_vel (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ i j k l m : Fin N, i ≠ j → ((k = i ∧ l = j) ∨ (k = j ∧ l = i)) → (m = i ∨ m = j) →
      i ∉ ext → j ∉ ext →
      ∀ src : Finset (Fin N), (src \ ext).card ≤ 10 → ∀ ζ : ℝ, ζ ∈ Icc (0 : ℝ) 1 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ u ∈ Icc (max (t - τ₀) 0) t, ∀ u' ∈ Icc (max (t - τ₀) 0) t, u ≠ u' →
      ∫⁻ Y, ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Y m) ^ 2) *
            ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y i j t u) *
              (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y k l t u'))
          ∂densAtN f t N ≤
        ENNReal.ofReal (min (C * r ^ d) (C * r ^ d * r ^ d / |u' - u| ^ d)) +
          ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} := by
  obtain ⟨τ₀, hτ₀, C, hC0, N₀, h2⟩ := two_shared_pi_vel hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs
    ha₀ hT δ hδ0 hδ1
  refine ⟨τ₀, hτ₀, C, hC0, N₀, fun N hN H M hR t ht b hb ext i j k l m hij hq hm hiE hjE src hsrc ζ hζ r hrp hr1
    u hu u' hu' hne => ?_⟩
  have hker : C * r ^ (2 * d) / |u - u'| ^ d = C * r ^ d * r ^ d / |u' - u| ^ d := by
    rw [abs_sub_comm, two_mul, pow_add, mul_assoc]
  -- `key a c`: the bound for score label `a` and the pair `(c,a)` at both times
  have key : ∀ a c : Fin N, c ≠ a → a ∉ ext → c ∉ ext →
      ∫⁻ Y, ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Y a) ^ 2) *
            ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c a t u) *
              (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c a t u'))
          ∂densAtN f t N ≤
        ENNReal.ofReal (min (C * r ^ d) (C * r ^ d * r ^ d / |u' - u| ^ d)) +
          ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} := by
    intro a c hca haE hcE
    have hb2 := h2 N hN H M hR t ht b hb ext a c hca haE hcE src hsrc ζ hζ r hrp hr1 u hu u' hu'
    rcases le_total (C * r ^ d) (C * r ^ d * r ^ d / |u' - u| ^ d) with hle | hle
    · rw [min_eq_left hle]
      exact hb2.1
    · rw [min_eq_right hle, ← hker]
      exact hb2.2 hne
  rcases hq with ⟨hk, hl⟩ | ⟨hk, hl⟩ <;> rcases hm with hm | hm <;> subst k l m
  · -- (k,l) = (i,j), m = i: a = i, c = j
    refine (le_of_eq (lintegral_congr fun Y => ?_)).trans (key i j hij.symm hiE hjE)
    rw [ind_hitDiff_swap src _ Y j i t u, ind_hitDiff_swap src _ Y j i t u']
  · -- (k,l) = (i,j), m = j: a = j, c = i
    exact key j i hij hjE hiE
  · -- (k,l) = (j,i), m = i: a = i, c = j
    refine (le_of_eq (lintegral_congr fun Y => ?_)).trans (key i j hij.symm hiE hjE)
    rw [ind_hitDiff_swap src _ Y j i t u]
  · -- (k,l) = (j,i), m = j: a = j, c = i
    refine (le_of_eq (lintegral_congr fun Y => ?_)).trans (key j i hij hjE hiE)
    rw [ind_hitDiff_swap src _ Y i j t u']


include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ in
/-- **G5e-1 (Q-version).** Product of two `Q^{col}` hit majorants (l.2519-2523): with `‖A‖ ≤ Ab` for both
pairs and the score weights transported to time `t`, `|Q_p| |Q_q| ≤ (c Ab)² σ_t(z_{s(p)}) σ_t(z_{s(q)})
∫∫ 1{hit_p(u)} 1{hit_q(u')}`, `s(p)` the score label of the pair. -/
theorem qPair_mul_le_hit {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) :
    ∃ Cσ : ℝ, 0 ≤ Cσ ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ (r₀ M δ H α r b h u₀ t ζ Ab : ℝ) (N : ℕ)
      (keep I₂ : Finset (Fin N)) (ξ : ℝ → ℝ) (P : ℝ → Phase d → Pos d →L[ℝ] Pos d)
      (Achoice scoreAt orient : Bool) (Z : Config d N) (i j k l : Fin N),
      0 < r → r ≤ 1 / 2 → 0 < b → 0 ≤ h → 1 < (N : ℝ) → (∀ u, |ξ u| ≤ 1) → (∀ u z, ‖P u z‖ ≤ 1) →
      t ∈ Icc (0 : ℝ) T → 0 ≤ u₀ → u₀ ≤ t →
      ‖Afield K χ r₀ M δ H α f Zf I₂ Z i j t Achoice‖ ≤ Ab →
      ‖Afield K χ r₀ M δ H α f Zf I₂ Z k l t Achoice‖ ≤ Ab →
      ENNReal.ofReal |qPair K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient I₂ Z i j| *
          ENNReal.ofReal |qPair K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient I₂
            Z k l| ≤
        ENNReal.ofReal ((h / ((N : ℝ) - 1) * (Cσ * (A * r ^ (-(1 + s + 1)))) * Ab) ^ 2) *
          (ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t)
              (Z (if scoreAt then i else j))) *
            ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t)
              (Z (if scoreAt then k else l)))) *
          ∫⁻ u in Ioc u₀ t, ∫⁻ u' in Ioc u₀ t,
            (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H α f Zf keep (Sum.inr (Sum.inl ζ)) Z i j t u) *
              (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H α f Zf keep (Sum.inr (Sum.inl ζ)) Z k l t u') := by
  obtain ⟨Cσ, hCσ, A, hA0, hhit⟩ := qPair_le_hit hd hs hK2 hKb hr hχ hw hf₀ hsol hZ ha₀ hT hψ
  refine ⟨Cσ, hCσ, A, hA0, fun r₀ M δ H α r b h u₀ t ζ Ab N keep I₂ ξ P Achoice scoreAt orient Z i j k l
    hr0 hr1 hb hh hN hξ hP ht hu₀ hu₀t hA1 hA2 => ?_⟩
  set c : ℝ := h / ((N : ℝ) - 1) * (Cσ * (A * r ^ (-(1 + s + 1)))) with hc
  have hc0 : 0 ≤ c := by
    have hN0 : (0 : ℝ) ≤ h / ((N : ℝ) - 1) := div_nonneg hh (by linarith)
    exact mul_nonneg hN0 (mul_nonneg hCσ (mul_nonneg hA0 (Real.rpow_nonneg hr0.le _)))
  have hAb : 0 ≤ Ab := (norm_nonneg _).trans hA1
  set Ip : ℝ → ℝ≥0∞ := fun u => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H α f Zf keep (Sum.inr (Sum.inl ζ)) Z i j t u) with hIp
  set Iq : ℝ → ℝ≥0∞ := fun u => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H α f Zf keep (Sum.inr (Sum.inl ζ)) Z k l t u) with hIq
  have hwin : ∀ u ∈ Ioc u₀ t, u ∈ Icc (0 : ℝ) T := fun u hu =>
    ⟨hu₀.trans hu.1.le, hu.2.trans ht.2⟩
  have htr : ∀ (m : Fin N) (I : ℝ → ℝ≥0∞),
      ∫⁻ u in Ioc u₀ t, ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf u)
          (flowAt Zf u t (Z m))) * I u =
        ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Z m)) *
          ∫⁻ u in Ioc u₀ t, I u := by
    intro m I
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
    simp only [KineticRiesz.Impl.LaneB.Vacuum.regSigma]
    rw [aAt_flowAt hd hs hK2 hKb hr hw hsol hZ (hwin u hu) ht]
  have h1 := hhit r₀ M δ H α r b h u₀ t ζ N keep I₂ ξ P Achoice scoreAt orient Z i j hr0 hr1 hb hh hN hξ hP
    ht hu₀ hu₀t
  have h2 := hhit r₀ M δ H α r b h u₀ t ζ N keep I₂ ξ P Achoice scoreAt orient Z k l hr0 hr1 hb hh hN hξ hP
    ht hu₀ hu₀t
  rw [htr _ Ip] at h1
  rw [htr _ Iq] at h2
  have hcA : ∀ x : ℝ, x ≤ Ab → ENNReal.ofReal (c * x) ≤ ENNReal.ofReal (c * Ab) := fun x hx =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hx hc0)
  have hfinq : ∫⁻ u in Ioc u₀ t, Iq u ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Ioc u₀ t, (1 : ℝ≥0∞)) ?_ (lintegral_mono fun u => indicator_one_le _ _)
    rw [setLIntegral_const, one_mul, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hprod : (∫⁻ u in Ioc u₀ t, Ip u) * (∫⁻ u in Ioc u₀ t, Iq u) =
      ∫⁻ u in Ioc u₀ t, ∫⁻ u' in Ioc u₀ t, Ip u * Iq u' := by
    rw [← lintegral_mul_const' _ _ hfinq]
    refine lintegral_congr fun u => ?_
    rw [lintegral_const_mul' _ _ (ne_top_of_le_ne_top ENNReal.one_ne_top (indicator_one_le _ _))]
  calc ENNReal.ofReal |qPair K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient I₂ Z i j| *
        ENNReal.ofReal |qPair K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient I₂ Z k l|
      ≤ (ENNReal.ofReal (c * Ab) * (ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t)
              (Z (if scoreAt then i else j))) * ∫⁻ u in Ioc u₀ t, Ip u)) *
          (ENNReal.ofReal (c * Ab) * (ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t)
              (Z (if scoreAt then k else l))) * ∫⁻ u in Ioc u₀ t, Iq u)) :=
        mul_le_mul' (h1.trans (mul_le_mul' (hcA _ hA1) le_rfl)) (h2.trans (mul_le_mul' (hcA _ hA2) le_rfl))
    _ = ENNReal.ofReal ((c * Ab) ^ 2) *
          (ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t)
              (Z (if scoreAt then i else j))) *
            ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t)
              (Z (if scoreAt then k else l)))) *
          ((∫⁻ u in Ioc u₀ t, Ip u) * (∫⁻ u in Ioc u₀ t, Iq u)) := by
        rw [sq, ENNReal.ofReal_mul (mul_nonneg hc0 hAb)]; ring
    _ = _ := by rw [hprod]


include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5e-3 (K1, velocity kind, any score label of the first pair).** As `one_shared_pair_vel`, with the
score weight at `m ∈ {i, j}` (hit indicators are symmetric in the pair). -/
theorem one_shared_pair_vel' (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ i j k l m : Fin N, i ≠ j → k ≠ l → (k = i ∨ k = j ∨ l = i ∨ l = j) →
      ¬ ((k = i ∧ l = j) ∨ (k = j ∧ l = i)) → (m = i ∨ m = j) →
      i ∉ ext → j ∉ ext → k ∉ ext → l ∉ ext →
      ∀ src : Finset (Fin N), (src \ ext).card ≤ 10 → ∀ ζ : ℝ, ζ ∈ Icc (0 : ℝ) 1 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ u ∈ Icc (max (t - τ₀) 0) t, ∀ u' ∈ Icc (max (t - τ₀) 0) t,
      ∫⁻ Y, ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Y m) ^ 2) *
            ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y i j t u) *
              (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y k l t u'))
          ∂densAtN f t N ≤
        ENNReal.ofReal (C * r ^ (2 * d)) +
          ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} := by
  obtain ⟨τ₀, hτ₀, C, hC0, N₀, h1⟩ := one_shared_pair_vel hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35
    hr₀d hκ hαs ha₀ hT δ hδ0 hδ1
  refine ⟨τ₀, hτ₀, C, hC0, N₀, fun N hN H M hR t ht b hb ext i j k l m hij hkl hsh hnot hm hiE hjE hkE hlE
    src hsrc ζ hζ r hrp hr1 u hu u' hu' => ?_⟩
  rcases hm with hm | hm <;> subst m
  · exact h1 N hN H M hR t ht b hb ext i j k l hij hkl hsh hnot hiE hjE hkE hlE src hsrc ζ hζ r hrp hr1
      u hu u' hu'
  · have hsh' : k = j ∨ k = i ∨ l = j ∨ l = i := by
      rcases hsh with h' | h' | h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inl h'
      · exact Or.inr (Or.inr (Or.inr h'))
      · exact Or.inr (Or.inr (Or.inl h'))
    have hnot' : ¬ ((k = j ∧ l = i) ∨ (k = i ∧ l = j)) := by
      rintro (h' | h')
      · exact hnot (Or.inr h')
      · exact hnot (Or.inl h')
    refine (le_of_eq (lintegral_congr fun Y => ?_)).trans (h1 N hN H M hR t ht b hb ext j i k l hij.symm hkl
      hsh' hnot' hjE hiE hkE hlE src hsrc ζ hζ r hrp hr1 u hu u' hu')
    rw [ind_hitDiff_swap src _ Y j i t u]

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5e-3 (c), Q-version, one shared label (l.2519-2541).** For `Q^{col}` pairs `(i,j)`, `(k,l)` sharing
exactly one label, all outside `ext`, window `t - u₀ ≤ τ₀`, `‖A‖ ≤ Ab`:
`E|Q_{ij} Q_{kl}| ≤ (c Ab)² |t-u₀|² · 2 (C r^{2d} + b⁻² P(¬ good(ext)))`, `c = h (N-1)⁻¹ Cσ ‖∇K_r‖_∞`. -/
theorem qPair_pair_one_shared (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ Cσ : ℝ, 0 ≤ Cσ ∧ ∃ A : ℝ, 0 ≤ A ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ,
      ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ i j k l : Fin N, i ≠ j → k ≠ l → (k = i ∨ k = j ∨ l = i ∨ l = j) →
      ¬ ((k = i ∧ l = j) ∨ (k = j ∧ l = i)) →
      i ∉ ext → j ∉ ext → k ∉ ext → l ∉ ext →
      ∀ src : Finset (Fin N), (src \ ext).card ≤ 10 → ∀ ζ : ℝ, ζ ∈ Icc (0 : ℝ) 1 →
      ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      ∀ h : ℝ, 0 ≤ h → ∀ ξ : ℝ → ℝ, (∀ u, |ξ u| ≤ 1) →
      ∀ P : ℝ → Phase d → Pos d →L[ℝ] Pos d, (∀ u z, ‖P u z‖ ≤ 1) →
      ∀ (I₂ : Finset (Fin N)) (Achoice scoreAt orient : Bool) (Ab : ℝ),
      (∀ (Z : Config d N) (m n : Fin N), ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Z m n t Achoice‖ ≤ Ab) →
      ∀ u₀ : ℝ, max (t - τ₀) 0 ≤ u₀ → u₀ ≤ t →
      ∫⁻ Y, ENNReal.ofReal |qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ Y i j| *
          ENNReal.ofReal |qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ Y k l|
          ∂densAtN f t N ≤
        ENNReal.ofReal ((h / ((N : ℝ) - 1) * (Cσ * (A * r ^ (-(1 + s + 1)))) * Ab) ^ 2) *
          ENNReal.ofReal (t - u₀) ^ 2 *
          (2 * (ENNReal.ofReal (C * r ^ (2 * d)) +
            ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y})) := by
  obtain ⟨Cσ, hCσ, A, hA0, hmul⟩ := qPair_mul_le_hit hd hs hK2 hKb hr hχ hw hf₀ hsol hZ ha₀ hT hψ
  obtain ⟨τ₀, hτ₀, C, hC0, N₀, hK1⟩ := one_shared_pair_vel' hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs
    ha₀ hT δ hδ0 hδ1
  refine ⟨τ₀, hτ₀, Cσ, hCσ, A, hA0, C, hC0, max N₀ 2, fun N hN H M hR t ht b hb ext i j k l hij hkl hsh hnot hiE hjE hkE
    hlE src hsrc ζ hζ r hrp hr1 h hh ξ hξ P hP I₂ Achoice scoreAt orient Ab hAb u₀ hu₀ hu₀t => ?_⟩
  have hN₀ : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 < (N : ℝ) := by
    have : (2 : ℕ) ≤ N := (le_max_right _ _).trans hN
    exact_mod_cast (by omega : 1 < N)
  have := isProbabilityMeasure_densAt hf₀ hsol ht
  have hSF : SFinite (densAtN f t N) := by unfold densAtN; infer_instance
  set c : ℝ := h / ((N : ℝ) - 1) * (Cσ * (A * r ^ (-(1 + s + 1)))) * Ab with hc
  set W : Set ℝ := Ioc u₀ t with hWd
  set B : ℝ≥0∞ := ENNReal.ofReal (C * r ^ (2 * d)) +
    ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} with hBd
  have hW : ∀ u ∈ W, u ∈ Icc (max (t - τ₀) 0) t := fun u hu => ⟨hu₀.trans hu.1.le, hu.2⟩
  have hW0 : ∀ u ∈ W, u ∈ Icc (0 : ℝ) T := fun u hu =>
    ⟨(le_max_right _ _).trans (hW u hu).1, hu.2.trans ht.2⟩
  obtain ⟨G₁, hG₁m, hG₁⟩ : ∃ G : ℝ × Config d N → ℝ≥0∞, Measurable G ∧ ∀ u ∈ Icc (0 : ℝ) T,
      ∀ Y : Config d N, (Metric.closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
        (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y i j t u) = G (u, Y) :=
    ⟨_, measurable_hitVel_joint hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ (shiftRegime_H_pos hR)
      (alpha d e) (2 * r) src i j ζ ht, fun _ _ _ => rfl⟩
  obtain ⟨G₂, hG₂m, hG₂⟩ : ∃ G : ℝ × Config d N → ℝ≥0∞, Measurable G ∧ ∀ u ∈ Icc (0 : ℝ) T,
      ∀ Y : Config d N, (Metric.closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
        (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y k l t u) = G (u, Y) :=
    ⟨_, measurable_hitVel_joint hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ (shiftRegime_H_pos hR)
      (alpha d e) (2 * r) src k l ζ ht, fun _ _ _ => rfl⟩
  obtain ⟨CG, LG, hG⟩ := KineticRiesz.Impl.LaneB.Vacuum.glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  obtain ⟨hLa, -⟩ := hG t ht
  set σ : Phase d → ℝ := fun z => KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) z with hσd
  have hσm : Measurable σ := by
    simp only [hσd, KineticRiesz.Impl.LaneB.Vacuum.regSigma]
    exact (hLa.continuous.measurable.add_const b).inv
  have ha01 : ∀ z, aAt a₀ Zf t z ∈ Icc (0 : ℝ) 1 := fun z => ha₀.2.1 _
  have hσ0 : ∀ z, 0 ≤ σ z := fun z => by
    simp only [hσd, KineticRiesz.Impl.LaneB.Vacuum.regSigma]
    exact inv_nonneg.2 (by linarith [(ha01 z).1])
  set sw : Config d N → ℝ≥0∞ := fun Y => ENNReal.ofReal (σ (Y (if scoreAt then i else j)) ^ 2) + ENNReal.ofReal (σ (Y (if scoreAt then k else l)) ^ 2)
    with hswd
  have hswm : Measurable sw :=
    (ENNReal.measurable_ofReal.comp ((hσm.comp (measurable_pi_apply (if scoreAt then i else j))).pow_const 2)).add
      (ENNReal.measurable_ofReal.comp ((hσm.comp (measurable_pi_apply (if scoreAt then k else l))).pow_const 2))
  set F : Config d N → ℝ → ℝ → ℝ≥0∞ := fun Y u u' => sw Y * (G₁ (u, Y) * G₂ (u', Y)) with hFd
  have hFm : Measurable fun q : (Config d N × ℝ) × ℝ => F q.1.1 q.1.2 q.2 :=
    (hswm.comp (measurable_fst.comp measurable_fst)).mul
      ((hG₁m.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))).mul
        (hG₂m.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))))
  -- pointwise bound
  have hpt : ∀ Y : Config d N,
      ENNReal.ofReal |qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ Y i j| *
          ENNReal.ofReal |qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ Y k l| ≤
        ENNReal.ofReal (c ^ 2) * ∫⁻ u in W, ∫⁻ u' in W, F Y u u' := by
    intro Y
    refine (hmul r₀ M δ H (alpha d e) r b h u₀ t ζ Ab N src I₂ ξ P Achoice scoreAt orient Y i j k l hrp hr1 hb hh
      hN1 hξ hP ht ((le_max_right _ _).trans hu₀) hu₀t (hAb Y i j) (hAb Y k l)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ?_
    have hsw : sw Y ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
    have hrw : ∫⁻ u in W, ∫⁻ u' in W, F Y u u' = sw Y * ∫⁻ u in W, ∫⁻ u' in W, G₁ (u, Y) * G₂ (u', Y) := by
      rw [← lintegral_const_mul' _ _ hsw]
      refine lintegral_congr fun u => ?_
      rw [← lintegral_const_mul' _ _ hsw]
    rw [hrw]
    refine mul_le_mul' (ofReal_mul_le_sq_add_sq (hσ0 _) _) (le_of_eq ?_)
    refine setLIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
    refine setLIntegral_congr_fun measurableSet_Ioc (fun u' hu' => ?_)
    rw [hG₁ u (hW0 u hu) Y, hG₂ u' (hW0 u' hu') Y]
  -- the integrated bound for fixed times
  have hin : ∀ u ∈ W, ∀ u' ∈ W, ∫⁻ Y, F Y u u' ∂densAtN f t N ≤ 2 * B := by
    intro u hu u' hu'
    have e1 : ∀ Y, G₁ (u, Y) = (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
        (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y i j t u) :=
      fun Y => (hG₁ u (hW0 u hu) Y).symm
    have e2 : ∀ Y, G₂ (u', Y) = (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
        (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y k l t u') :=
      fun Y => (hG₂ u' (hW0 u' hu') Y).symm
    have hm1 : Measurable fun Y : Config d N => ENNReal.ofReal (σ (Y (if scoreAt then i else j)) ^ 2) * (G₁ (u, Y) * G₂ (u', Y)) :=
      (ENNReal.measurable_ofReal.comp ((hσm.comp (measurable_pi_apply (if scoreAt then i else j))).pow_const 2)).mul
        ((hG₁m.comp (measurable_const.prodMk measurable_id)).mul
          (hG₂m.comp (measurable_const.prodMk measurable_id)))
    have hsplit : ∫⁻ Y, F Y u u' ∂densAtN f t N =
        ∫⁻ Y, ENNReal.ofReal (σ (Y (if scoreAt then i else j)) ^ 2) * (G₁ (u, Y) * G₂ (u', Y)) ∂densAtN f t N +
          ∫⁻ Y, ENNReal.ofReal (σ (Y (if scoreAt then k else l)) ^ 2) * (G₂ (u', Y) * G₁ (u, Y)) ∂densAtN f t N := by
      rw [← lintegral_add_left hm1]
      refine lintegral_congr fun Y => ?_
      simp only [hFd, hswd]
      ring
    have hsh' : i = k ∨ i = l ∨ j = k ∨ j = l := by
      rcases hsh with h' | h' | h' | h'
      · exact Or.inl h'.symm
      · exact Or.inr (Or.inr (Or.inl h'.symm))
      · exact Or.inr (Or.inl h'.symm)
      · exact Or.inr (Or.inr (Or.inr h'.symm))
    have hnot' : ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hnot (Or.inl ⟨h1.symm, h2.symm⟩)
      · exact hnot (Or.inr ⟨h2.symm, h1.symm⟩)
    have b1 := hK1 N hN₀ H M hR t ht b hb ext i j k l (if scoreAt then i else j) hij hkl hsh hnot
      (by cases scoreAt <;> simp) hiE hjE hkE hlE src hsrc ζ hζ r hrp
      (by linarith) u (hW u hu) u' (hW u' hu')
    have b2 := hK1 N hN₀ H M hR t ht b hb ext k l i j (if scoreAt then k else l) hkl hij hsh' hnot'
      (by cases scoreAt <;> simp) hkE hlE hiE hjE src hsrc ζ hζ r hrp
      (by linarith) u' (hW u' hu') u (hW u hu)
    rw [hsplit, two_mul]
    refine add_le_add ?_ ?_
    · simp only [e1, e2]
      exact b1
    · simp only [e1, e2]
      exact b2
  -- Tonelli
  have hswap : ∫⁻ Y, (∫⁻ u in W, ∫⁻ u' in W, F Y u u') ∂densAtN f t N =
      ∫⁻ u in W, ∫⁻ u' in W, ∫⁻ Y, F Y u u' ∂densAtN f t N := by
    rw [lintegral_lintegral_swap (hFm.lintegral_prod_right').aemeasurable]
    refine lintegral_congr fun u => ?_
    exact lintegral_lintegral_swap
      ((hFm.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable)
  calc ∫⁻ Y, ENNReal.ofReal |qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ Y i j| *
          ENNReal.ofReal |qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ Y k l| ∂densAtN f t N
      ≤ ∫⁻ Y, ENNReal.ofReal (c ^ 2) * (∫⁻ u in W, ∫⁻ u' in W, F Y u u') ∂densAtN f t N :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (c ^ 2) * ∫⁻ u in W, ∫⁻ u' in W, ∫⁻ Y, F Y u u' ∂densAtN f t N := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hswap]
    _ ≤ ENNReal.ofReal (c ^ 2) * ∫⁻ _ in W, ∫⁻ _ in W, 2 * B := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioc (fun u hu => ?_))
        exact setLIntegral_mono' measurableSet_Ioc (fun u' hu' => hin u hu u' hu')
    _ = ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (t - u₀) ^ 2 * (2 * B) := by
        rw [setLIntegral_const, setLIntegral_const, hWd, Real.volume_Ioc]
        ring


include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5e-3 (d), Q-version, two shared labels (l.2541-2546).** For `{k,l} = {i,j}` outside `ext`, window
`t - u₀ ≤ τ₀`, `‖A‖ ≤ Ab`: `E|Q_{ij} Q_{kl}| ≤ (c Ab)² · 2 (|t-u₀| C r^d · 2π r + |t-u₀|² b⁻² P(¬ good(ext)))`. -/
theorem qPair_pair_two_shared (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ Cσ : ℝ, 0 ≤ Cσ ∧ ∃ A : ℝ, 0 ≤ A ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ,
      ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ i j k l : Fin N, i ≠ j → ((k = i ∧ l = j) ∨ (k = j ∧ l = i)) → i ∉ ext → j ∉ ext →
      ∀ src : Finset (Fin N), (src \ ext).card ≤ 10 → ∀ ζ : ℝ, ζ ∈ Icc (0 : ℝ) 1 →
      ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      ∀ h : ℝ, 0 ≤ h → ∀ ξ : ℝ → ℝ, (∀ u, |ξ u| ≤ 1) →
      ∀ P : ℝ → Phase d → Pos d →L[ℝ] Pos d, (∀ u z, ‖P u z‖ ≤ 1) →
      ∀ (I₂ : Finset (Fin N)) (Achoice scoreAt orient : Bool) (Ab : ℝ),
      (∀ (Z : Config d N) (m n : Fin N), ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Z m n t Achoice‖ ≤ Ab) →
      ∀ u₀ : ℝ, max (t - τ₀) 0 ≤ u₀ → u₀ ≤ t →
      ∫⁻ Y, ENNReal.ofReal |qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ Y i j| *
          ENNReal.ofReal |qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ Y k l|
          ∂densAtN f t N ≤
        ENNReal.ofReal ((h / ((N : ℝ) - 1) * (Cσ * (A * r ^ (-(1 + s + 1)))) * Ab) ^ 2) *
          (2 * (ENNReal.ofReal (t - u₀) * ENNReal.ofReal (C * r ^ d * (2 * Real.pi * r)) +
            ENNReal.ofReal (t - u₀) ^ 2 *
              (ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y}))) := by
  obtain ⟨Cσ, hCσ, A, hA0, hmul⟩ := qPair_mul_le_hit hd hs hK2 hKb hr hχ hw hf₀ hsol hZ ha₀ hT hψ
  obtain ⟨τ₀, hτ₀, C, hC0, N₀, hK2p⟩ := two_shared_pair_vel hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs
    ha₀ hT δ hδ0 hδ1
  refine ⟨τ₀, hτ₀, Cσ, hCσ, A, hA0, C, hC0, max N₀ 2, fun N hN H M hR t ht b hb ext i j k l hij hq hiE hjE src hsrc ζ hζ r hrp
    hr1 h hh ξ hξ P hP I₂ Achoice scoreAt orient Ab hAb u₀ hu₀ hu₀t => ?_⟩
  have hN₀ : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 < (N : ℝ) := by
    have : (2 : ℕ) ≤ N := (le_max_right _ _).trans hN
    exact_mod_cast (by omega : 1 < N)
  have := isProbabilityMeasure_densAt hf₀ hsol ht
  have hSF : SFinite (densAtN f t N) := by unfold densAtN; infer_instance
  set c : ℝ := h / ((N : ℝ) - 1) * (Cσ * (A * r ^ (-(1 + s + 1)))) * Ab with hc
  set W : Set ℝ := Ioc u₀ t with hWd
  set Bad : ℝ≥0∞ := ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y}
    with hBadd
  set mk : ℝ → ℝ → ℝ≥0∞ := fun u u' => ENNReal.ofReal (min (C * r ^ d) (C * r ^ d * r ^ d / |u' - u| ^ d))
    with hmkd
  have hW : ∀ u ∈ W, u ∈ Icc (max (t - τ₀) 0) t := fun u hu => ⟨hu₀.trans hu.1.le, hu.2⟩
  have hW0 : ∀ u ∈ W, u ∈ Icc (0 : ℝ) T := fun u hu =>
    ⟨(le_max_right _ _).trans (hW u hu).1, hu.2.trans ht.2⟩
  obtain ⟨G₁, hG₁m, hG₁⟩ : ∃ G : ℝ × Config d N → ℝ≥0∞, Measurable G ∧ ∀ u ∈ Icc (0 : ℝ) T,
      ∀ Y : Config d N, (Metric.closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
        (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y i j t u) = G (u, Y) :=
    ⟨_, measurable_hitVel_joint hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ (shiftRegime_H_pos hR)
      (alpha d e) (2 * r) src i j ζ ht, fun _ _ _ => rfl⟩
  obtain ⟨G₂, hG₂m, hG₂⟩ : ∃ G : ℝ × Config d N → ℝ≥0∞, Measurable G ∧ ∀ u ∈ Icc (0 : ℝ) T,
      ∀ Y : Config d N, (Metric.closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
        (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y k l t u) = G (u, Y) :=
    ⟨_, measurable_hitVel_joint hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ (shiftRegime_H_pos hR)
      (alpha d e) (2 * r) src k l ζ ht, fun _ _ _ => rfl⟩
  obtain ⟨CG, LG, hG⟩ := KineticRiesz.Impl.LaneB.Vacuum.glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  obtain ⟨hLa, -⟩ := hG t ht
  set σ : Phase d → ℝ := fun z => KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) z with hσd
  have hσm : Measurable σ := by
    simp only [hσd, KineticRiesz.Impl.LaneB.Vacuum.regSigma]
    exact (hLa.continuous.measurable.add_const b).inv
  have ha01 : ∀ z, aAt a₀ Zf t z ∈ Icc (0 : ℝ) 1 := fun z => ha₀.2.1 _
  have hσ0 : ∀ z, 0 ≤ σ z := fun z => by
    simp only [hσd, KineticRiesz.Impl.LaneB.Vacuum.regSigma]
    exact inv_nonneg.2 (by linarith [(ha01 z).1])
  set sw : Config d N → ℝ≥0∞ := fun Y => ENNReal.ofReal (σ (Y (if scoreAt then i else j)) ^ 2) + ENNReal.ofReal (σ (Y (if scoreAt then k else l)) ^ 2)
    with hswd
  have hswm : Measurable sw :=
    (ENNReal.measurable_ofReal.comp ((hσm.comp (measurable_pi_apply (if scoreAt then i else j))).pow_const 2)).add
      (ENNReal.measurable_ofReal.comp ((hσm.comp (measurable_pi_apply (if scoreAt then k else l))).pow_const 2))
  set F : Config d N → ℝ → ℝ → ℝ≥0∞ := fun Y u u' => sw Y * (G₁ (u, Y) * G₂ (u', Y)) with hFd
  have hFm : Measurable fun q : (Config d N × ℝ) × ℝ => F q.1.1 q.1.2 q.2 :=
    (hswm.comp (measurable_fst.comp measurable_fst)).mul
      ((hG₁m.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))).mul
        (hG₂m.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))))
  -- pointwise bound
  have hpt : ∀ Y : Config d N,
      ENNReal.ofReal |qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ Y i j| *
          ENNReal.ofReal |qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ Y k l| ≤
        ENNReal.ofReal (c ^ 2) * ∫⁻ u in W, ∫⁻ u' in W, F Y u u' := by
    intro Y
    refine (hmul r₀ M δ H (alpha d e) r b h u₀ t ζ Ab N src I₂ ξ P Achoice scoreAt orient Y i j k l hrp hr1 hb hh
      hN1 hξ hP ht ((le_max_right _ _).trans hu₀) hu₀t (hAb Y i j) (hAb Y k l)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ?_
    have hsw : sw Y ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
    have hrw : ∫⁻ u in W, ∫⁻ u' in W, F Y u u' = sw Y * ∫⁻ u in W, ∫⁻ u' in W, G₁ (u, Y) * G₂ (u', Y) := by
      rw [← lintegral_const_mul' _ _ hsw]
      refine lintegral_congr fun u => ?_
      rw [← lintegral_const_mul' _ _ hsw]
    rw [hrw]
    refine mul_le_mul' (ofReal_mul_le_sq_add_sq (hσ0 _) _) (le_of_eq ?_)
    refine setLIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
    refine setLIntegral_congr_fun measurableSet_Ioc (fun u' hu' => ?_)
    rw [hG₁ u (hW0 u hu) Y, hG₂ u' (hW0 u' hu') Y]
  -- the integrated bound for fixed times
  have hin : ∀ u ∈ W, ∀ u' ∈ W, u ≠ u' → ∫⁻ Y, F Y u u' ∂densAtN f t N ≤ 2 * (mk u u' + Bad) := by
    intro u hu u' hu' hne
    have e1 : ∀ Y, G₁ (u, Y) = (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
        (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y i j t u) :=
      fun Y => (hG₁ u (hW0 u hu) Y).symm
    have e2 : ∀ Y, G₂ (u', Y) = (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
        (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y k l t u') :=
      fun Y => (hG₂ u' (hW0 u' hu') Y).symm
    have hm1 : Measurable fun Y : Config d N => ENNReal.ofReal (σ (Y (if scoreAt then i else j)) ^ 2) * (G₁ (u, Y) * G₂ (u', Y)) :=
      (ENNReal.measurable_ofReal.comp ((hσm.comp (measurable_pi_apply (if scoreAt then i else j))).pow_const 2)).mul
        ((hG₁m.comp (measurable_const.prodMk measurable_id)).mul
          (hG₂m.comp (measurable_const.prodMk measurable_id)))
    have hsplit : ∫⁻ Y, F Y u u' ∂densAtN f t N =
        ∫⁻ Y, ENNReal.ofReal (σ (Y (if scoreAt then i else j)) ^ 2) * (G₁ (u, Y) * G₂ (u', Y)) ∂densAtN f t N +
          ∫⁻ Y, ENNReal.ofReal (σ (Y (if scoreAt then k else l)) ^ 2) * (G₁ (u, Y) * G₂ (u', Y)) ∂densAtN f t N := by
      rw [← lintegral_add_left hm1]
      refine lintegral_congr fun Y => ?_
      simp only [hFd, hswd]
      ring
    have hk : (if scoreAt then k else l) = i ∨ (if scoreAt then k else l) = j := by
      rcases hq with ⟨h', h''⟩ | ⟨h', h''⟩ <;> cases scoreAt <;> simp [h', h'']
    have b1 := hK2p N hN₀ H M hR t ht b hb ext i j k l (if scoreAt then i else j) hij hq
      (by cases scoreAt <;> simp) hiE hjE src hsrc ζ hζ r hrp
      (by linarith) u (hW u hu) u' (hW u' hu') hne
    have b2 := hK2p N hN₀ H M hR t ht b hb ext i j k l (if scoreAt then k else l) hij hq hk hiE hjE src hsrc ζ hζ r hrp
      (by linarith) u (hW u hu) u' (hW u' hu') hne
    rw [hsplit, two_mul]
    refine add_le_add ?_ ?_
    · simp only [e1, e2]
      exact b1
    · simp only [e1, e2]
      exact b2
  -- Tonelli
  have hswap : ∫⁻ Y, (∫⁻ u in W, ∫⁻ u' in W, F Y u u') ∂densAtN f t N =
      ∫⁻ u in W, ∫⁻ u' in W, ∫⁻ Y, F Y u u' ∂densAtN f t N := by
    rw [lintegral_lintegral_swap (hFm.lintegral_prod_right').aemeasurable]
    refine lintegral_congr fun u => ?_
    exact lintegral_lintegral_swap
      ((hFm.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable)
  calc ∫⁻ Y, ENNReal.ofReal |qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ Y i j| *
          ENNReal.ofReal |qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ Y k l| ∂densAtN f t N
      ≤ ∫⁻ Y, ENNReal.ofReal (c ^ 2) * (∫⁻ u in W, ∫⁻ u' in W, F Y u u') ∂densAtN f t N :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (c ^ 2) * ∫⁻ u in W, ∫⁻ u' in W, ∫⁻ Y, F Y u u' ∂densAtN f t N := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hswap]
    _ ≤ ENNReal.ofReal (c ^ 2) * ∫⁻ u in W, ∫⁻ u' in W, 2 * (mk u u' + Bad) := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioc (fun u hu => ?_))
        refine setLIntegral_mono_ae' measurableSet_Ioc
          (((Set.countable_singleton u).ae_notMem volume).mono fun u' hne hu' => ?_)
        exact hin u hu u' hu' (fun h' => hne (by simp [h']))
    _ ≤ ENNReal.ofReal (c ^ 2) * ∫⁻ _ in W, 2 * (ENNReal.ofReal (C * r ^ d * (2 * Real.pi * r)) +
          Bad * ENNReal.ofReal (t - u₀)) := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioc (fun u hu => ?_))
        have hmkm : Measurable (mk u) := by
          simp only [hmkd]
          exact ENNReal.measurable_ofReal.comp (measurable_const.min (measurable_const.div
            (((measurable_id.sub_const u).abs).pow_const d)))
        rw [lintegral_const_mul' 2 _ (by norm_num), lintegral_add_right _ measurable_const,
          setLIntegral_const, hWd, Real.volume_Ioc]
        refine mul_le_mul' le_rfl (add_le_add ?_ le_rfl)
        refine (setLIntegral_le_lintegral _ _).trans ?_
        exact lintegral_time_kernel_le hd (mul_nonneg hC0 (pow_nonneg hrp.le d)) hrp u
    _ = _ := by
        rw [setLIntegral_const, hWd, Real.volume_Ioc]
        ring

end Regular

end KineticRiesz.Impl.LaneC.PropGradientAux
