module

public import KineticRiesz.Impl.LaneC.PropGradientRemovePt
public import KineticRiesz.Impl.LaneC.PropGradientHilbertPt
public import KineticRiesz.Impl.LaneC.PropGradientInterEnd2

/-!
# prop:gradient, node G6e (part 2): pointwise product majorant of a removal error (source l.2552-2566)

Author B. For the pair term `T_{ij}` of `T_ξ`, removing the labels `S = {k,l}` of the opposite pair from the shift sources:
* `tPair_sub_mul_le_hit`: `|T_{ij}(src) - T_{ij}(src')| |T_{kl}(src2)| ≤ c₁ c₂ σ_t(z_i) σ_t(z_k) ∫∫ |ΔŶ(u)| (1{hit before} + 1{hit after}) 1{hit kl}(u') du du'`
  (the score weights transported to time `t`, `aAt_flowAt`).
* `hitDiff_pos_sub_le`: `|ΔŶ_{ij}(u)| ≤ C (t-u₀) (N-1)⁻¹ ∫_{u₀}^t Σ_{a ∈ {i,j}} Σ_{m ∈ S} (B + Σ_L A L^{-α} 1{|x_a(w) - x_m(w)| ≤ 2L}) dw`
  (eq:remove: `∂_vX` costs `C h`, `Eshift_sub_sdiff_le`, and `Lsharp_norm_scales`).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `ofReal ∫_a^b g ≤ ∫⁻_{(a,b]} ofReal g` for `g ≥ 0` (equality when `g` is integrable, `0` otherwise). -/
theorem ofReal_intervalIntegral_le_lintegral {g : ℝ → ℝ} (hg : ∀ w, 0 ≤ g w) {a b : ℝ} (hab : a ≤ b) :
    ENNReal.ofReal (∫ w in a..b, g w) ≤ ∫⁻ w in Ioc a b, ENNReal.ofReal (g w) := by
  by_cases hi : IntervalIntegrable g volume a b
  · rw [intervalIntegral.integral_of_le hab, ofReal_integral_eq_lintegral_ofReal hi.1 (ae_of_all _ hg)]
  · rw [intervalIntegral.integral_undef hi]
    simp

section Regular

variable (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G6e-1.** Product of a removal difference and a pair term: with the score weights transported to time `t`,
`|T_{ij}(src) - T_{ij}(src')| |T_{kl}(src2)| ≤ c₁ c₂ σ_t(z_i) σ_t(z_k) ∫∫ |ΔŶ_{ij}(u)| (1_before + 1_after) 1_{kl}(u')`. -/
theorem tPair_sub_mul_le_hit {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) :
    ∃ Cσ₁ : ℝ, 0 ≤ Cσ₁ ∧ ∃ CL : ℝ, 0 ≤ CL ∧ ∃ Cσ₂ : ℝ, 0 ≤ Cσ₂ ∧
    ∀ (M : ℝ), 0 < M → ∀ (δ H α r b h u₀ t : ℝ) (N : ℕ) (src src' src2 : Finset (Fin N)) (ξ : ℝ → ℝ) (Z : Config d N)
      (i j k l : Fin N), 0 < r → r ≤ 1 / 2 → 0 < b → 0 < h → 1 < (N : ℝ) → Measurable ξ →
      (∀ u, |ξ u| ≤ 1) → t ∈ Icc (0 : ℝ) T → 0 ≤ u₀ → u₀ ≤ t →
      ENNReal.ofReal |tPair K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf src ξ Z i j -
          tPair K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf src' ξ Z i j| *
        ENNReal.ofReal |tPair K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf src2 ξ Z k l| ≤
      ENNReal.ofReal ((((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ₁ * (CL * r ^ (-(2 + s))))) *
          (((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ₂ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s)))))) *
        (ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Z i)) *
          ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Z k))) *
        ∫⁻ u in Ioc u₀ t, ∫⁻ u' in Ioc u₀ t,
          ENNReal.ofReal ‖hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inr ())) Z i j t u -
              hitDiff K χ r₀ M δ H α f Zf src' (Sum.inr (Sum.inr ())) Z i j t u‖ *
            ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inr ())) Z i j t u) +
              (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H α f Zf src' (Sum.inr (Sum.inr ())) Z i j t u)) *
          (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
            (hitDiff K χ r₀ M δ H α f Zf src2 (Sum.inr (Sum.inr ())) Z k l t u') := by
  obtain ⟨Cσ₁, hCσ₁, CL, hCL, hsub⟩ := tPair_sub_le_hit hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ ha₀ hT hψ
  obtain ⟨Cσ₂, hCσ₂, hhit⟩ := tPair_le_hit hd hs hK2 hKb hr hχ hw hf₀ hsol hZ ha₀ hT hψ
  refine ⟨Cσ₁, hCσ₁, CL, hCL, Cσ₂, hCσ₂, fun M hM δ H α r b h u₀ t N src src' src2 ξ Z i j k l hrp hr1 hb hh hN
    hξm hξ ht hu₀ hu₀t => ?_⟩
  have hN0 : (0 : ℝ) ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  have hc0 : 0 ≤ ((N : ℝ) - 1)⁻¹ * h⁻¹ := mul_nonneg hN0 (inv_nonneg.2 hh.le)
  set c₁ : ℝ := ((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ₁ * (CL * r ^ (-(2 + s)))) with hc₁
  set c₂ : ℝ := ((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ₂ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s)))) with hc₂
  have hc₁0 : 0 ≤ c₁ := mul_nonneg hc0 (mul_nonneg hCσ₁ (mul_nonneg hCL (Real.rpow_nonneg hrp.le _)))
  have hwin : ∀ u ∈ Ioc u₀ t, u ∈ Icc (0 : ℝ) T := fun u hu => ⟨hu₀.trans hu.1.le, hu.2.trans ht.2⟩
  set Ip : ℝ → ℝ≥0∞ := fun u => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inr ())) Z i j t u) with hIp
  set Ip' : ℝ → ℝ≥0∞ := fun u => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H α f Zf src' (Sum.inr (Sum.inr ())) Z i j t u) with hIp'
  set Iq : ℝ → ℝ≥0∞ := fun u => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H α f Zf src2 (Sum.inr (Sum.inr ())) Z k l t u) with hIq
  set X : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal ‖hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inr ())) Z i j t u -
      hitDiff K χ r₀ M δ H α f Zf src' (Sum.inr (Sum.inr ())) Z i j t u‖ * (Ip u + Ip' u) with hXd
  have h1 := hsub M hM δ H α r b h u₀ t N src src' ξ Z i j hrp hr1 hb hh hN hξm hξ ht hu₀ hu₀t
  have h2 := hhit r₀ M δ H α r b h u₀ t N src2 ξ Z k l hrp hr1 hb hh hN hξ ht hu₀ hu₀t
  have htr : ∀ (m : Fin N) (Xf : ℝ → ℝ≥0∞),
      ∫⁻ u in Ioc u₀ t, ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf u)
          (flowAt Zf u t (Z m))) * Xf u =
        ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Z m)) *
          ∫⁻ u in Ioc u₀ t, Xf u := by
    intro m Xf
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
    simp only [KineticRiesz.Impl.LaneB.Vacuum.regSigma]
    rw [aAt_flowAt hd hs hK2 hKb hr hw hsol hZ (hwin u hu) ht]
  have h1' : ENNReal.ofReal |tPair K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf src ξ Z i j -
        tPair K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf src' ξ Z i j| ≤
      ENNReal.ofReal c₁ * (ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Z i)) *
        ∫⁻ u in Ioc u₀ t, X u) := by
    refine h1.trans (le_of_eq ?_)
    congr 1
    rw [← htr i X]
    refine setLIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
    simp only [hXd, hIp, hIp']
    rw [mul_assoc]
  have h2' : ENNReal.ofReal |tPair K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf src2 ξ Z k l| ≤
      ENNReal.ofReal c₂ * (ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Z k)) *
        ∫⁻ u in Ioc u₀ t, Iq u) := by
    refine h2.trans (le_of_eq ?_)
    congr 1
    rw [← htr k Iq]
  have hfinq : ∫⁻ u in Ioc u₀ t, Iq u ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Ioc u₀ t, (1 : ℝ≥0∞)) ?_
      (lintegral_mono fun u => indicator_one_le _ _)
    rw [setLIntegral_const, one_mul, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hXfin : ∀ u, X u ≠ ⊤ := fun u =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2
      ⟨ne_top_of_le_ne_top ENNReal.one_ne_top (indicator_one_le _ _),
        ne_top_of_le_ne_top ENNReal.one_ne_top (indicator_one_le _ _)⟩)
  have hprod : (∫⁻ u in Ioc u₀ t, X u) * (∫⁻ u in Ioc u₀ t, Iq u) =
      ∫⁻ u in Ioc u₀ t, ∫⁻ u' in Ioc u₀ t, X u * Iq u' := by
    rw [← lintegral_mul_const' _ _ hfinq]
    refine lintegral_congr fun u => ?_
    rw [lintegral_const_mul' _ _ (hXfin u)]
  calc _ ≤ (ENNReal.ofReal c₁ * (ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Z i)) *
            ∫⁻ u in Ioc u₀ t, X u)) *
          (ENNReal.ofReal c₂ * (ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Z k)) *
            ∫⁻ u in Ioc u₀ t, Iq u)) := mul_le_mul' h1' h2'
    _ = ENNReal.ofReal (c₁ * c₂) *
          (ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Z i)) *
            ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Z k))) *
          ((∫⁻ u in Ioc u₀ t, X u) * (∫⁻ u in Ioc u₀ t, Iq u)) := by
        rw [ENNReal.ofReal_mul hc₁0]; ring
    _ = _ := by rw [hprod]

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G6e-2 (eq:remove, l.2556-2563).** On the window `[u₀, t]` the position-shifted hit difference changes, when the
labels of `S` (disjoint from the pair) are removed from the sources, by at most `C (t-u₀) (N-1)⁻¹ ∫_{u₀}^t` of the
scale-decomposed `L♮` fields between the pair labels and the labels of `S`. -/
theorem hitDiff_pos_sub_le {e : ℝ} (hαs : 1 + s ≤ alpha d e) :
    ∃ Cq : ℝ, 0 ≤ Cq ∧ ∃ B A : ℝ, 0 ≤ B ∧ 0 ≤ A ∧ ∀ (M : ℝ), 0 < M → ∀ (κ K₀ δ H : ℝ) (N : ℕ),
      ShiftRegime d e κ K₀ r₀ δ (N : ℝ) H M →
      ∀ n : ℕ, (∀ m : ℕ, n ≤ m → (2 : ℝ) ^ (-(m : ℝ)) < M) →
      ∀ (src S : Finset (Fin N)) (Z : Config d N) (i j : Fin N), i ≠ j →
      ∀ t u₀ u : ℝ, t ∈ Icc (0 : ℝ) T → 0 ≤ u₀ → u₀ ≤ u → u ≤ t →
      ENNReal.ofReal ‖hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) Z i j t u -
          hitDiff K χ r₀ M δ H (alpha d e) f Zf (src \ S) (Sum.inr (Sum.inr ())) Z i j t u‖ ≤
        ENNReal.ofReal (Cq * (t - u₀) * ((N : ℝ) - 1)⁻¹) *
          ∫⁻ w in Ioc u₀ t, ∑ a ∈ ({i, j} : Finset (Fin N)), ∑ m ∈ S,
            (ENNReal.ofReal B +
              ∑ mm ∈ (Finset.range n).filter
                  (fun mm : ℕ => M ≤ (2 : ℝ) ^ (-(mm : ℝ)) ∧ (2 : ℝ) ^ (-(mm : ℝ)) ≤ r₀),
                ENNReal.ofReal (A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e))) *
                  (Metric.closedBall (0 : Pos d) (2 * (2 : ℝ) ^ (-(mm : ℝ)))).indicator 1
                    (hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) Z a m t w)) := by
  obtain ⟨Cq, hCq, hq⟩ := Eshift_sub_sdiff_le hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀
  obtain ⟨B, A, hB, hA, hL⟩ := Lsharp_norm_scales hd hs hK2 hKb hχ hαs hr₀ hw hsol
  refine ⟨Cq, hCq, B, A, hB, hA, fun M hM κ K₀ δ H N hR n hn src S Z i j hij t u₀ u ht hu₀ hu₀u hut => ?_⟩
  have hu : u ∈ Icc (0 : ℝ) t := ⟨hu₀.trans hu₀u, hut⟩
  have hN1 : 1 < (N : ℝ) := by have := hR.1; linarith
  have hN0 : (0 : ℝ) ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  set sc : ℝ → Fin N → Fin N → ℝ≥0∞ := fun w a m => ENNReal.ofReal B +
    ∑ mm ∈ (Finset.range n).filter
        (fun mm : ℕ => M ≤ (2 : ℝ) ^ (-(mm : ℝ)) ∧ (2 : ℝ) ^ (-(mm : ℝ)) ≤ r₀),
      ENNReal.ofReal (A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e))) *
        (Metric.closedBall (0 : Pos d) (2 * (2 : ℝ) ^ (-(mm : ℝ)))).indicator 1
          (hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) Z a m t w) with hsc
  -- pointwise scale bound
  have hscale : ∀ w ∈ Icc (0 : ℝ) T, ∀ a m : Fin N,
      ENNReal.ofReal ‖Lsharp K χ r₀ M (N : ℝ) δ H (alpha d e) (f w) (flowAt Zf w t (Z a))
        (flowAt Zf w t (Z m))‖ ≤ sc w a m := by
    intro w hw' a m
    have h0 := hL κ K₀ δ (N : ℝ) H M hR n hn w hw' (flowAt Zf w t (Z a)) (flowAt Zf w t (Z m))
    refine (ENNReal.ofReal_le_ofReal h0).trans (le_of_eq ?_)
    have hnn : ∀ mm ∈ (Finset.range n).filter
        (fun mm : ℕ => M ≤ (2 : ℝ) ^ (-(mm : ℝ)) ∧ (2 : ℝ) ^ (-(mm : ℝ)) ≤ r₀),
        0 ≤ A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e)) *
          (Metric.closedBall (flowAt Zf w t (Z m)).1 (2 * (2 : ℝ) ^ (-(mm : ℝ)))).indicator
            (1 : Pos d → ℝ) (flowAt Zf w t (Z a)).1 := fun mm _ =>
      mul_nonneg (mul_nonneg hA (Real.rpow_nonneg (by positivity) _)) (indicator_nonneg (fun _ _ => zero_le_one) _)
    rw [ENNReal.ofReal_add hB (Finset.sum_nonneg hnn), ENNReal.ofReal_sum_of_nonneg hnn]
    congr 1
    refine Finset.sum_congr rfl fun mm hmm => ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hA (Real.rpow_nonneg (by positivity) _)), ofReal_indicator_one_gen]
    congr 1
    have hh : hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) Z a m t w =
        (flowAt Zf w t (Z a)).1 - (flowAt Zf w t (Z m)).1 := rfl
    rw [hh]
    simp only [Set.indicator, Metric.mem_closedBall, dist_eq_norm, sub_zero, Pi.one_apply]
  -- one `E`-shift
  have hE : ∀ a b : Fin N,
      ENNReal.ofReal ‖Eshift K χ r₀ M δ H (alpha d e) f Zf src Z a b t u -
          Eshift K χ r₀ M δ H (alpha d e) f Zf (src \ S) Z a b t u‖ ≤
        ENNReal.ofReal (Cq * (t - u₀) * ((N : ℝ) - 1)⁻¹) *
          ∫⁻ w in Ioc u₀ t, ∑ m ∈ S, sc w a m := by
    intro a b
    have h1 := hq M hM δ H (alpha d e) N src S Z a b t u ht hu hN1
    set g : ℝ → ℝ := fun w => ((N : ℝ) - 1)⁻¹ *
      ∑ k ∈ (src ∩ S).filter (fun k => k ≠ a ∧ k ≠ b),
        ‖Lsharp K χ r₀ M (N : ℝ) δ H (alpha d e) (f w) (flowAt Zf w t (Z a)) (flowAt Zf w t (Z k))‖ with hg
    have hg0 : ∀ w, 0 ≤ g w := fun w => mul_nonneg hN0 (Finset.sum_nonneg fun k _ => norm_nonneg _)
    have hCt : 0 ≤ Cq * (t - u) := mul_nonneg hCq (by linarith)
    have hCtu : Cq * (t - u) ≤ Cq * (t - u₀) := mul_le_mul_of_nonneg_left (by linarith) hCq
    have hwin : ∀ w ∈ Ioc u₀ t, w ∈ Icc (0 : ℝ) T := fun w hw' => ⟨hu₀.trans hw'.1.le, hw'.2.trans ht.2⟩
    calc ENNReal.ofReal ‖Eshift K χ r₀ M δ H (alpha d e) f Zf src Z a b t u -
          Eshift K χ r₀ M δ H (alpha d e) f Zf (src \ S) Z a b t u‖
        ≤ ENNReal.ofReal (Cq * (t - u) * ∫ w in u..t, g w) := ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal (Cq * (t - u)) * ENNReal.ofReal (∫ w in u..t, g w) := ENNReal.ofReal_mul hCt
      _ ≤ ENNReal.ofReal (Cq * (t - u₀)) * ∫⁻ w in Ioc u t, ENNReal.ofReal (g w) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hCtu) (ofReal_intervalIntegral_le_lintegral hg0 hut)
      _ ≤ ENNReal.ofReal (Cq * (t - u₀)) * ∫⁻ w in Ioc u₀ t, ENNReal.ofReal (g w) :=
          mul_le_mul' le_rfl (lintegral_mono_set (Ioc_subset_Ioc_left hu₀u))
      _ ≤ ENNReal.ofReal (Cq * (t - u₀)) * ∫⁻ w in Ioc u₀ t,
            ENNReal.ofReal (((N : ℝ) - 1)⁻¹) * ∑ m ∈ S, sc w a m := by
          refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioc fun w hw' => ?_)
          have hn0 : ∀ k ∈ (src ∩ S).filter (fun k => k ≠ a ∧ k ≠ b),
              0 ≤ ‖Lsharp K χ r₀ M (N : ℝ) δ H (alpha d e) (f w) (flowAt Zf w t (Z a))
                (flowAt Zf w t (Z k))‖ := fun k _ => norm_nonneg _
          simp only [hg]
          rw [ENNReal.ofReal_mul hN0, ENNReal.ofReal_sum_of_nonneg hn0]
          refine mul_le_mul' le_rfl ?_
          refine (Finset.sum_le_sum_of_subset (f := fun k => ENNReal.ofReal
            ‖Lsharp K χ r₀ M (N : ℝ) δ H (alpha d e) (f w) (flowAt Zf w t (Z a)) (flowAt Zf w t (Z k))‖)
            ((Finset.filter_subset _ _).trans Finset.inter_subset_right)).trans ?_
          exact Finset.sum_le_sum fun m _ => hscale w (hwin w hw') a m
      _ = ENNReal.ofReal (Cq * (t - u₀) * ((N : ℝ) - 1)⁻¹) * ∫⁻ w in Ioc u₀ t, ∑ m ∈ S, sc w a m := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hCq
            (by linarith : 0 ≤ t - u₀))]
  have hsub : hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) Z i j t u -
      hitDiff K χ r₀ M δ H (alpha d e) f Zf (src \ S) (Sum.inr (Sum.inr ())) Z i j t u =
      (Eshift K χ r₀ M δ H (alpha d e) f Zf src Z i j t u -
          Eshift K χ r₀ M δ H (alpha d e) f Zf (src \ S) Z i j t u) -
        (Eshift K χ r₀ M δ H (alpha d e) f Zf src Z j i t u -
          Eshift K χ r₀ M δ H (alpha d e) f Zf (src \ S) Z j i t u) :=
    hitDiff_pos_sub K χ r₀ M δ H (alpha d e) f Zf src (src \ S) Z i j t u
  change _ ≤ ENNReal.ofReal (Cq * (t - u₀) * ((N : ℝ) - 1)⁻¹) *
    ∫⁻ w in Ioc u₀ t, ∑ a ∈ ({i, j} : Finset (Fin N)), ∑ m ∈ S, sc w a m
  rw [hsub]
  refine (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  refine (add_le_add (hE i j) (hE j i)).trans ?_
  rw [← mul_add]
  refine mul_le_mul' le_rfl ?_
  calc _ ≤ ∫⁻ w in Ioc u₀ t, ((∑ m ∈ S, sc w i m) + ∑ m ∈ S, sc w j m) :=
        le_lintegral_add (fun w => ∑ m ∈ S, sc w i m) (fun w => ∑ m ∈ S, sc w j m)
    _ = _ := lintegral_congr fun w => (Finset.sum_pair (f := fun a => ∑ m ∈ S, sc w a m) hij).symm

end Regular

end KineticRiesz.Impl.LaneC.PropGradientAux
