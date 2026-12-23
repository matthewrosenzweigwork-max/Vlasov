module

public import KineticRiesz.Impl.LaneM.Grad.ZfixEnd
public import KineticRiesz.Impl.LaneC.PropGradientInterPair2

/-!
# prop:gradient, G5-T `retain` clause, part 3: pair terms in `Zdel` form

Author M (Lane M); copied from B's v2 `PropGradientInterPair2` (`tPair_pair_one_shared`, `two_shared_pair`,
`tPair_pair_two_shared`, queued R320). The pair terms are evaluated at `zdMap del Zfix Y`; the pointwise hit majorant
`tPair_mul_le_hit` (valid at every configuration) is applied at `zdMap del Zfix Y`, the Tonelli step uses the
jointly measurable `F ∘ zdMap`, and the fixed-time bounds come from `one_shared_pair_zd` / `two_shared_pi_zd` (ZfixEnd).
Source l.2501-2502, l.2531-2546.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneM.Grad

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.ShiftsAux
open KineticRiesz.Impl.LaneC.PropGradientAux
open scoped ENNReal NNReal

variable {d : ℕ}

section Regular

variable (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ : ℝ} (hr₀ : 0 < r₀)

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5e-3 (c), `Zdel` form (one shared label, l.2531-2541).** As `tPair_pair_one_shared`, with the pair terms evaluated
at `zdMap del Zfix Y` (deleted labels fixed); `ext`, `i j k l` avoid `del`; `src` arbitrary, `(src \ ext).card ≤ 10`. -/
theorem tPair_pair_one_shared_zd (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ Cσ : ℝ, 0 ≤ Cσ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ,
      ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ del : Finset (Fin N), (∀ k ∈ ext, k ∉ del) → ∀ Zfix : Config d N,
      ∀ i j k l : Fin N, i ≠ j → k ≠ l → (k = i ∨ k = j ∨ l = i ∨ l = j) →
      ¬ ((k = i ∧ l = j) ∨ (k = j ∧ l = i)) →
      i ∉ ext → j ∉ ext → k ∉ ext → l ∉ ext → i ∉ del → j ∉ del → k ∉ del → l ∉ del →
      ∀ src : Finset (Fin N), (src \ ext).card ≤ 10 → ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      ∀ h : ℝ, 0 < h → ∀ ξ : ℝ → ℝ, (∀ u, |ξ u| ≤ 1) →
      ∀ u₀ : ℝ, max (t - H) 0 ≤ u₀ → u₀ ≤ t →
      ∫⁻ Y, ENNReal.ofReal |tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ (zdMap del Zfix Y) i j| *
          ENNReal.ofReal |tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ (zdMap del Zfix Y) k l|
          ∂densAtN f t N ≤
        ENNReal.ofReal ((((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s))))) ^ 2) *
          ENNReal.ofReal (t - u₀) ^ 2 *
          (2 * (ENNReal.ofReal (C * r ^ (2 * d)) +
            ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y})) := by
  obtain ⟨Cσ, hCσ, hmul⟩ := tPair_mul_le_hit hd hs hK2 hKb hr hχ hw hf₀ hsol hZ ha₀ hT hψ
  obtain ⟨C, hC0, N₀, hK1⟩ := one_shared_pair_zd hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs
    ha₀ hT δ hδ0 hδ1
  refine ⟨Cσ, hCσ, C, hC0, max N₀ 2, fun N hN H M hR t ht b hb ext del hed Zfix i j k l hij hkl hsh hnot
    hiE hjE hkE hlE hiD hjD hkD hlD src hsrc r hrp hr1 h hh ξ hξ u₀ hu₀ hu₀t => ?_⟩
  have hN₀ : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 < (N : ℝ) := by
    have : (2 : ℕ) ≤ N := (le_max_right _ _).trans hN
    exact_mod_cast (by omega : 1 < N)
  have := isProbabilityMeasure_densAt hf₀ hsol ht
  have hSF : SFinite (densAtN f t N) := by unfold densAtN; infer_instance
  have hzd : Measurable (zdMap del Zfix : Config d N → Config d N) := measurable_zdMap del Zfix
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
  -- the integrand at the `Zdel` configuration
  set F : Config d N → ℝ → ℝ → ℝ≥0∞ := fun Y u u' =>
    sw (zdMap del Zfix Y) * (G₁ (u, zdMap del Zfix Y) * G₂ (u', zdMap del Zfix Y)) with hFd
  have hFm : Measurable fun q : (Config d N × ℝ) × ℝ => F q.1.1 q.1.2 q.2 :=
    (hswm.comp (hzd.comp (measurable_fst.comp measurable_fst))).mul
      ((hG₁m.comp ((measurable_snd.comp measurable_fst).prodMk (hzd.comp (measurable_fst.comp measurable_fst)))).mul
        (hG₂m.comp (measurable_snd.prodMk (hzd.comp (measurable_fst.comp measurable_fst)))))
  -- pointwise bound
  have hpt0 : ∀ Y : Config d N,
      ENNReal.ofReal |tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ Y i j| *
          ENNReal.ofReal |tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ Y k l| ≤
        ENNReal.ofReal (c ^ 2) * ∫⁻ u in W, ∫⁻ u' in W, sw Y * (G₁ (u, Y) * G₂ (u', Y)) := by
    intro Y
    refine (hmul r₀ M δ H (alpha d e) r b h u₀ t N src ξ Y i j k l hrp hr1 hb hh hN1 hξ ht
      ((le_max_right _ _).trans hu₀) hu₀t).trans ?_
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ?_
    have hsw : sw Y ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
    have hrw : ∫⁻ u in W, ∫⁻ u' in W, sw Y * (G₁ (u, Y) * G₂ (u', Y)) =
        sw Y * ∫⁻ u in W, ∫⁻ u' in W, G₁ (u, Y) * G₂ (u', Y) := by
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
    have hm1 : Measurable fun Y : Config d N =>
        ENNReal.ofReal (σ (zdMap del Zfix Y i) ^ 2) *
          (G₁ (u, zdMap del Zfix Y) * G₂ (u', zdMap del Zfix Y)) :=
      (ENNReal.measurable_ofReal.comp ((hσm.comp ((measurable_pi_apply i).comp hzd)).pow_const 2)).mul
        ((hG₁m.comp (measurable_const.prodMk hzd)).mul
          (hG₂m.comp (measurable_const.prodMk hzd)))
    have hsplit : ∫⁻ Y, F Y u u' ∂densAtN f t N =
        ∫⁻ Y, ENNReal.ofReal (σ (zdMap del Zfix Y i) ^ 2) *
            (G₁ (u, zdMap del Zfix Y) * G₂ (u', zdMap del Zfix Y)) ∂densAtN f t N +
          ∫⁻ Y, ENNReal.ofReal (σ (zdMap del Zfix Y k) ^ 2) *
            (G₂ (u', zdMap del Zfix Y) * G₁ (u, zdMap del Zfix Y)) ∂densAtN f t N := by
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
    have b1 := hK1 N hN₀ H M hR t ht b hb ext del hed Zfix i j k l hij hkl hsh hnot hiE hjE hkE hlE
      hiD hjD hkD hlD src hsrc r hrp (by linarith) u (hW u hu) u' (hW u' hu')
    have b2 := hK1 N hN₀ H M hR t ht b hb ext del hed Zfix k l i j hkl hij hsh' hnot' hkE hlE hiE hjE
      hkD hlD hiD hjD src hsrc r hrp (by linarith) u' (hW u' hu') u (hW u hu)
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
  calc ∫⁻ Y, ENNReal.ofReal |tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ (zdMap del Zfix Y) i j| *
          ENNReal.ofReal |tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ (zdMap del Zfix Y) k l|
          ∂densAtN f t N
      ≤ ∫⁻ Y, ENNReal.ofReal (c ^ 2) * (∫⁻ u in W, ∫⁻ u' in W, F Y u u') ∂densAtN f t N :=
        lintegral_mono fun Y => hpt0 (zdMap del Zfix Y)
    _ = ENNReal.ofReal (c ^ 2) * ∫⁻ u in W, ∫⁻ u' in W, ∫⁻ Y, F Y u u' ∂densAtN f t N := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hswap]
    _ ≤ ENNReal.ofReal (c ^ 2) * ∫⁻ _ in W, ∫⁻ _ in W, 2 * B := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioc (fun u hu => ?_))
        exact setLIntegral_mono' measurableSet_Ioc (fun u' hu' => hin u hu u' hu')
    _ = ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (t - u₀) ^ 2 * (2 * B) := by
        rw [setLIntegral_const, setLIntegral_const, hWd, Real.volume_Ioc]
        ring

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5e-3 (two shared labels, fixed times), `Zdel` form.** As `two_shared_pair` with the integrand at
`zdMap del Zfix Y`. -/
theorem two_shared_pair_zd (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ del : Finset (Fin N), (∀ k ∈ ext, k ∉ del) → ∀ Zfix : Config d N,
      ∀ i j k l m : Fin N, i ≠ j → ((k = i ∧ l = j) ∨ (k = j ∧ l = i)) → (m = i ∨ m = j) →
      i ∉ ext → j ∉ ext → i ∉ del → j ∉ del →
      ∀ src : Finset (Fin N), (src \ ext).card ≤ 10 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ u ∈ Icc (max (t - H) 0) t, ∀ u' ∈ Icc (max (t - H) 0) t, u ≠ u' →
      ∫⁻ Y, ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (zdMap del Zfix Y m) ^ 2) *
            ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) (zdMap del Zfix Y) i j t u) *
              (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) (zdMap del Zfix Y) k l t u'))
          ∂densAtN f t N ≤
        ENNReal.ofReal (min (C * r ^ d) (C * r ^ d * r ^ d / |u' - u| ^ d)) +
          ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} := by
  obtain ⟨C, hC0, N₀, h2⟩ := two_shared_pi_zd hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs
    ha₀ hT δ hδ0 hδ1
  refine ⟨C, hC0, N₀, fun N hN H M hR t ht b hb ext del hed Zfix i j k l m hij hq hm hiE hjE hiD hjD src hsrc r
    hrp hr1 u hu u' hu' hne => ?_⟩
  have hker : C * r ^ (2 * d) / |u - u'| ^ d = C * r ^ d * r ^ d / |u' - u| ^ d := by
    rw [abs_sub_comm, two_mul, pow_add, mul_assoc]
  -- `key a c`: the bound for score label `a` and the pair `(c,a)` at both times
  have key : ∀ a c : Fin N, c ≠ a → a ∉ ext → c ∉ ext → a ∉ del → c ∉ del →
      ∫⁻ Y, ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (zdMap del Zfix Y a) ^ 2) *
            ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) (zdMap del Zfix Y) c a t u) *
              (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) (zdMap del Zfix Y) c a t u'))
          ∂densAtN f t N ≤
        ENNReal.ofReal (min (C * r ^ d) (C * r ^ d * r ^ d / |u' - u| ^ d)) +
          ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} := by
    intro a c hca haE hcE haD hcD
    have hb2 := h2 N hN H M hR t ht b hb ext del hed Zfix a c hca haE hcE haD hcD src hsrc r hrp hr1 u hu u' hu'
    rcases le_total (C * r ^ d) (C * r ^ d * r ^ d / |u' - u| ^ d) with hle | hle
    · rw [min_eq_left hle]
      exact hb2.1
    · rw [min_eq_right hle, ← hker]
      exact hb2.2 hne
  rcases hq with ⟨hk, hl⟩ | ⟨hk, hl⟩ <;> rcases hm with hm | hm <;> subst k l m
  · -- (k,l) = (i,j), m = i: a = i, c = j
    refine (le_of_eq (lintegral_congr fun Y => ?_)).trans (key i j hij.symm hiE hjE hiD hjD)
    rw [ind_hitDiff_swap src _ (zdMap del Zfix Y) j i t u, ind_hitDiff_swap src _ (zdMap del Zfix Y) j i t u']
  · -- (k,l) = (i,j), m = j: a = j, c = i
    exact key j i hij hjE hiE hjD hiD
  · -- (k,l) = (j,i), m = i: a = i, c = j
    refine (le_of_eq (lintegral_congr fun Y => ?_)).trans (key i j hij.symm hiE hjE hiD hjD)
    rw [ind_hitDiff_swap src _ (zdMap del Zfix Y) j i t u]
  · -- (k,l) = (j,i), m = j: a = j, c = i
    refine (le_of_eq (lintegral_congr fun Y => ?_)).trans (key j i hij hjE hiE hjD hiD)
    rw [ind_hitDiff_swap src _ (zdMap del Zfix Y) i j t u']

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5e-3 (d), `Zdel` form (two shared labels, l.2541-2546).** As `tPair_pair_two_shared` with the pair terms at
`zdMap del Zfix Y`. -/
theorem tPair_pair_two_shared_zd (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ Cσ : ℝ, 0 ≤ Cσ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ,
      ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ del : Finset (Fin N), (∀ k ∈ ext, k ∉ del) → ∀ Zfix : Config d N,
      ∀ i j k l : Fin N, i ≠ j → ((k = i ∧ l = j) ∨ (k = j ∧ l = i)) → i ∉ ext → j ∉ ext →
      i ∉ del → j ∉ del →
      ∀ src : Finset (Fin N), (src \ ext).card ≤ 10 → ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      ∀ h : ℝ, 0 < h → ∀ ξ : ℝ → ℝ, (∀ u, |ξ u| ≤ 1) →
      ∀ u₀ : ℝ, max (t - H) 0 ≤ u₀ → u₀ ≤ t →
      ∫⁻ Y, ENNReal.ofReal |tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ (zdMap del Zfix Y) i j| *
          ENNReal.ofReal |tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ (zdMap del Zfix Y) k l|
          ∂densAtN f t N ≤
        ENNReal.ofReal ((((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s))))) ^ 2) *
          (2 * (ENNReal.ofReal (t - u₀) * ENNReal.ofReal (C * r ^ d * (2 * Real.pi * r)) +
            ENNReal.ofReal (t - u₀) ^ 2 *
              (ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y}))) := by
  obtain ⟨Cσ, hCσ, hmul⟩ := tPair_mul_le_hit hd hs hK2 hKb hr hχ hw hf₀ hsol hZ ha₀ hT hψ
  obtain ⟨C, hC0, N₀, hK2p⟩ := two_shared_pair_zd hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs
    ha₀ hT δ hδ0 hδ1
  refine ⟨Cσ, hCσ, C, hC0, max N₀ 2, fun N hN H M hR t ht b hb ext del hed Zfix i j k l hij hq hiE hjE hiD hjD
    src hsrc r hrp hr1 h hh ξ hξ u₀ hu₀ hu₀t => ?_⟩
  have hN₀ : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 < (N : ℝ) := by
    have : (2 : ℕ) ≤ N := (le_max_right _ _).trans hN
    exact_mod_cast (by omega : 1 < N)
  have := isProbabilityMeasure_densAt hf₀ hsol ht
  have hSF : SFinite (densAtN f t N) := by unfold densAtN; infer_instance
  have hzd : Measurable (zdMap del Zfix : Config d N → Config d N) := measurable_zdMap del Zfix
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
  -- the integrand at the `Zdel` configuration
  set F : Config d N → ℝ → ℝ → ℝ≥0∞ := fun Y u u' =>
    sw (zdMap del Zfix Y) * (G₁ (u, zdMap del Zfix Y) * G₂ (u', zdMap del Zfix Y)) with hFd
  have hFm : Measurable fun q : (Config d N × ℝ) × ℝ => F q.1.1 q.1.2 q.2 :=
    (hswm.comp (hzd.comp (measurable_fst.comp measurable_fst))).mul
      ((hG₁m.comp ((measurable_snd.comp measurable_fst).prodMk (hzd.comp (measurable_fst.comp measurable_fst)))).mul
        (hG₂m.comp (measurable_snd.prodMk (hzd.comp (measurable_fst.comp measurable_fst)))))
  -- pointwise bound
  have hpt0 : ∀ Y : Config d N,
      ENNReal.ofReal |tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ Y i j| *
          ENNReal.ofReal |tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ Y k l| ≤
        ENNReal.ofReal (c ^ 2) * ∫⁻ u in W, ∫⁻ u' in W, sw Y * (G₁ (u, Y) * G₂ (u', Y)) := by
    intro Y
    refine (hmul r₀ M δ H (alpha d e) r b h u₀ t N src ξ Y i j k l hrp hr1 hb hh hN1 hξ ht
      ((le_max_right _ _).trans hu₀) hu₀t).trans ?_
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ?_
    have hsw : sw Y ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
    have hrw : ∫⁻ u in W, ∫⁻ u' in W, sw Y * (G₁ (u, Y) * G₂ (u', Y)) =
        sw Y * ∫⁻ u in W, ∫⁻ u' in W, G₁ (u, Y) * G₂ (u', Y) := by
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
    have hm1 : Measurable fun Y : Config d N =>
        ENNReal.ofReal (σ (zdMap del Zfix Y i) ^ 2) *
          (G₁ (u, zdMap del Zfix Y) * G₂ (u', zdMap del Zfix Y)) :=
      (ENNReal.measurable_ofReal.comp ((hσm.comp ((measurable_pi_apply i).comp hzd)).pow_const 2)).mul
        ((hG₁m.comp (measurable_const.prodMk hzd)).mul
          (hG₂m.comp (measurable_const.prodMk hzd)))
    have hsplit : ∫⁻ Y, F Y u u' ∂densAtN f t N =
        ∫⁻ Y, ENNReal.ofReal (σ (zdMap del Zfix Y i) ^ 2) *
            (G₁ (u, zdMap del Zfix Y) * G₂ (u', zdMap del Zfix Y)) ∂densAtN f t N +
          ∫⁻ Y, ENNReal.ofReal (σ (zdMap del Zfix Y k) ^ 2) *
            (G₁ (u, zdMap del Zfix Y) * G₂ (u', zdMap del Zfix Y)) ∂densAtN f t N := by
      rw [← lintegral_add_left hm1]
      refine lintegral_congr fun Y => ?_
      simp only [hFd, hswd]
      ring
    have hk : k = i ∨ k = j := by rcases hq with ⟨h', -⟩ | ⟨h', -⟩ <;> simp [h']
    have b1 := hK2p N hN₀ H M hR t ht b hb ext del hed Zfix i j k l i hij hq (Or.inl rfl) hiE hjE hiD hjD src hsrc r
      hrp (by linarith) u (hW u hu) u' (hW u' hu') hne
    have b2 := hK2p N hN₀ H M hR t ht b hb ext del hed Zfix i j k l k hij hq hk hiE hjE hiD hjD src hsrc r hrp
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
  calc ∫⁻ Y, ENNReal.ofReal |tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ (zdMap del Zfix Y) i j| *
          ENNReal.ofReal |tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ (zdMap del Zfix Y) k l|
          ∂densAtN f t N
      ≤ ∫⁻ Y, ENNReal.ofReal (c ^ 2) * (∫⁻ u in W, ∫⁻ u' in W, F Y u u') ∂densAtN f t N :=
        lintegral_mono fun Y => hpt0 (zdMap del Zfix Y)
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

end KineticRiesz.Impl.LaneM.Grad
