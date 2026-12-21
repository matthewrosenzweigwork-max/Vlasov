module

public import KineticRiesz.Impl.LaneC.PropGradientPairs
public import KineticRiesz.Impl.LaneC.PropGradientMarg
public import KineticRiesz.Impl.LaneC.PropGradientTree
public import KineticRiesz.Impl.LaneC.PropGradientTwohit
public import KineticRiesz.Impl.LaneC.ShiftsGoodChernoff

/-!
**v2 (vacuity fix, coordinator ruling 2026-12-15):** `M` is quantified after `N₀`, inside `∀ N ≥ N₀, ∀ H M, ShiftRegime … M → …`,
so no constant depends on `M` and the hypothesis is satisfiable for large `N` (the frozen `M = N^{-m₀}` varies with `N`).
Derived from the v1 file of the same name without the `2` suffix by `Workers/B/tools/mk_v2.py`.

# prop:gradient, node G5 (part d): endpoint marginals of the intersecting pair terms

Author B. The one-shared-label bound (two-edge tree rooted at the score label, `tree_estimate`) and the
two-shared-label bound (`two_hit`), after absorbing `f σ²` into the shear weight (`dens_regSigma_pow_le`); the product of two
hit majorants (`tPair_mul_le_hit`) and a jointly measurable hit indicator for Tonelli; the good/bad split of the
product-law integral (`one_shared_pi`, `two_shared_pi`); the four one-shared configurations
(`one_shared_pair`).
Source l.2536-2546. Gated as the combination probes/g5f/Combo13.lean (Pairs + Marg + this body).
-/

set_option autoImplicit false

public section
noncomputable section

/-! ### G5d: one shared label (two edges of a tree rooted at the score label) -/

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal

variable {d : ℕ}

theorem shiftRegime_M_pos {e κ K₀ r₀ δ N H M : ℝ} (hR : ShiftRegime d e κ K₀ r₀ δ N H M) : 0 < M :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hR.1]) _) hR.2.2.2.2.2.1

/-- The good event of `ext` does not see a label outside `ext`. -/
theorem goodEvent_update_of_notMem {a e r₀ δ H M : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d} {t : ℝ} {N : ℕ} {ext : Finset (Fin N)}
    {j : Fin N} (hj : j ∉ ext) (Z : Config d N) (x : Phase d) :
    GoodEvent a e r₀ δ H M Zf t ext (Function.update Z j x) ↔ GoodEvent a e r₀ δ H M Zf t ext Z := by
  have h : ∀ k ∈ ext, Function.update Z j x k = Z k :=
    fun k hk => Function.update_of_ne (by rintro rfl; exact hj hk) _ _
  have e1 : ∀ z, ∑ k ∈ ext, Jmaj N δ H (alpha d e) M r₀ Zf t z (Function.update Z j x k) =
      ∑ k ∈ ext, Jmaj N δ H (alpha d e) M r₀ Zf t z (Z k) :=
    fun z => Finset.sum_congr rfl fun k hk => by rw [h k hk]
  have e2 : ∀ z, ∑ k ∈ ext, Jfar H (alpha d e) r₀ Zf t z (Function.update Z j x k) =
      ∑ k ∈ ext, Jfar H (alpha d e) r₀ Zf t z (Z k) :=
    fun z => Finset.sum_congr rfl fun k hk => by rw [h k hk]
  unfold GoodEvent
  simp only [e1, e2]

section Split

variable {ι X : Type*} [DecidableEq ι] [MeasurableSpace X]

theorem lmarginal_const_prob (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)] (S : Finset ι)
    (c : ℝ≥0∞) (x : ι → X) : (∫⋯∫⁻_S, (fun _ => c) ∂μ) x = c := by
  simp only [lmarginal, lintegral_const, measure_univ, mul_one]

/-- Good/bad splitting of a product-law integral through an `S`-marginal: the marginal is `≤ A` on the
good event and `≤ B` everywhere. -/
theorem lintegral_pi_le_good_split [Fintype ι] (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (S : Finset ι) {F : (ι → X) → ℝ≥0∞} (hF : Measurable F) (Good : (ι → X) → Prop) (A B : ℝ≥0∞)
    (hA : ∀ x, Good x → (∫⋯∫⁻_S, F ∂μ) x ≤ A) (hB : ∀ x, (∫⋯∫⁻_S, F ∂μ) x ≤ B) :
    ∫⁻ x, F x ∂Measure.pi μ ≤ A + B * Measure.pi μ {x | ¬ Good x} := by
  rw [lintegral_pi_eq_lintegral_lmarginal μ S hF]
  calc ∫⁻ x, (∫⋯∫⁻_S, F ∂μ) x ∂Measure.pi μ
      ≤ ∫⁻ x, (A + (toMeasurable (Measure.pi μ) {x | ¬ Good x}).indicator (fun _ => B) x)
          ∂Measure.pi μ := lintegral_mono fun x => by
        by_cases hx : Good x
        · exact (hA x hx).trans le_self_add
        · have hm : x ∈ toMeasurable (Measure.pi μ) {x | ¬ Good x} := subset_toMeasurable _ _ hx
          rw [indicator_of_mem hm]
          exact (hB x).trans le_add_self
    _ = A + B * Measure.pi μ {x | ¬ Good x} := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_const (measurableSet_toMeasurable _ _), measure_toMeasurable]

end Split

/-- The hit difference is antisymmetric in the pair, so the hit indicator of a ball is symmetric. -/
theorem ind_hitDiff_swap {K : Pos d → Pos d} {χ : Pos d → ℝ} {r₀ M δ H α : ℝ} {f : ℝ → Phase d → ℝ}
    {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d} {N : ℕ} (src : Finset (Fin N))
    (kind : HitKind) (Z : Config d N) (i j : Fin N) (t u ρ : ℝ) :
    (Metric.closedBall (0 : Pos d) ρ).indicator (1 : Pos d → ℝ≥0∞)
        (hitDiff K χ r₀ M δ H α f Zf src kind Z j i t u) =
      (Metric.closedBall (0 : Pos d) ρ).indicator (1 : Pos d → ℝ≥0∞)
        (hitDiff K χ r₀ M δ H α f Zf src kind Z i j t u) := by
  have h : hitDiff K χ r₀ M δ H α f Zf src kind Z j i t u =
      -hitDiff K χ r₀ M δ H α f Zf src kind Z i j t u := by
    rcases kind with _ | _ | _ <;> simp only [hitDiff, neg_sub]
  rw [h]
  simp only [Set.indicator, Metric.mem_closedBall, dist_zero_right, norm_neg, Pi.one_apply]

/-- Two distinct labels give an injective `![c₁, c₂]`. -/
theorem injective_vec_two {α : Type*} {x y : α} (h : y ≠ x) : Function.Injective ![x, y] := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd (by simpa using hij) h.symm
  · exact absurd (by simpa using hij) h
  · rfl

theorem image_vec_two {α : Type*} [DecidableEq α] (x y : α) :
    Finset.univ.image ![x, y] = ({x, y} : Finset α) := by
  ext k
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h) <;> simp [← h]
  · rintro (h | h) <;> simp [h]

theorem tree_desc_two {α : Type*} {a c₁ c₂ p₂ : α} (h1a : c₁ ≠ a) (h2a : c₂ ≠ a)
    (hp2 : p₂ = a ∨ p₂ = c₁) :
    ∀ n : Fin 2, (∀ n', ![c₁, c₂] n' ≠ ![a, p₂] n) ∨ ∃ n' < n, ![c₁, c₂] n' = ![a, p₂] n := by
  intro n
  fin_cases n
  · left; intro n'; fin_cases n'
    · exact h1a
    · exact h2a
  · rcases hp2 with rfl | rfl
    · left; intro n'; fin_cases n'
      · exact h1a
      · exact h2a
    · right; exact ⟨0, by decide, rfl⟩

section Regular

variable (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM in
/-- Position-shifted hit indicators are Borel in the configuration (`v ∈ [0,T]`). -/
theorem measurable_hitPos (δ H α ρ : ℝ) {N : ℕ} (src : Finset (Fin N)) (i j : Fin N) {t v : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) (hv : v ∈ Icc (0 : ℝ) T) :
    Measurable fun Y : Config d N => (Metric.closedBall (0 : Pos d) ρ).indicator (1 : Pos d → ℝ≥0∞)
      (hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inr ())) Y i j t v) := by
  obtain ⟨-, hfc, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨Ei, hEic, hEi⟩ := Eshift_eq_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α src
    i j ht
  obtain ⟨Ej, hEjc, hEj⟩ := Eshift_eq_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α src
    j i ht
  have hfl : ∀ m : Fin N, Continuous fun Y : Config d N => flowAt Zf v t (Y m) := fun m =>
    hfc.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_apply m)))
  have hc : Continuous fun Y : Config d N =>
      ((flowAt Zf v t (Y i)).1 + Ei (v, Y)) - ((flowAt Zf v t (Y j)).1 + Ej (v, Y)) :=
    (((hfl i).fst).add (hEic.comp (continuous_const.prodMk continuous_id))).sub
      (((hfl j).fst).add (hEjc.comp (continuous_const.prodMk continuous_id)))
  have e : (fun Y : Config d N => hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inr ())) Y i j t v) =
      fun Y => ((flowAt Zf v t (Y i)).1 + Ei (v, Y)) - ((flowAt Zf v t (Y j)).1 + Ej (v, Y)) := by
    funext Y
    simp only [hitDiff, Xhat, hEi v hv Y, hEj v hv Y]
  have e' : (fun Y : Config d N => (Metric.closedBall (0 : Pos d) ρ).indicator (1 : Pos d → ℝ≥0∞)
      (hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inr ())) Y i j t v)) =
      (Metric.closedBall (0 : Pos d) ρ).indicator (1 : Pos d → ℝ≥0∞) ∘
        fun Y => ((flowAt Zf v t (Y i)).1 + Ei (v, Y)) - ((flowAt Zf v t (Y j)).1 + Ej (v, Y)) := by
    funext Y
    simp only [Function.comp, congrFun e Y]
  rw [e']
  exact (measurable_const.indicator Metric.isClosed_closedBall.measurableSet).comp hc.measurable

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5d (one shared label, l.2536-2541).** Endpoint marginal over a two-edge tree rooted at the score
label `a`: `∫∫∫ f σ_t[b]² (a) f(c₁) f(c₂) 1{hit c₁a}(u) 1{hit c₂p₂}(u') ≤ C r^{2d}` on the exterior good
event, uniformly in `b > 0` and the other labels. -/
theorem one_shared_end (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ (ext : Finset (Fin N)) (x : Config d N),
      GoodEvent 1 e r₀ δ H M Zf t ext x →
      ∀ a c₁ c₂ p₂ : Fin N, c₁ ≠ a → c₂ ≠ a → c₂ ≠ c₁ → (p₂ = a ∨ p₂ = c₁) →
      a ∉ ext → c₁ ∉ ext → c₂ ∉ ext →
      ∀ src : Finset (Fin N), (src \ ext).card ≤ 10 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ u ∈ Icc (max (t - H) 0) t, ∀ u' ∈ Icc (max (t - H) 0) t,
      (∫⋯∫⁻_(insert a {c₁, c₂}), (fun Y : Config d N =>
          ENNReal.ofReal (f t (Y a) * KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Y a) ^ 2) *
            (ENNReal.ofReal (f t (Y c₁)) * ENNReal.ofReal (f t (Y c₂)) *
              ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                  (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) Y c₁ a t u) *
                (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                  (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) Y c₂ p₂ t u'))))
        ∂(fun _ => (volume : Measure (Phase d)))) x ≤ ENNReal.ofReal (C * r ^ (2 * d)) := by
  obtain ⟨τ₀, -, Ct, hCt, N₀, htree⟩ := tree_estimate hd35 K s hs hK2 CK hKb hr w f₀ hw hf₀ T hT f Φ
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
  refine ⟨Cg ^ 3 * Wm * (Ct * 2 ^ d) ^ 2, by positivity, N₀, fun N hN H M hR t ht b hb ext x hGx a c₁ c₂
    p₂ h1a h2a h21 hp2 haE h1E h2E src hsrc r hrp hr1 u hu u' hu' => ?_⟩
  have hwin : ∀ v ∈ Icc (max (t - H) 0) t, v ∈ Icc (0 : ℝ) T := fun v hv =>
    ⟨(le_max_right _ _).trans hv.1, hv.2.trans ht.2⟩
  set I₁ : Config d N → ℝ≥0∞ := fun Y => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) Y c₁ a t u) with hI₁d
  set I₂ : Config d N → ℝ≥0∞ := fun Y => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) Y c₂ p₂ t u') with hI₂d
  have hI₁ : Measurable I₁ := measurable_hitPos hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ H
    (alpha d e) (2 * r) src c₁ a ht (hwin u hu)
  have hI₂ : Measurable I₂ := measurable_hitPos hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ H
    (alpha d e) (2 * r) src c₂ p₂ ht (hwin u' hu')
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
      ![a, p₂] (fun _ => Sum.inr (Sum.inr ())) (fun _ => src) ![u, u'] (fun _ => 2 * r) hinj hcard hdesc
      hext (fun _ => hsrc) (fun _ => ⟨by positivity, by linarith⟩) (fun n h => by simp at h)
      (fun n ζ h => by simp at h) (fun n _ => by fin_cases n; exacts [hu, hu'])
      (Or.inl fun n ζ => by simp)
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
/-- **G5d (two shared labels, l.2541-2546).** Endpoint marginal for a pair hit twice:
`∫∫ f σ_t[b]² (a) f(c) 1{hit c a}(u) 1{hit c a}(u') ≤ C r^d`, and `≤ C r^{2d}/|u-u'|^d` for `u ≠ u'`. -/
theorem two_shared_end (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ (ext : Finset (Fin N)) (x : Config d N),
      GoodEvent 1 e r₀ δ H M Zf t ext x →
      ∀ a c : Fin N, c ≠ a → a ∉ ext → c ∉ ext →
      ∀ src : Finset (Fin N), (src \ ext).card ≤ 10 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ u ∈ Icc (max (t - H) 0) t, ∀ u' ∈ Icc (max (t - H) 0) t,
      let J : ℝ≥0∞ := (∫⋯∫⁻_(insert a {c}), (fun Y : Config d N =>
          ENNReal.ofReal (f t (Y a) * KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Y a) ^ 2) *
            (ENNReal.ofReal (f t (Y c)) *
              ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                  (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) Y c a t u) *
                (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                  (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) Y c a t u'))))
        ∂(fun _ => (volume : Measure (Phase d)))) x
      J ≤ ENNReal.ofReal (C * r ^ d) ∧ (u ≠ u' → J ≤ ENNReal.ofReal (C * r ^ (2 * d) / |u - u'| ^ d)) := by
  obtain ⟨τ₀, -, Ct, hCt, N₀, htwo⟩ := two_hit hd35 K s hs hK2 CK hKb hr w f₀ hw hf₀ T hT f Φ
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
  refine ⟨Cg ^ 2 * Wm * Ct * 2 ^ (2 * d), by positivity, N₀, fun N hN H M hR t ht b hb ext x hGx a c hca
    haE hcE src hsrc r hrp hr1 u hu u' hu' => ?_⟩
  intro J
  have hwin : ∀ v ∈ Icc (max (t - H) 0) t, v ∈ Icc (0 : ℝ) T := fun v hv =>
    ⟨(le_max_right _ _).trans hv.1, hv.2.trans ht.2⟩
  set I₁ : Config d N → ℝ≥0∞ := fun Y => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) Y c a t u) with hI₁d
  set I₂ : Config d N → ℝ≥0∞ := fun Y => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) Y c a t u') with hI₂d
  have hI₁ : Measurable I₁ := measurable_hitPos hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ H
    (alpha d e) (2 * r) src c a ht (hwin u hu)
  have hI₂ : Measurable I₂ := measurable_hitPos hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ H
    (alpha d e) (2 * r) src c a ht (hwin u' hu')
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
      (Sum.inr (Sum.inr ())) u u' (2 * r) (by positivity) (by linarith) (by simp) (fun ζ h => by simp at h)
      (fun _ => ⟨hu, hu'⟩)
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

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM in
/-- A jointly measurable version of the position-shifted hit indicator in `(u, Y)`, valid for
`u ∈ [0,T]` (for Tonelli in the time and label variables). -/
theorem hitPos_meas_version (δ H α ρ : ℝ) {N : ℕ} (src : Finset (Fin N)) (i j : Fin N) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) :
    ∃ G : ℝ × Config d N → ℝ≥0∞, Measurable G ∧ ∀ u ∈ Icc (0 : ℝ) T, ∀ Y : Config d N,
      (Metric.closedBall (0 : Pos d) ρ).indicator (1 : Pos d → ℝ≥0∞)
        (hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inr ())) Y i j t u) = G (u, Y) := by
  obtain ⟨-, hfc, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨Ei, hEic, hEi⟩ := Eshift_eq_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α src
    i j ht
  obtain ⟨Ej, hEjc, hEj⟩ := Eshift_eq_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α src
    j i ht
  have hfl : ∀ m : Fin N, Continuous fun q : ℝ × Config d N => flowAt Zf q.1 t (q.2 m) := fun m =>
    hfc.comp (continuous_fst.prodMk (continuous_const.prodMk ((continuous_apply m).comp continuous_snd)))
  have hc : Continuous fun q : ℝ × Config d N =>
      ((flowAt Zf q.1 t (q.2 i)).1 + Ei q) - ((flowAt Zf q.1 t (q.2 j)).1 + Ej q) :=
    (((hfl i).fst).add hEic).sub (((hfl j).fst).add hEjc)
  refine ⟨(Metric.closedBall (0 : Pos d) ρ).indicator (1 : Pos d → ℝ≥0∞) ∘
      fun q : ℝ × Config d N => ((flowAt Zf q.1 t (q.2 i)).1 + Ei q) - ((flowAt Zf q.1 t (q.2 j)).1 + Ej q),
    (measurable_const.indicator Metric.isClosed_closedBall.measurableSet).comp hc.measurable,
    fun u hu Y => ?_⟩
  simp only [Function.comp, hitDiff, Xhat, hEi u hu Y, hEj u hu Y]

theorem indicator_one_le {β : Type*} (S : Set β) (x : β) :
    S.indicator (1 : β → ℝ≥0∞) x ≤ 1 := by
  by_cases hx : x ∈ S
  · simp [hx]
  · simp [hx]

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ in
/-- **G5e-1.** Product of two hit majorants (l.2519-2523, 2531-2536): with the score weights transported
to time `t` (`aAt_flowAt`), `|T_p| |T_q| ≤ c² σ_t(z_i) σ_t(z_k) ∫∫ 1{hit_p(u)} 1{hit_q(u')} du du'`. -/
theorem tPair_mul_le_hit {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) :
    ∃ Cσ : ℝ, 0 ≤ Cσ ∧ ∀ (r₀ M δ H α r b h u₀ t : ℝ) (N : ℕ) (src : Finset (Fin N))
      (ξ : ℝ → ℝ) (Z : Config d N) (i j k l : Fin N), 0 < r → r ≤ 1 / 2 → 0 < b → 0 < h →
      1 < (N : ℝ) → (∀ u, |ξ u| ≤ 1) → t ∈ Icc (0 : ℝ) T → 0 ≤ u₀ → u₀ ≤ t →
      ENNReal.ofReal |tPair K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf src ξ Z i j| *
          ENNReal.ofReal |tPair K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf src ξ Z k l| ≤
        ENNReal.ofReal ((((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s))))) ^ 2) *
          (ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Z i)) *
            ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Z k))) *
          ∫⁻ u in Ioc u₀ t, ∫⁻ u' in Ioc u₀ t,
            (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inr ())) Z i j t u) *
              (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inr ())) Z k l t u') := by
  obtain ⟨Cσ, hCσ, hhit⟩ := tPair_le_hit hd hs hK2 hKb hr hχ hw hf₀ hsol hZ ha₀ hT hψ
  refine ⟨Cσ, hCσ, fun r₀ M δ H α r b h u₀ t N src ξ Z i j k l hr0 hr1 hb hh hN hξ ht hu₀ hu₀t => ?_⟩
  set c : ℝ := ((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s)))) with hc
  have hc0 : 0 ≤ c := by
    have hKc0 : 0 ≤ CK * 2 ^ (1 + s) * r ^ (-(1 + s)) :=
      (norm_nonneg _).trans (Kr_norm_le_const hd hs hKb hχ hr0 hr1 (0 : Pos d))
    have hN0 : (0 : ℝ) ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
    exact mul_nonneg (mul_nonneg hN0 (inv_nonneg.2 hh.le)) (mul_nonneg hCσ hKc0)
  set Ip : ℝ → ℝ≥0∞ := fun u => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inr ())) Z i j t u) with hIp
  set Iq : ℝ → ℝ≥0∞ := fun u => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inr ())) Z k l t u) with hIq
  have hwin : ∀ u ∈ Ioc u₀ t, u ∈ Icc (0 : ℝ) T := fun u hu =>
    ⟨hu₀.trans hu.1.le, hu.2.trans ht.2⟩
  have htr : ∀ (m n : Fin N) (I : ℝ → ℝ≥0∞), (I = fun u => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
      (hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inr ())) Z m n t u)) →
      ∫⁻ u in Ioc u₀ t, ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf u)
          (flowAt Zf u t (Z m))) * I u =
        ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Z m)) *
          ∫⁻ u in Ioc u₀ t, I u := by
    intro m n I hI
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
    simp only [KineticRiesz.Impl.LaneB.Vacuum.regSigma]
    rw [aAt_flowAt hd hs hK2 hKb hr hw hsol hZ (hwin u hu) ht]
  have h1 := hhit r₀ M δ H α r b h u₀ t N src ξ Z i j hr0 hr1 hb hh hN hξ ht hu₀ hu₀t
  have h2 := hhit r₀ M δ H α r b h u₀ t N src ξ Z k l hr0 hr1 hb hh hN hξ ht hu₀ hu₀t
  rw [htr i j Ip hIp] at h1
  rw [htr k l Iq hIq] at h2
  have hfinq : ∫⁻ u in Ioc u₀ t, Iq u ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Ioc u₀ t, (1 : ℝ≥0∞)) ?_ (lintegral_mono fun u => indicator_one_le _ _)
    rw [setLIntegral_const, one_mul, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hprod : (∫⁻ u in Ioc u₀ t, Ip u) * (∫⁻ u in Ioc u₀ t, Iq u) =
      ∫⁻ u in Ioc u₀ t, ∫⁻ u' in Ioc u₀ t, Ip u * Iq u' := by
    rw [← lintegral_mul_const' _ _ hfinq]
    refine lintegral_congr fun u => ?_
    rw [lintegral_const_mul' _ _ (ne_top_of_le_ne_top ENNReal.one_ne_top (indicator_one_le _ _))]
  calc ENNReal.ofReal |tPair K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf src ξ Z i j| *
        ENNReal.ofReal |tPair K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf src ξ Z k l|
      ≤ (ENNReal.ofReal c * (ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Z i)) *
            ∫⁻ u in Ioc u₀ t, Ip u)) *
          (ENNReal.ofReal c * (ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Z k)) *
            ∫⁻ u in Ioc u₀ t, Iq u)) := mul_le_mul' h1 h2
    _ = ENNReal.ofReal (c ^ 2) *
          (ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Z i)) *
            ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Z k))) *
          ((∫⁻ u in Ioc u₀ t, Ip u) * (∫⁻ u in Ioc u₀ t, Iq u)) := by
        rw [sq, ENNReal.ofReal_mul hc0]; ring
    _ = _ := by rw [hprod]

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5e-2 (one shared label, integrated).** Under the law `f_t^{⊗N}`, a two-edge tree rooted at the
score label: `E[σ_t(z_a)² 1{hit c₁a}(u) 1{hit c₂p₂}(u')] ≤ C r^{2d} + b⁻² P(¬ good(ext))`. -/
theorem one_shared_pi (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ a c₁ c₂ p₂ : Fin N, c₁ ≠ a → c₂ ≠ a → c₂ ≠ c₁ → (p₂ = a ∨ p₂ = c₁) →
      a ∉ ext → c₁ ∉ ext → c₂ ∉ ext →
      ∀ src : Finset (Fin N), (src \ ext).card ≤ 10 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ u ∈ Icc (max (t - H) 0) t, ∀ u' ∈ Icc (max (t - H) 0) t,
      ∫⁻ Y, ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Y a) ^ 2) *
            ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) Y c₁ a t u) *
              (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) Y c₂ p₂ t u'))
          ∂densAtN f t N ≤
        ENNReal.ofReal (C * r ^ (2 * d)) +
          ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} := by
  obtain ⟨C, hC0, N₀, hend⟩ := one_shared_end hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs
    ha₀ hT δ hδ0 hδ1
  refine ⟨C, hC0, N₀, fun N hN H M hR t ht b hb ext a c₁ c₂ p₂ h1a h2a h21 hp2 haE h1E h2E src hsrc r hrp hr1
    u hu u' hu' => ?_⟩
  have := isProbabilityMeasure_densAt hf₀ hsol ht
  have hwin : ∀ v ∈ Icc (max (t - H) 0) t, v ∈ Icc (0 : ℝ) T := fun v hv =>
    ⟨(le_max_right _ _).trans hv.1, hv.2.trans ht.2⟩
  set I₁ : Config d N → ℝ≥0∞ := fun Y => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) Y c₁ a t u) with hI₁d
  set I₂ : Config d N → ℝ≥0∞ := fun Y => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) Y c₂ p₂ t u') with hI₂d
  have hI₁ : Measurable I₁ := measurable_hitPos hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ H
    (alpha d e) (2 * r) src c₁ a ht (hwin u hu)
  have hI₂ : Measurable I₂ := measurable_hitPos hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ H
    (alpha d e) (2 * r) src c₂ p₂ ht (hwin u' hu')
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
      src hsrc r hrp hr1 u hu u' hu')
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
/-- **G5e-2 (two shared labels, integrated).** `E[σ_t(z_a)² 1{hit ca}(u) 1{hit ca}(u')] ≤ C r^d + b⁻² P(bad)`,
and `≤ C r^{2d}/|u-u'|^d + b⁻² P(bad)` for `u ≠ u'`. -/
theorem two_shared_pi (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ a c : Fin N, c ≠ a → a ∉ ext → c ∉ ext →
      ∀ src : Finset (Fin N), (src \ ext).card ≤ 10 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ u ∈ Icc (max (t - H) 0) t, ∀ u' ∈ Icc (max (t - H) 0) t,
      let J : ℝ≥0∞ := ∫⁻ Y, ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Y a) ^ 2) *
            ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) Y c a t u) *
              (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) Y c a t u'))
          ∂densAtN f t N
      let Bad : ℝ≥0∞ := ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y}
      J ≤ ENNReal.ofReal (C * r ^ d) + Bad ∧
        (u ≠ u' → J ≤ ENNReal.ofReal (C * r ^ (2 * d) / |u - u'| ^ d) + Bad) := by
  obtain ⟨C, hC0, N₀, hend⟩ := two_shared_end hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs
    ha₀ hT δ hδ0 hδ1
  refine ⟨C, hC0, N₀, fun N hN H M hR t ht b hb ext a c hca haE hcE src hsrc r hrp hr1 u hu u' hu' => ?_⟩
  intro J Bad
  have := isProbabilityMeasure_densAt hf₀ hsol ht
  have hwin : ∀ v ∈ Icc (max (t - H) 0) t, v ∈ Icc (0 : ℝ) T := fun v hv =>
    ⟨(le_max_right _ _).trans hv.1, hv.2.trans ht.2⟩
  set I₁ : Config d N → ℝ≥0∞ := fun Y => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) Y c a t u) with hI₁d
  set I₂ : Config d N → ℝ≥0∞ := fun Y => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) Y c a t u') with hI₂d
  have hI₁ : Measurable I₁ := measurable_hitPos hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ H
    (alpha d e) (2 * r) src c a ht (hwin u hu)
  have hI₂ : Measurable I₂ := measurable_hitPos hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ H
    (alpha d e) (2 * r) src c a ht (hwin u' hu')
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
        (hend N hN H M hR t ht b hb ext x hx a c hca haE hcE src hsrc r hrp hr1 u hu u' hu').1) hBd
  · intro hne
    rw [hJ]
    exact lintegral_pi_le_good_split (fun _ => densAt f t) (insert a {c}) hFm
      (GoodEvent 1 e r₀ δ H M Zf t ext) _ _ (fun x hx => (hmarg x).trans_le
        ((hend N hN H M hR t ht b hb ext x hx a c hca haE hcE src hsrc r hrp hr1 u hu u' hu').2 hne)) hBd

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5e-3 (K1).** One shared label between the pairs `(i,j)` and `(k,l)`, score weight at `i`:
`E[σ_t(z_i)² 1{hit ij}(u) 1{hit kl}(u')] ≤ C r^{2d} + b⁻² P(bad)` (the four shared-label configurations). -/
theorem one_shared_pair (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ i j k l : Fin N, i ≠ j → k ≠ l → (k = i ∨ k = j ∨ l = i ∨ l = j) →
      ¬ ((k = i ∧ l = j) ∨ (k = j ∧ l = i)) →
      i ∉ ext → j ∉ ext → k ∉ ext → l ∉ ext →
      ∀ src : Finset (Fin N), (src \ ext).card ≤ 10 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ u ∈ Icc (max (t - H) 0) t, ∀ u' ∈ Icc (max (t - H) 0) t,
      ∫⁻ Y, ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Y i) ^ 2) *
            ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) Y i j t u) *
              (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) Y k l t u'))
          ∂densAtN f t N ≤
        ENNReal.ofReal (C * r ^ (2 * d)) +
          ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} := by
  obtain ⟨C, hC0, N₀, h1⟩ := one_shared_pi hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs
    ha₀ hT δ hδ0 hδ1
  refine ⟨C, hC0, N₀, fun N hN H M hR t ht b hb ext i j k l hij hkl hsh hnot hiE hjE hkE hlE src hsrc r hrp
    hr1 u hu u' hu' => ?_⟩
  rcases hsh with h | h | h | h <;> subst h
  · -- k = i: a = k, c₁ = j, c₂ = l, p₂ = k
    have hlj : l ≠ j := fun h => hnot (Or.inl ⟨rfl, h⟩)
    refine (le_of_eq (lintegral_congr fun Y => ?_)).trans (h1 N hN H M hR t ht b hb ext k j l k hij.symm
      hkl.symm hlj (Or.inl rfl) hiE hjE hlE src hsrc r hrp hr1 u hu u' hu')
    rw [ind_hitDiff_swap src _ Y j k t u, ind_hitDiff_swap src _ Y l k t u']
  · -- k = j: a = i, c₁ = k, c₂ = l, p₂ = k
    have hli : l ≠ i := fun h => hnot (Or.inr ⟨rfl, h⟩)
    refine (le_of_eq (lintegral_congr fun Y => ?_)).trans (h1 N hN H M hR t ht b hb ext i k l k hij.symm
      hli hkl.symm (Or.inr rfl) hiE hjE hlE src hsrc r hrp hr1 u hu u' hu')
    rw [ind_hitDiff_swap src _ Y k i t u, ind_hitDiff_swap src _ Y l k t u']
  · -- l = i: a = l, c₁ = j, c₂ = k, p₂ = l
    have hkj : k ≠ j := fun h => hnot (Or.inr ⟨h, rfl⟩)
    refine (le_of_eq (lintegral_congr fun Y => ?_)).trans (h1 N hN H M hR t ht b hb ext l j k l hij.symm
      hkl hkj (Or.inl rfl) hiE hjE hkE src hsrc r hrp hr1 u hu u' hu')
    rw [ind_hitDiff_swap src _ Y j l t u]
  · -- l = j: a = i, c₁ = l, c₂ = k, p₂ = l
    have hki : k ≠ i := fun h => hnot (Or.inl ⟨h, rfl⟩)
    refine (le_of_eq (lintegral_congr fun Y => ?_)).trans (h1 N hN H M hR t ht b hb ext i l k l hij.symm
      hki hkl (Or.inr rfl) hiE hjE hkE src hsrc r hrp hr1 u hu u' hu')
    rw [ind_hitDiff_swap src _ Y l i t u]

end Regular

end KineticRiesz.Impl.LaneC.PropGradientAux
