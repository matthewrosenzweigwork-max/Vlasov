module

public import KineticRiesz.Impl.LaneC.PropGradientInterPair2
public import KineticRiesz.Impl.LaneC.PropGradientRemove
public import KineticRiesz.Impl.LaneC.PropGradientHilbert
public import KineticRiesz.Impl.LaneC.PropGradientInterRate2

/-!
**v2 (vacuity fix, coordinator ruling 2026-12-15):** `M` is quantified after `N₀`, inside `∀ N ≥ N₀, ∀ H M, ShiftRegime … M → …`,
so no constant depends on `M` and the hypothesis is satisfiable for large `N` (the frozen `M = N^{-m₀}` varies with `N`).
Derived from the v1 file of the same name without the `2` suffix by `Workers/B/tools/mk_v2.py`.

# prop:gradient, node G5-Q (the `Q^{col}` half): `‖A‖`-weighted intersecting-pair sum with the Hilbert rate

Author B. Replaces the sup-bound route of `qPair_intersecting_rate` (InterRate) by the route of reviewer C's
review (REVIEW_B_G5): the main term of the second moment of `Q^{col}` uses the Hilbert-space bound
`∫ ‖A_i^{ij}‖² d(f^{⊗(N-1)}) ≤ C (N^{-1/2} H^{-e})²` (`hilbert_bounds` clause 1, through `afield_hilbert`), so that
`D₀ = 𝒜 h² Z_b / r`, `Z_b = N^{-1/2} H^{-e}`; the deterministic sup bound `afieldBnd` of `Afield_norm_le` is used only in
the bad-event term.

* `Afield_update_eq`, `afield_hilbert`: identification of the displayed field with the Hilbert field and its `L²` bound;
* `one_shared_end_vel_gen`, `two_shared_end_vel_gen`: end estimates with a general root weight;
* `q_one_shared_pi`, `q_two_shared_pi` (+ pair-level `q_one_shared_pair_A`, `q_two_shared_pair_A`);
* `qPair_mul_le_hitA`, `qPair_pair_one_shared_A`, `qPair_pair_two_shared_A` (AM-GM `xy ≤ x² + y²` on `σ_p ‖A_p‖`);
* `qPair_intersecting_le_A` (count lemma; CONDITIONAL HELPER: hypothesis `∀ p ∈ Pr, p.1 ∉ I₂ ∧ p.2 ∉ I₂`,
  discharged by the caller, never a hypothesis of the provider), `qPair_intersecting_rate_A` (closed rate).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal

variable {d : ℕ}

section Split

variable {ι X : Type*} [DecidableEq ι] [MeasurableSpace X]

/-- A marginal at `x` only sees the integrand on configurations that agree with `x` off `S`. -/
theorem lmarginal_congr_off (μ : ι → Measure X) (S : Finset ι) {F G : (ι → X) → ℝ≥0∞} (x : ι → X)
    (h : ∀ Y : ι → X, (∀ l, l ∉ S → Y l = x l) → F Y = G Y) :
    (∫⋯∫⁻_S, F ∂μ) x = (∫⋯∫⁻_S, G ∂μ) x := by
  unfold lmarginal
  refine lintegral_congr fun y => h _ fun l hl => ?_
  simp [Function.updateFinset_def, hl]

/-- Good/bad splitting through an `S`-marginal, with a configuration-dependent bound on the good event. -/
theorem lintegral_pi_le_good_split' [Fintype ι] (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (S : Finset ι) {F : (ι → X) → ℝ≥0∞} (hF : Measurable F) (Good : (ι → X) → Prop)
    (A : (ι → X) → ℝ≥0∞) (B : ℝ≥0∞)
    (hA : ∀ x, Good x → (∫⋯∫⁻_S, F ∂μ) x ≤ A x) (hB : ∀ x, (∫⋯∫⁻_S, F ∂μ) x ≤ B) :
    ∫⁻ x, F x ∂Measure.pi μ ≤ ∫⁻ x, A x ∂Measure.pi μ + B * Measure.pi μ {x | ¬ Good x} := by
  rw [lintegral_pi_eq_lintegral_lmarginal μ S hF]
  calc ∫⁻ x, (∫⋯∫⁻_S, F ∂μ) x ∂Measure.pi μ
      ≤ ∫⁻ x, (A x + (toMeasurable (Measure.pi μ) {x | ¬ Good x}).indicator (fun _ => B) x)
          ∂Measure.pi μ := lintegral_mono fun x => by
        by_cases hx : Good x
        · exact (hA x hx).trans le_self_add
        · have hm : x ∈ toMeasurable (Measure.pi μ) {x | ¬ Good x} := subset_toMeasurable _ _ hx
          rw [indicator_of_mem hm]
          exact (hB x).trans le_add_self
    _ = ∫⁻ x, A x ∂Measure.pi μ + B * Measure.pi μ {x | ¬ Good x} := by
        rw [lintegral_add_right' _ ((measurable_const.indicator
            (measurableSet_toMeasurable _ _)).aemeasurable),
          lintegral_indicator_const (measurableSet_toMeasurable _ _), measure_toMeasurable]

end Split


section AfieldId

open Classical in
/-- Identification of the displayed field with the Hilbert-space field of eq:hilbert: with `i, j ∉ I₂`, the field
`A_i^{ij}` of `Afield` with sources `I₂` at the configuration `Y` with `i`-th coordinate replaced by `z` equals
`(N-1)⁻¹ ∑_{k ∈ I₂} H⁻¹ ∫ ξ L♮(z, Y_k)`, with `ξ ≡ 1` (`Achoice = true`) or the clamped ramp `1 - (t-u)/H`. -/
theorem Afield_update_eq (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ) (f : ℝ → Phase d → ℝ)
    {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ}
    (I₂ : Finset (Fin N)) (i j : Fin N) (hi : i ∉ I₂) (hj : j ∉ I₂) (Y : Config d N) (z : Phase d)
    (t : ℝ) (hH : 0 < H) (ht0 : 0 ≤ t) (Achoice : Bool)
    (hL : ∀ k ∈ I₂, IntervalIntegrable (fun w =>
      Lsharp K χ r₀ M N δ H α (f w) (flowAt Zf w t ((Function.update Y i z) i))
        (flowAt Zf w t ((Function.update Y i z) k))) volume (max (t - H) 0) t) :
    Afield K χ r₀ M δ H α f Zf I₂ (Function.update Y i z) i j t Achoice =
      ((N : ℝ) - 1)⁻¹ • ∑ k ∈ I₂, H⁻¹ • ∫ u in (max (t - H) 0)..t,
        (if Achoice then (1 : ℝ) else max 0 (min 1 (1 - (t - u) / H))) •
          Lsharp K χ r₀ M N δ H α (f u) (flowAt Zf u t z) (flowAt Zf u t (Y k)) := by
  have hk : ∀ k ∈ I₂, k ≠ i ∧ k ≠ j := fun k hk' => ⟨fun h => hi (h ▸ hk'), fun h => hj (h ▸ hk')⟩
  have hY : ∀ k ∈ I₂, Function.update Y i z k = Y k := fun k hk' =>
    Function.update_of_ne (hk k hk').1 _ _
  rw [Afield_eq_sum K χ r₀ M δ H α f Zf I₂ (Function.update Y i z) i j t Achoice hL,
    Finset.filter_true_of_mem hk, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk' => ?_
  simp only [aOne, Function.update_self, hY k hk']
  have hle : max (t - H) 0 ≤ t := max_le (by linarith) ht0
  cases Achoice
  · simp only [Bool.false_eq_true, ite_false]
    rw [smul_comm]
    congr 2
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hle] at hu
    have h1 : 0 ≤ 1 - (t - u) / H := by
      rw [sub_nonneg, div_le_one hH]; linarith [hu.1, le_max_left (t - H) 0]
    have h2 : 1 - (t - u) / H ≤ 1 := by
      have : 0 ≤ (t - u) / H := div_nonneg (by linarith [hu.2]) hH.le
      linarith
    rw [min_eq_right h2, max_eq_right h1]
  · simp only [ite_true, one_smul]
    rw [smul_comm]

end AfieldId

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
/-- **G5d, velocity kind, general weights.** Two-edge tree rooted at `a`, with any root weight `φ` and
child weights `g₁, g₂ ≤ C_w ω_t`: the marginal over `{a, c₁, c₂}` is `≤ (∫ φ) C_w² C r^{2d}` on the
exterior good event. -/
theorem one_shared_end_vel_gen (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ (ext : Finset (Fin N)) (x : Config d N),
      GoodEvent 1 e r₀ δ H M Zf t ext x →
      ∀ a c₁ c₂ p₂ : Fin N, c₁ ≠ a → c₂ ≠ a → c₂ ≠ c₁ → (p₂ = a ∨ p₂ = c₁) →
      a ∉ ext → c₁ ∉ ext → c₂ ∉ ext →
      ∀ src : Finset (Fin N), (src \ ext).card ≤ 10 → ∀ ζ : ℝ, ζ ∈ Icc (0 : ℝ) 1 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ u ∈ Icc (max (t - τ₀) 0) t, ∀ u' ∈ Icc (max (t - τ₀) 0) t,
      ∀ (φ g₁ g₂ : Phase d → ℝ≥0∞) (Cw : ℝ), 0 ≤ Cw → Measurable φ → Measurable g₁ → Measurable g₂ →
      (∀ z, g₁ z ≤ ENNReal.ofReal Cw * ENNReal.ofReal (shearWeight w t z)) →
      (∀ z, g₂ z ≤ ENNReal.ofReal Cw * ENNReal.ofReal (shearWeight w t z)) →
      (∫⋯∫⁻_(insert a {c₁, c₂}), (fun Y : Config d N =>
          φ (Y a) * (g₁ (Y c₁) * g₂ (Y c₂) *
              ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                  (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c₁ a t u) *
                (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                  (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c₂ p₂ t u'))))
        ∂(fun _ => (volume : Measure (Phase d)))) x ≤
        (∫⁻ z, φ z) * ENNReal.ofReal (Cw ^ 2 * (C * r ^ (2 * d))) := by
  obtain ⟨τ₀, hτ₀, Ct, hCt, N₀, htree⟩ := tree_estimate hd35 K s hs hK2 CK hKb hr w f₀ hw hf₀ T hT f Φ
    hsol Zf hZ χ hχ r₀ hr₀ hr₀d e κ K₀ hκ hαs δ hδ0 hδ1
  refine ⟨τ₀, hτ₀, (Ct * 2 ^ d) ^ 2, by positivity, N₀, fun N hN H M hR t ht ext x hGx a c₁ c₂
    p₂ h1a h2a h21 hp2 haE h1E h2E src hsrc ζ hζ r hrp hr1 u hu u' hu' φ g₁ g₂ Cw hCw hφm hg₁m hg₂m
    hg₁ hg₂ => ?_⟩
  set I₁ : Config d N → ℝ≥0∞ := fun Y => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c₁ a t u) with hI₁d
  set I₂ : Config d N → ℝ≥0∞ := fun Y => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c₂ p₂ t u') with hI₂d
  have hI₁ : Measurable I₁ := measurable_hitVel hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ
    (shiftRegime_H_pos hR) (alpha d e) (2 * r) src c₁ a ζ ht u
  have hI₂ : Measurable I₂ := measurable_hitVel hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ
    (shiftRegime_H_pos hR) (alpha d e) (2 * r) src c₂ p₂ ζ ht u'
  have hωc : Continuous fun z : Phase d => shearWeight w t z := by
    unfold shearWeight
    exact hw.2.1.continuous.comp (by fun_prop)
  have hωm : Measurable fun z => ENNReal.ofReal (shearWeight w t z) :=
    ENNReal.measurable_ofReal.comp hωc.measurable
  set G : Config d N → ℝ≥0∞ := fun Y => g₁ (Y c₁) * g₂ (Y c₂) * (I₁ Y * I₂ Y) with hGd
  have hGm : Measurable G :=
    ((hg₁m.comp (measurable_pi_apply c₁)).mul (hg₂m.comp (measurable_pi_apply c₂))).mul (hI₁.mul hI₂)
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
  have hinner : ∀ y, (∫⋯∫⁻_{c₁, c₂}, (fun Y => φ (Y a) * G Y) ∂(fun _ => volume))
      (Function.update x a y) ≤ φ y * (ENNReal.ofReal Cw ^ 2 * ENNReal.ofReal P) := by
    intro y
    rw [lmarginal_mul_left_of_notMem _ haS φ hGm, Function.update_self]
    gcongr _ * ?_
    have hle : G ≤ fun Y => ENNReal.ofReal Cw ^ 2 * W Y := fun Y => by
      calc G Y = g₁ (Y c₁) * g₂ (Y c₂) * (I₁ Y * I₂ Y) := rfl
        _ ≤ (ENNReal.ofReal Cw * ENNReal.ofReal (shearWeight w t (Y c₁))) *
              (ENNReal.ofReal Cw * ENNReal.ofReal (shearWeight w t (Y c₂))) * (I₁ Y * I₂ Y) := by
            gcongr
            · exact hg₁ _
            · exact hg₂ _
        _ = ENNReal.ofReal Cw ^ 2 * W Y := by simp only [hWd]; ring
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
      ≤ ∫⁻ y, φ y * (ENNReal.ofReal Cw ^ 2 * ENNReal.ofReal P) := lintegral_mono hinner
    _ = (∫⁻ y, φ y) * (ENNReal.ofReal Cw ^ 2 * ENNReal.ofReal P) := lintegral_mul_const _ hφm
    _ = (∫⁻ z, φ z) * ENNReal.ofReal (Cw ^ 2 * ((Ct * 2 ^ d) ^ 2 * r ^ (2 * d))) := by
        rw [← ENNReal.ofReal_pow hCw, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        simp only [hPd]
        ring


include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5d, velocity kind, general weights (two shared labels).** Root `a` with any weight `φ`, child `c` with weight
`g ≤ C_w ω_t`: the marginal over `{a, c}` of `φ(Y a) g(Y c) 1{hit c a}(u) 1{hit c a}(u')` is `≤ (∫ φ) C_w C r^d`, and
`≤ (∫ φ) C_w C r^{2d}/|u-u'|^d` for `u ≠ u'`, on the exterior good event. -/
theorem two_shared_end_vel_gen (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ (ext : Finset (Fin N)) (x : Config d N),
      GoodEvent 1 e r₀ δ H M Zf t ext x →
      ∀ a c : Fin N, c ≠ a → a ∉ ext → c ∉ ext →
      ∀ src : Finset (Fin N), (src \ ext).card ≤ 10 → ∀ ζ : ℝ, ζ ∈ Icc (0 : ℝ) 1 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ u ∈ Icc (max (t - τ₀) 0) t, ∀ u' ∈ Icc (max (t - τ₀) 0) t,
      ∀ (φ g : Phase d → ℝ≥0∞) (Cw : ℝ), 0 ≤ Cw → Measurable φ → Measurable g →
      (∀ z, g z ≤ ENNReal.ofReal Cw * ENNReal.ofReal (shearWeight w t z)) →
      let J : ℝ≥0∞ := (∫⋯∫⁻_(insert a {c}), (fun Y : Config d N =>
          φ (Y a) * (g (Y c) *
              ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                  (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c a t u) *
                (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                  (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c a t u'))))
        ∂(fun _ => (volume : Measure (Phase d)))) x
      J ≤ (∫⁻ z, φ z) * ENNReal.ofReal (Cw * (C * r ^ d)) ∧
        (u ≠ u' → J ≤ (∫⁻ z, φ z) * ENNReal.ofReal (Cw * (C * r ^ (2 * d) / |u - u'| ^ d))) := by
  obtain ⟨τ₀, hτ₀, Ct, hCt, N₀, htwo⟩ := two_hit hd35 K s hs hK2 CK hKb hr w f₀ hw hf₀ T hT f Φ
    hsol Zf hZ χ hχ r₀ hr₀ hr₀d e κ K₀ hκ hαs δ hδ0 hδ1
  refine ⟨τ₀, hτ₀, Ct * 2 ^ (2 * d), by positivity, N₀, fun N hN H M hR t ht ext x hGx a c hca
    haE hcE src hsrc ζ hζ r hrp hr1 u hu u' hu' φ g Cw hCw hφm hgm hg => ?_⟩
  intro J
  set I₁ : Config d N → ℝ≥0∞ := fun Y => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c a t u) with hI₁d
  set I₂ : Config d N → ℝ≥0∞ := fun Y => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c a t u') with hI₂d
  have hI₁ : Measurable I₁ := measurable_hitVel hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ
    (shiftRegime_H_pos hR) (alpha d e) (2 * r) src c a ζ ht u
  have hI₂ : Measurable I₂ := measurable_hitVel hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ
    (shiftRegime_H_pos hR) (alpha d e) (2 * r) src c a ζ ht u'
  have hωc : Continuous fun z : Phase d => shearWeight w t z := by
    unfold shearWeight
    exact hw.2.1.continuous.comp (by fun_prop)
  have hωm : Measurable fun z => ENNReal.ofReal (shearWeight w t z) :=
    ENNReal.measurable_ofReal.comp hωc.measurable
  set G : Config d N → ℝ≥0∞ := fun Y => g (Y c) * (I₁ Y * I₂ Y) with hGd
  have hGm : Measurable G := (hgm.comp (measurable_pi_apply c)).mul (hI₁.mul hI₂)
  have hFm : Measurable fun Y : Config d N => φ (Y a) * G Y :=
    (hφm.comp (measurable_pi_apply a)).mul hGm
  have haS : a ∉ ({c} : Finset (Fin N)) := by
    simpa only [Finset.mem_singleton] using hca.symm
  have hinner : ∀ y, (∫⋯∫⁻_{c}, (fun Y => φ (Y a) * G Y) ∂(fun _ => volume)) (Function.update x a y) ≤
      φ y * (ENNReal.ofReal Cw * ∫⁻ z, ENNReal.ofReal (shearWeight w t z) *
        I₁ (Function.update (Function.update x a y) c z) * I₂ (Function.update (Function.update x a y) c z)) := by
    intro y
    rw [lmarginal_mul_left_of_notMem _ haS φ hGm, Function.update_self]
    gcongr _ * ?_
    rw [lmarginal_singleton]
    show ∫⁻ z, G (Function.update (Function.update x a y) c z) ≤ _
    calc ∫⁻ z, G (Function.update (Function.update x a y) c z)
        ≤ ∫⁻ z, ENNReal.ofReal Cw * (ENNReal.ofReal (shearWeight w t z) *
            I₁ (Function.update (Function.update x a y) c z) *
              I₂ (Function.update (Function.update x a y) c z)) := by
          refine lintegral_mono fun z => ?_
          simp only [hGd, Function.update_self]
          calc g z * (I₁ (Function.update (Function.update x a y) c z) *
                I₂ (Function.update (Function.update x a y) c z))
              ≤ (ENNReal.ofReal Cw * ENNReal.ofReal (shearWeight w t z)) *
                (I₁ (Function.update (Function.update x a y) c z) *
                  I₂ (Function.update (Function.update x a y) c z)) := by gcongr; exact hg z
            _ = _ := by ring
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hJ : J ≤ ∫⁻ y, φ y * (ENNReal.ofReal Cw * ∫⁻ z, ENNReal.ofReal (shearWeight w t z) *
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
      J ≤ (∫⁻ z, φ z) * ENNReal.ofReal (Cw * B) := by
    intro B hB hy
    calc J ≤ _ := hJ
      _ ≤ ∫⁻ y, φ y * (ENNReal.ofReal Cw * ENNReal.ofReal B) :=
          lintegral_mono fun y => by gcongr; exact hy y
      _ = (∫⁻ y, φ y) * (ENNReal.ofReal Cw * ENNReal.ofReal B) := lintegral_mul_const _ hφm
      _ = (∫⁻ z, φ z) * ENNReal.ofReal (Cw * B) := by rw [ENNReal.ofReal_mul hCw]
  constructor
  · refine (hfin _ (by positivity) fun y => (hpt y).1).trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_))
    rw [mul_pow]
    have h2 : (2 : ℝ) ^ d ≤ 2 ^ (2 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h0 : 0 ≤ Cw * (Ct * r ^ d) := by positivity
    calc Cw * (Ct * (2 ^ d * r ^ d)) = (Cw * (Ct * r ^ d)) * 2 ^ d := by ring
      _ ≤ (Cw * (Ct * r ^ d)) * 2 ^ (2 * d) := mul_le_mul_of_nonneg_left h2 h0
      _ = Cw * (Ct * 2 ^ (2 * d) * r ^ d) := by ring
  · intro hne
    refine (hfin _ (by positivity) fun y => (hpt y).2 hne).trans (le_of_eq ?_)
    congr 2
    rw [mul_pow]
    ring


include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G2 for the displayed field (`i, j ∉ I₂`).** `sup_z ‖A_i^{ij}(z, ·)‖_{L²} ≤ C Z`: the Hilbert bound `hilbert_bounds`
(clause 1) transported to `Afield` through `Afield_update_eq`; the shifted coordinate `i` is not among the sources. -/
theorem afield_hilbert (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) (he : 0 < e) (he2 : e < 1 / 2)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ (I₂ : Finset (Fin N)) (Achoice : Bool) (i j : Fin N), i ∉ I₂ → j ∉ I₂ →
      ∀ z : Phase d,
      ∫⁻ Y, ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ (Function.update Y i z) i j t Achoice‖ₑ ^ 2
          ∂(densAtN f t N) ≤
        ENNReal.ofReal ((C * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e))) ^ 2) := by
  obtain ⟨C, hC, N₀, hbd⟩ := hilbert_bounds hd35 K s hs hK2 CK hKb hr w f₀ hw hf₀ T hT f Φ hsol Zf hZ χ hχ
    r₀ hr₀ hr₀d e κ K₀ hκ hαs he he2 δ hδ0 hδ1
  refine ⟨C, hC, N₀, fun N hN H M hR t ht I₂ Achoice i j hi hj z => ?_⟩
  have hH : 0 < H := shiftRegime_H_pos hR
  set ξ : ℝ → ℝ := fun u => if Achoice then 1 else max 0 (min 1 (1 - (t - u) / H)) with hξd
  have hξm : Measurable ξ := by
    cases Achoice
    · simp only [hξd, Bool.false_eq_true, ite_false]
      exact (continuous_const.max (continuous_const.min
        (continuous_const.sub ((continuous_const.sub continuous_id).div_const H)))).measurable
    · simp only [hξd, ite_true]
      exact measurable_const
  have hξ : ∀ u, |ξ u| ≤ 1 := by
    intro u
    cases Achoice
    · simp only [hξd, Bool.false_eq_true, ite_false]
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le (by norm_num) (min_le_left _ _)
    · simp [hξd]
  obtain ⟨h1, -, -⟩ := hbd N hN H M hR t ht I₂ ξ hξm hξ
  refine le_trans (le_of_eq ?_) (h1 z)
  refine lintegral_congr fun Y => ?_
  rw [Afield_update_eq K χ r₀ M δ H (alpha d e) f Zf I₂ i j hi hj Y z t hH ht.1 Achoice
    (fun k hk' => Lsharp_intervalIntegrable hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ hH (alpha d e)
      (Function.update Y i z) i k ht)]


include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5 (Q-version, `‖A‖`-weighted, one shared label), integrated.** Under the law `f_t^{⊗N}`: the root `a` carries the
displayed field `A_a^{a c₁}` (sources `I₂ ∌ a, c₁, c₂`) and the score weight `σ_t(z_a)^{ka} σ_t(z_{c₁})^{kc}`
(`ka, kc ≤ 2`); with a two-edge hit tree `{a,c₁}`, `{c₂,p₂}` (`p₂ ∈ {a,c₁}`):
`E[σ^{ka}σ^{kc} ‖A‖² 1_{ac₁}(u) 1_{c₂p₂}(u')] ≤ C r^{2d} Z² + b^{-(ka+kc)} Ab² P(¬ good(ext))`, with
`Z = N^{-1/2} H^{-e}`. The main term has NO sup bound on `A`: it uses `hilbert_bounds` through `afield_hilbert`. -/
theorem q_one_shared_pi (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) (he : 0 < e) (he2 : e < 1 / 2)
    {a₀ : Phase d → ℝ} {C₀ : ℝ} (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ (I₂ : Finset (Fin N)) (Achoice : Bool) (Ab : ℝ),
      (∀ (Z : Config d N) (m n : Fin N), ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Z m n t Achoice‖ ≤ Ab) →
      ∀ a c₁ c₂ p₂ : Fin N, c₁ ≠ a → c₂ ≠ a → c₂ ≠ c₁ → (p₂ = a ∨ p₂ = c₁) →
      a ∉ ext → c₁ ∉ ext → c₂ ∉ ext → a ∉ I₂ → c₁ ∉ I₂ → c₂ ∉ I₂ →
      ∀ src : Finset (Fin N), (src \ ext).card ≤ 10 → ∀ ζ : ℝ, ζ ∈ Icc (0 : ℝ) 1 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ u ∈ Icc (max (t - τ₀) 0) t, ∀ u' ∈ Icc (max (t - τ₀) 0) t, ∀ ka kc : ℕ, ka ≤ 2 → kc ≤ 2 →
      ∫⁻ Y, ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Y a) ^ ka *
            KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Y c₁) ^ kc) *
          (‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Y a c₁ t Achoice‖ₑ ^ 2 *
            ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y a c₁ t u) *
              (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c₂ p₂ t u')))
          ∂densAtN f t N ≤
        ENNReal.ofReal (C * r ^ (2 * d) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2) +
          ENNReal.ofReal (b⁻¹ ^ (ka + kc) * Ab ^ 2) *
            densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} := by
  obtain ⟨τ₀, hτ₀, Ce, hCe, N₁, hend⟩ := one_shared_end_vel_gen hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d
    hκ hαs hT δ hδ0 hδ1
  obtain ⟨CH, hCH, N₂, hhil⟩ := afield_hilbert hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs he he2
    hT δ hδ0 hδ1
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
  refine ⟨τ₀, hτ₀, Cg ^ 3 * Wm * Ce * CH ^ 2, by positivity, max N₁ N₂, fun N hN H M hR t ht b hb ext I₂ Achoice Ab
    hAb a c₁ c₂ p₂ h1a h2a h21 hp2 haE h1E h2E haI h1I h2I src hsrc ζ hζ r hrp hr1 u hu u' hu' ka kc hka hkc => ?_⟩
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN₂ : N₂ ≤ N := (le_max_right _ _).trans hN
  have hH : 0 < H := shiftRegime_H_pos hR
  have := isProbabilityMeasure_densAt hf₀ hsol ht
  set Ia : Config d N → ℝ≥0∞ := fun Y => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y a c₁ t u) with hIad
  set Ib : Config d N → ℝ≥0∞ := fun Y => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c₂ p₂ t u') with hIbd
  have hIa : Measurable Ia := measurable_hitVel hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ hH (alpha d e)
    (2 * r) src a c₁ ζ ht u
  have hIb : Measurable Ib := measurable_hitVel hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ hH (alpha d e)
    (2 * r) src c₂ p₂ ζ ht u'
  have hfc : Continuous (f t) := (hsol.regular t ht).1.continuous
  have hfm : Measurable fun z => ENNReal.ofReal (f t z) := ENNReal.measurable_ofReal.comp hfc.measurable
  have hf0 : ∀ z, 0 ≤ f t z := fun z => hsol.nonneg t ht z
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
  have hωc : Continuous fun z : Phase d => shearWeight w t z := by
    unfold shearWeight
    exact hw.2.1.continuous.comp (by fun_prop)
  have hωm : Measurable fun z => ENNReal.ofReal (shearWeight w t z) :=
    ENNReal.measurable_ofReal.comp hωc.measurable
  have hAc : Continuous fun Z : Config d N => Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Z a c₁ t Achoice :=
    Afield_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ hH (alpha d e) I₂ a c₁ ht Achoice
  have hAm : Measurable fun Y : Config d N => ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Y a c₁ t Achoice‖ₑ ^ 2 :=
    (hAc.measurable.enorm).pow_const 2
  -- the root weight, a function of the root coordinate at the fixed off-`S` configuration `x`
  set φ : Config d N → Phase d → ℝ≥0∞ := fun x z => ENNReal.ofReal (f t z) * ENNReal.ofReal (σ z ^ ka) *
    ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ (Function.update x a z) a c₁ t Achoice‖ₑ ^ 2 with hφd
  have hφjm : Measurable fun p : Config d N × Phase d => φ p.1 p.2 := by
    have hup : Continuous fun p : Config d N × Phase d => Function.update p.1 a p.2 :=
      continuous_fst.update a continuous_snd
    have h1 : Measurable fun p : Config d N × Phase d => ENNReal.ofReal (f t p.2) * ENNReal.ofReal (σ p.2 ^ ka) :=
      (hfm.comp measurable_snd).mul (ENNReal.measurable_ofReal.comp ((hσm.comp measurable_snd).pow_const ka))
    have h2 : Measurable fun p : Config d N × Phase d =>
        ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ (Function.update p.1 a p.2) a c₁ t Achoice‖ₑ ^ 2 :=
      ((hAc.comp hup).measurable.enorm).pow_const 2
    exact h1.mul h2
  have hφm : ∀ x, Measurable (φ x) := fun x => hφjm.comp (measurable_const.prodMk measurable_id)
  set Kc : ℝ≥0∞ := ENNReal.ofReal (Cg ^ 2 * (Ce * r ^ (2 * d))) with hKcd
  set F : Config d N → ℝ≥0∞ := fun Y => ENNReal.ofReal (σ (Y a) ^ ka * σ (Y c₁) ^ kc) *
    (‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Y a c₁ t Achoice‖ₑ ^ 2 * (Ia Y * Ib Y)) with hFd
  have hFm : Measurable F :=
    (ENNReal.measurable_ofReal.comp (((hσm.comp (measurable_pi_apply a)).pow_const ka).mul
      ((hσm.comp (measurable_pi_apply c₁)).pow_const kc))).mul (hAm.mul (hIa.mul hIb))
  have hg : ∀ k : ℕ, k ≤ 2 → ∀ z, ENNReal.ofReal (f t z) * ENNReal.ofReal (σ z ^ k) ≤
      ENNReal.ofReal Cg * ENNReal.ofReal (shearWeight w t z) := fun k hk z => by
    rw [← ENNReal.ofReal_mul (hf0 z), ← ENNReal.ofReal_mul hCg0]
    exact ENNReal.ofReal_le_ofReal (hCg t ht b hb k hk z)
  have hgm : ∀ k : ℕ, Measurable fun z => ENNReal.ofReal (f t z) * ENNReal.ofReal (σ z ^ k) := fun k =>
    hfm.mul (ENNReal.measurable_ofReal.comp (hσm.pow_const k))
  have haS : a ∉ ({c₁, c₂} : Finset (Fin N)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm h1a, Ne.symm h2a⟩
  have h1S : c₁ ∉ ({c₂} : Finset (Fin N)) := by simpa using h21.symm
  have : SigmaFinite ((volume : Measure (Phase d)).withDensity fun z => ENNReal.ofReal (f t z)) := by
    change SigmaFinite (densAt f t); infer_instance
  show ∫⁻ Y, F Y ∂Measure.pi (fun _ : Fin N => densAt f t) ≤ _
  refine (lintegral_pi_le_good_split' (fun _ => densAt f t) (insert a {c₁, c₂}) hFm
    (GoodEvent 1 e r₀ δ H M Zf t ext) (fun x => (∫⁻ z, φ x z) * Kc)
    (ENNReal.ofReal (b⁻¹ ^ (ka + kc) * Ab ^ 2)) (fun x hx => ?_) (fun x => ?_)).trans ?_
  · -- good event: the end estimate with root weight `φ x`
    have hmarg : (∫⋯∫⁻_(insert a {c₁, c₂}), F ∂(fun _ => densAt f t)) x =
        (∫⋯∫⁻_(insert a {c₁, c₂}), (fun Y => φ x (Y a) * (
          (ENNReal.ofReal (f t (Y c₁)) * ENNReal.ofReal (σ (Y c₁) ^ kc)) *
            ENNReal.ofReal (f t (Y c₂)) *
            ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c₁ a t u) *
              (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c₂ p₂ t u'))))
          ∂(fun _ => (volume : Measure (Phase d)))) x := by
      unfold densAt
      rw [lmarginal_withDensity _ hfm _ hFm]
      refine lmarginal_congr_off _ _ x fun Y hY => ?_
      have hA : Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Y a c₁ t Achoice =
          Afield K χ r₀ M δ H (alpha d e) f Zf I₂ (Function.update x a (Y a)) a c₁ t Achoice := by
        refine Afield_congr K χ r₀ M δ H (alpha d e) f Zf (by simp) (fun k hk hka hkc => ?_) t Achoice
        have hkS : k ∉ insert a ({c₁, c₂} : Finset (Fin N)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hka, hkc, fun h => h2I (h ▸ hk)⟩
        rw [hY k hkS, Function.update_of_ne hka]
      rw [Finset.prod_insert haS, Finset.prod_insert h1S, Finset.prod_singleton]
      simp only [hFd, hφd, hA, ind_hitDiff_swap src _ Y a c₁ t u]
      rw [ENNReal.ofReal_mul (pow_nonneg (hσ0 _) _)]
      simp only [Ia, Ib]
      ring
    rw [hmarg]
    refine (hend N hN₁ H M hR t ht ext x hx a c₁ c₂ p₂ h1a h2a h21 hp2 haE h1E h2E src hsrc ζ hζ r hrp hr1 u hu u'
      hu' (φ x) _ _ Cg hCg0 (hφm x) (hgm kc) (hfm) (hg kc hkc) ?_).trans le_rfl
    intro z
    simpa using hg 0 (Nat.zero_le _) z
  · -- the bad part: sup bounds
    refine (lmarginal_mono (fun Y => ?_) x).trans (le_of_eq (lmarginal_const_prob _ _ _ x))
    simp only [hFd]
    have hAb0 : 0 ≤ Ab := (norm_nonneg _).trans (hAb Y a c₁)
    have hAY : ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Y a c₁ t Achoice‖ₑ ^ 2 ≤ ENNReal.ofReal (Ab ^ 2) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hAb Y a c₁) 2)
    have hσk : σ (Y a) ^ ka * σ (Y c₁) ^ kc ≤ b⁻¹ ^ (ka + kc) := by
      rw [pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (hσ0 _) (hσb _) _) (pow_le_pow_left₀ (hσ0 _) (hσb _) _)
        (pow_nonneg (hσ0 _) _) (pow_nonneg (inv_nonneg.2 hb.le) _)
    calc ENNReal.ofReal (σ (Y a) ^ ka * σ (Y c₁) ^ kc) *
          (‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Y a c₁ t Achoice‖ₑ ^ 2 * (Ia Y * Ib Y))
        ≤ ENNReal.ofReal (b⁻¹ ^ (ka + kc)) * (ENNReal.ofReal (Ab ^ 2) * (1 * 1)) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hσk) (mul_le_mul' hAY
            (mul_le_mul' (indicator_one_le _ _) (indicator_one_le _ _)))
      _ = ENNReal.ofReal (b⁻¹ ^ (ka + kc) * Ab ^ 2) := by
          rw [mul_one, mul_one, ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.2 hb.le) _)]
  · -- integrate the root weight: Hilbert bound for `A`, `∫ f σ^{ka} ≤ Cg Wm`
    refine add_le_add ?_ le_rfl
    have hint : ∫⁻ x, (∫⁻ z, φ x z) * Kc ∂Measure.pi (fun _ : Fin N => densAt f t) =
        (∫⁻ x, (∫⁻ z, φ x z) ∂Measure.pi (fun _ : Fin N => densAt f t)) * Kc :=
      lintegral_mul_const _ hφjm.lintegral_prod_right'
    rw [hint]
    have hswap : ∫⁻ x, (∫⁻ z, φ x z) ∂Measure.pi (fun _ : Fin N => densAt f t) =
        ∫⁻ z, (∫⁻ x, φ x z ∂Measure.pi (fun _ : Fin N => densAt f t)) :=
      lintegral_lintegral_swap hφjm.aemeasurable
    rw [hswap]
    have hZ0 : 0 ≤ ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) := by
      have hN0 : (0 : ℝ) < N := by
        have := hR.1; linarith [(show (0:ℝ) ≤ 2 from by norm_num)]
      exact mul_nonneg (Real.rpow_nonneg hN0.le _) (Real.rpow_nonneg hH.le _)
    have hin : ∀ z, ∫⁻ x, φ x z ∂Measure.pi (fun _ : Fin N => densAt f t) ≤
        ENNReal.ofReal (f t z) * ENNReal.ofReal (σ z ^ ka) *
          ENNReal.ofReal ((CH * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e))) ^ 2) := fun z => by
      simp only [hφd]
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
      exact mul_le_mul' le_rfl (hhil N hN₂ H M hR t ht I₂ Achoice a c₁ haI h1I z)
    calc (∫⁻ z, ∫⁻ x, φ x z ∂Measure.pi (fun _ : Fin N => densAt f t)) * Kc
        ≤ (∫⁻ z, ENNReal.ofReal (f t z) * ENNReal.ofReal (σ z ^ ka) *
            ENNReal.ofReal ((CH * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e))) ^ 2)) * Kc :=
          mul_le_mul' (lintegral_mono hin) le_rfl
      _ = (∫⁻ z, ENNReal.ofReal (f t z) * ENNReal.ofReal (σ z ^ ka)) *
            ENNReal.ofReal ((CH * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e))) ^ 2) * Kc := by
          rw [lintegral_mul_const _ (hgm ka)]
      _ ≤ (ENNReal.ofReal Cg * ENNReal.ofReal Wm) *
            ENNReal.ofReal ((CH * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e))) ^ 2) * Kc := by
          refine mul_le_mul' (mul_le_mul' ?_ le_rfl) le_rfl
          calc ∫⁻ z, ENNReal.ofReal (f t z) * ENNReal.ofReal (σ z ^ ka)
              ≤ ∫⁻ z, ENNReal.ofReal Cg * ENNReal.ofReal (shearWeight w t z) :=
                lintegral_mono fun z => hg ka hka z
            _ = ENNReal.ofReal Cg * ∫⁻ z, ENNReal.ofReal (shearWeight w t z) := lintegral_const_mul _ hωm
            _ = ENNReal.ofReal Cg * ENNReal.ofReal Wm := by
                rw [lintegral_shearWeight_eq hw t, hWm, ENNReal.ofReal_toReal hwint]
      _ = ENNReal.ofReal (Cg ^ 3 * Wm * Ce * CH ^ 2 * r ^ (2 * d) *
            ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2) := by
          rw [hKcd, ← ENNReal.ofReal_mul hCg0, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring


include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5 (Q-version, `‖A‖`-weighted, two shared labels), integrated.** Both hits are the same pair `{a,c₁}`:
`E[σ^{ka}σ^{kc} ‖A_a^{ac}‖² 1_{ac}(u) 1_{ac}(u')] ≤ C r^d Z² + b^{-(ka+kc)} Ab² P(¬ good(ext))`, and
`≤ C r^{2d} |u-u'|^{-d} Z² + …` for `u ≠ u'`; `Z = N^{-1/2} H^{-e}`. -/
theorem q_two_shared_pi (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) (he : 0 < e) (he2 : e < 1 / 2)
    {a₀ : Phase d → ℝ} {C₀ : ℝ} (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ (I₂ : Finset (Fin N)) (Achoice : Bool) (Ab : ℝ),
      (∀ (Z : Config d N) (m n : Fin N), ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Z m n t Achoice‖ ≤ Ab) →
      ∀ a c : Fin N, c ≠ a → a ∉ ext → c ∉ ext → a ∉ I₂ → c ∉ I₂ →
      ∀ src : Finset (Fin N), (src \ ext).card ≤ 10 → ∀ ζ : ℝ, ζ ∈ Icc (0 : ℝ) 1 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ u ∈ Icc (max (t - τ₀) 0) t, ∀ u' ∈ Icc (max (t - τ₀) 0) t, ∀ ka kc : ℕ, ka ≤ 2 → kc ≤ 2 →
      let J : ℝ≥0∞ := ∫⁻ Y, ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Y a) ^ ka *
            KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Y c) ^ kc) *
          (‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Y a c t Achoice‖ₑ ^ 2 *
            ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y a c t u) *
              (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y a c t u')))
          ∂densAtN f t N
      let Bad : ℝ≥0∞ := ENNReal.ofReal (b⁻¹ ^ (ka + kc) * Ab ^ 2) *
        densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y}
      J ≤ ENNReal.ofReal (C * r ^ d * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2) + Bad ∧
        (u ≠ u' → J ≤ ENNReal.ofReal (C * r ^ (2 * d) / |u - u'| ^ d *
          ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2) + Bad) := by
  obtain ⟨τ₀, hτ₀, Ce, hCe, N₁, hend⟩ := two_shared_end_vel_gen hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d
    hκ hαs hT δ hδ0 hδ1
  obtain ⟨CH, hCH, N₂, hhil⟩ := afield_hilbert hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs he he2
    hT δ hδ0 hδ1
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
  refine ⟨τ₀, hτ₀, Cg ^ 2 * Wm * Ce * CH ^ 2, by positivity, max N₁ N₂, fun N hN H M hR t ht b hb ext I₂ Achoice Ab
    hAb a c h1a haE h1E haI h1I src hsrc ζ hζ r hrp hr1 u hu u' hu' ka kc hka hkc => ?_⟩
  intro J Bad
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN₂ : N₂ ≤ N := (le_max_right _ _).trans hN
  have hH : 0 < H := shiftRegime_H_pos hR
  have := isProbabilityMeasure_densAt hf₀ hsol ht
  set Ia : Config d N → ℝ≥0∞ := fun Y => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y a c t u) with hIad
  set Ib : Config d N → ℝ≥0∞ := fun Y => (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y a c t u') with hIbd
  have hIa : Measurable Ia := measurable_hitVel hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ hH (alpha d e)
    (2 * r) src a c ζ ht u
  have hIb : Measurable Ib := measurable_hitVel hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ hH (alpha d e)
    (2 * r) src a c ζ ht u'
  have hfc : Continuous (f t) := (hsol.regular t ht).1.continuous
  have hfm : Measurable fun z => ENNReal.ofReal (f t z) := ENNReal.measurable_ofReal.comp hfc.measurable
  have hf0 : ∀ z, 0 ≤ f t z := fun z => hsol.nonneg t ht z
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
  have hωc : Continuous fun z : Phase d => shearWeight w t z := by
    unfold shearWeight
    exact hw.2.1.continuous.comp (by fun_prop)
  have hωm : Measurable fun z => ENNReal.ofReal (shearWeight w t z) :=
    ENNReal.measurable_ofReal.comp hωc.measurable
  have hAc : Continuous fun Z : Config d N => Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Z a c t Achoice :=
    Afield_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ hH (alpha d e) I₂ a c ht Achoice
  have hAm : Measurable fun Y : Config d N => ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Y a c t Achoice‖ₑ ^ 2 :=
    (hAc.measurable.enorm).pow_const 2
  set φ : Config d N → Phase d → ℝ≥0∞ := fun x z => ENNReal.ofReal (f t z) * ENNReal.ofReal (σ z ^ ka) *
    ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ (Function.update x a z) a c t Achoice‖ₑ ^ 2 with hφd
  have hφjm : Measurable fun p : Config d N × Phase d => φ p.1 p.2 := by
    have hup : Continuous fun p : Config d N × Phase d => Function.update p.1 a p.2 :=
      continuous_fst.update a continuous_snd
    have h1 : Measurable fun p : Config d N × Phase d => ENNReal.ofReal (f t p.2) * ENNReal.ofReal (σ p.2 ^ ka) :=
      (hfm.comp measurable_snd).mul (ENNReal.measurable_ofReal.comp ((hσm.comp measurable_snd).pow_const ka))
    have h2 : Measurable fun p : Config d N × Phase d =>
        ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ (Function.update p.1 a p.2) a c t Achoice‖ₑ ^ 2 :=
      ((hAc.comp hup).measurable.enorm).pow_const 2
    exact h1.mul h2
  have hφm : ∀ x, Measurable (φ x) := fun x => hφjm.comp (measurable_const.prodMk measurable_id)
  set F : Config d N → ℝ≥0∞ := fun Y => ENNReal.ofReal (σ (Y a) ^ ka * σ (Y c) ^ kc) *
    (‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Y a c t Achoice‖ₑ ^ 2 * (Ia Y * Ib Y)) with hFd
  have hFm : Measurable F :=
    (ENNReal.measurable_ofReal.comp (((hσm.comp (measurable_pi_apply a)).pow_const ka).mul
      ((hσm.comp (measurable_pi_apply c)).pow_const kc))).mul (hAm.mul (hIa.mul hIb))
  have hg : ∀ k : ℕ, k ≤ 2 → ∀ z, ENNReal.ofReal (f t z) * ENNReal.ofReal (σ z ^ k) ≤
      ENNReal.ofReal Cg * ENNReal.ofReal (shearWeight w t z) := fun k hk z => by
    rw [← ENNReal.ofReal_mul (hf0 z), ← ENNReal.ofReal_mul hCg0]
    exact ENNReal.ofReal_le_ofReal (hCg t ht b hb k hk z)
  have hgm : ∀ k : ℕ, Measurable fun z => ENNReal.ofReal (f t z) * ENNReal.ofReal (σ z ^ k) := fun k =>
    hfm.mul (ENNReal.measurable_ofReal.comp (hσm.pow_const k))
  have haS : a ∉ ({c} : Finset (Fin N)) := by simpa using h1a.symm
  have : SigmaFinite ((volume : Measure (Phase d)).withDensity fun z => ENNReal.ofReal (f t z)) := by
    change SigmaFinite (densAt f t); infer_instance
  have hZ0 : 0 ≤ ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) := by
    have hN0 : (0 : ℝ) < N := by
      have := hR.1; linarith [(show (0:ℝ) ≤ 2 from by norm_num)]
    exact mul_nonneg (Real.rpow_nonneg hN0.le _) (Real.rpow_nonneg hH.le _)
  -- the good-event marginal in root form
  have hmarg : ∀ x : Config d N, (∫⋯∫⁻_(insert a {c}), F ∂(fun _ => densAt f t)) x =
        (∫⋯∫⁻_(insert a {c}), (fun Y => φ x (Y a) * (
          (ENNReal.ofReal (f t (Y c)) * ENNReal.ofReal (σ (Y c) ^ kc)) *
            ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c a t u) *
              (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c a t u'))))
          ∂(fun _ => (volume : Measure (Phase d)))) x := by
    intro x
    unfold densAt
    rw [lmarginal_withDensity _ hfm _ hFm]
    refine lmarginal_congr_off _ _ x fun Y hY => ?_
    have hA : Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Y a c t Achoice =
        Afield K χ r₀ M δ H (alpha d e) f Zf I₂ (Function.update x a (Y a)) a c t Achoice := by
      refine Afield_congr K χ r₀ M δ H (alpha d e) f Zf (by simp) (fun k hk hka hkc => ?_) t Achoice
      have hkS : k ∉ insert a ({c} : Finset (Fin N)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hka, hkc⟩
      rw [hY k hkS, Function.update_of_ne hka]
    rw [Finset.prod_insert haS, Finset.prod_singleton]
    simp only [hFd, hφd, hA, ind_hitDiff_swap src _ Y a c t u, ind_hitDiff_swap src _ Y a c t u']
    rw [ENNReal.ofReal_mul (pow_nonneg (hσ0 _) _)]
    simp only [Ia, Ib]
    ring
  -- bad part
  have hbad : ∀ x : Config d N, (∫⋯∫⁻_(insert a {c}), F ∂(fun _ => densAt f t)) x ≤
      ENNReal.ofReal (b⁻¹ ^ (ka + kc) * Ab ^ 2) := by
    intro x
    refine (lmarginal_mono (fun Y => ?_) x).trans (le_of_eq (lmarginal_const_prob _ _ _ x))
    simp only [hFd]
    have hAY : ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Y a c t Achoice‖ₑ ^ 2 ≤ ENNReal.ofReal (Ab ^ 2) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hAb Y a c) 2)
    have hσk : σ (Y a) ^ ka * σ (Y c) ^ kc ≤ b⁻¹ ^ (ka + kc) := by
      rw [pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (hσ0 _) (hσb _) _) (pow_le_pow_left₀ (hσ0 _) (hσb _) _)
        (pow_nonneg (hσ0 _) _) (pow_nonneg (inv_nonneg.2 hb.le) _)
    calc ENNReal.ofReal (σ (Y a) ^ ka * σ (Y c) ^ kc) *
          (‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Y a c t Achoice‖ₑ ^ 2 * (Ia Y * Ib Y))
        ≤ ENNReal.ofReal (b⁻¹ ^ (ka + kc)) * (ENNReal.ofReal (Ab ^ 2) * (1 * 1)) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hσk) (mul_le_mul' hAY
            (mul_le_mul' (indicator_one_le _ _) (indicator_one_le _ _)))
      _ = ENNReal.ofReal (b⁻¹ ^ (ka + kc) * Ab ^ 2) := by
          rw [mul_one, mul_one, ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.2 hb.le) _)]
  -- integrating the root weight
  have hroot : (∫⁻ x, (∫⁻ z, φ x z) ∂Measure.pi (fun _ : Fin N => densAt f t)) ≤
      ENNReal.ofReal (Cg * Wm * CH ^ 2 * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2) := by
    have hswap : ∫⁻ x, (∫⁻ z, φ x z) ∂Measure.pi (fun _ : Fin N => densAt f t) =
        ∫⁻ z, (∫⁻ x, φ x z ∂Measure.pi (fun _ : Fin N => densAt f t)) :=
      lintegral_lintegral_swap hφjm.aemeasurable
    rw [hswap]
    have hin : ∀ z, ∫⁻ x, φ x z ∂Measure.pi (fun _ : Fin N => densAt f t) ≤
        ENNReal.ofReal (f t z) * ENNReal.ofReal (σ z ^ ka) *
          ENNReal.ofReal ((CH * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e))) ^ 2) := fun z => by
      simp only [hφd]
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
      exact mul_le_mul' le_rfl (hhil N hN₂ H M hR t ht I₂ Achoice a c haI h1I z)
    calc (∫⁻ z, ∫⁻ x, φ x z ∂Measure.pi (fun _ : Fin N => densAt f t))
        ≤ ∫⁻ z, ENNReal.ofReal (f t z) * ENNReal.ofReal (σ z ^ ka) *
            ENNReal.ofReal ((CH * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e))) ^ 2) :=
          lintegral_mono hin
      _ = (∫⁻ z, ENNReal.ofReal (f t z) * ENNReal.ofReal (σ z ^ ka)) *
            ENNReal.ofReal ((CH * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e))) ^ 2) := by
          rw [lintegral_mul_const _ (hgm ka)]
      _ ≤ (ENNReal.ofReal Cg * ENNReal.ofReal Wm) *
            ENNReal.ofReal ((CH * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e))) ^ 2) := by
          refine mul_le_mul' ?_ le_rfl
          calc ∫⁻ z, ENNReal.ofReal (f t z) * ENNReal.ofReal (σ z ^ ka)
              ≤ ∫⁻ z, ENNReal.ofReal Cg * ENNReal.ofReal (shearWeight w t z) :=
                lintegral_mono fun z => hg ka hka z
            _ = ENNReal.ofReal Cg * ∫⁻ z, ENNReal.ofReal (shearWeight w t z) := lintegral_const_mul _ hωm
            _ = ENNReal.ofReal Cg * ENNReal.ofReal Wm := by
                rw [lintegral_shearWeight_eq hw t, hWm, ENNReal.ofReal_toReal hwint]
      _ = ENNReal.ofReal (Cg * Wm * CH ^ 2 * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2) := by
          rw [← ENNReal.ofReal_mul hCg0, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  -- the generic split with a constant `K1` for the good-event end estimate
  have key : ∀ K1 : ℝ, 0 ≤ K1 → (∀ x : Config d N, GoodEvent 1 e r₀ δ H M Zf t ext x →
      (∫⋯∫⁻_(insert a {c}), F ∂(fun _ => densAt f t)) x ≤ (∫⁻ z, φ x z) * ENNReal.ofReal K1) →
      J ≤ ENNReal.ofReal (Cg * Wm * CH ^ 2 * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2 * K1) + Bad := by
    intro K1 hK1 hgood
    have hsplit := lintegral_pi_le_good_split' (fun _ => densAt f t) (insert a {c}) hFm
      (GoodEvent 1 e r₀ δ H M Zf t ext) (fun x => (∫⁻ z, φ x z) * ENNReal.ofReal K1)
      (ENNReal.ofReal (b⁻¹ ^ (ka + kc) * Ab ^ 2)) hgood hbad
    refine hsplit.trans (add_le_add ?_ le_rfl)
    rw [lintegral_mul_const _ hφjm.lintegral_prod_right']
    refine (mul_le_mul' hroot le_rfl).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
  show ∫⁻ Y, F Y ∂Measure.pi (fun _ : Fin N => densAt f t) ≤ _ ∧
    (u ≠ u' → ∫⁻ Y, F Y ∂Measure.pi (fun _ : Fin N => densAt f t) ≤ _)
  have hend' : ∀ x : Config d N, GoodEvent 1 e r₀ δ H M Zf t ext x →
      (∫⋯∫⁻_(insert a {c}), F ∂(fun _ => densAt f t)) x ≤ (∫⁻ z, φ x z) * ENNReal.ofReal (Cg * (Ce * r ^ d)) ∧
        (u ≠ u' → (∫⋯∫⁻_(insert a {c}), F ∂(fun _ => densAt f t)) x ≤
          (∫⁻ z, φ x z) * ENNReal.ofReal (Cg * (Ce * r ^ (2 * d) / |u - u'| ^ d))) := by
    intro x hx
    rw [hmarg x]
    exact hend N hN₁ H M hR t ht ext x hx a c h1a haE h1E src hsrc ζ hζ r hrp hr1 u hu u' hu' (φ x) _ Cg hCg0
      (hφm x) (hgm kc) (hg kc hkc)
  have hCr : 0 ≤ Cg * (Ce * r ^ d) := mul_nonneg hCg0 (mul_nonneg hCe (pow_nonneg hrp.le _))
  refine ⟨?_, fun hne => ?_⟩
  · refine (key _ hCr (fun x hx => (hend' x hx).1)).trans (le_of_eq ?_)
    congr 2
    ring
  · have hC2 : 0 ≤ Cg * (Ce * r ^ (2 * d) / |u - u'| ^ d) :=
      mul_nonneg hCg0 (div_nonneg (mul_nonneg hCe (pow_nonneg hrp.le _)) (pow_nonneg (abs_nonneg _) _))
    refine (key _ hC2 (fun x hx => (hend' x hx).2 hne)).trans (le_of_eq ?_)
    congr 2
    ring


include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5 (Q-version, pair level, one shared label).** The `‖A_i^{ij}‖²`-weighted second moment of the two hit
indicators of pairs `(i,j)`, `(k,l)` sharing exactly one label, with the score weight `σ_t(z_m)²` at `m ∈ {i,j}`. -/
theorem q_one_shared_pair_A (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) (he : 0 < e) (he2 : e < 1 / 2)
    {a₀ : Phase d → ℝ} {C₀ : ℝ} (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ (I₂ : Finset (Fin N)) (Achoice : Bool) (Ab : ℝ),
      (∀ (Z : Config d N) (m n : Fin N), ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Z m n t Achoice‖ ≤ Ab) →
      ∀ i j k l m : Fin N, i ≠ j → k ≠ l → (k = i ∨ k = j ∨ l = i ∨ l = j) →
      ¬ ((k = i ∧ l = j) ∨ (k = j ∧ l = i)) → (m = i ∨ m = j) →
      i ∉ ext → j ∉ ext → k ∉ ext → l ∉ ext → i ∉ I₂ → j ∉ I₂ → k ∉ I₂ → l ∉ I₂ →
      ∀ src : Finset (Fin N), (src \ ext).card ≤ 10 → ∀ ζ : ℝ, ζ ∈ Icc (0 : ℝ) 1 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ u ∈ Icc (max (t - τ₀) 0) t, ∀ u' ∈ Icc (max (t - τ₀) 0) t,
      ∫⁻ Y, ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Y m) ^ 2) *
          (‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Y i j t Achoice‖ₑ ^ 2 *
            ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y i j t u) *
              (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y k l t u')))
          ∂densAtN f t N ≤
        ENNReal.ofReal (C * r ^ (2 * d) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2) +
          ENNReal.ofReal (b⁻¹ ^ 2 * Ab ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} := by
  obtain ⟨τ₀, hτ₀, C, hC0, N₀, hq⟩ := q_one_shared_pi hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs
    he he2 ha₀ hT δ hδ0 hδ1
  refine ⟨τ₀, hτ₀, C, hC0, N₀, fun N hN H M hR t ht b hb ext I₂ Achoice Ab hAb i j k l m hij hkl hsh hnot hm hiE hjE
    hkE hlE hiI hjI hkI hlI src hsrc ζ hζ r hrp hr1 u hu u' hu' => ?_⟩
  obtain ⟨c₂, p₂, hc2i, hc2j, hp2, hc2E, hc2I, hind⟩ : ∃ c₂ p₂ : Fin N, c₂ ≠ i ∧ c₂ ≠ j ∧ (p₂ = i ∨ p₂ = j) ∧
      c₂ ∉ ext ∧ c₂ ∉ I₂ ∧ ∀ Y : Config d N, (Metric.closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
        (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y k l t u') =
      (Metric.closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
        (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y c₂ p₂ t u') := by
    rcases hsh with h' | h' | h' | h'
    · have hI : ∀ Y : Config d N, (Metric.closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
          (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y k l t u') =
          (Metric.closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
          (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y l i t u') := fun Y => by
        rw [h']
        exact (ind_hitDiff_swap src _ Y i l t u' (2 * r)).symm
      exact ⟨l, i, fun h => hkl (h'.trans h.symm), fun h => hnot (Or.inl ⟨h', h⟩), Or.inl rfl, hlE, hlI, hI⟩
    · have hI : ∀ Y : Config d N, (Metric.closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
          (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y k l t u') =
          (Metric.closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
          (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y l j t u') := fun Y => by
        rw [h']
        exact (ind_hitDiff_swap src _ Y j l t u' (2 * r)).symm
      exact ⟨l, j, fun h => hnot (Or.inr ⟨h', h⟩), fun h => hkl (h'.trans h.symm), Or.inr rfl, hlE, hlI, hI⟩
    · have hI : ∀ Y : Config d N, (Metric.closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
          (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y k l t u') =
          (Metric.closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
          (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y k i t u') := fun Y => by
        rw [h']
      exact ⟨k, i, fun h => hkl (h.trans h'.symm), fun h => hnot (Or.inr ⟨h, h'⟩), Or.inl rfl, hkE, hkI, hI⟩
    · have hI : ∀ Y : Config d N, (Metric.closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
          (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y k l t u') =
          (Metric.closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
          (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y k j t u') := fun Y => by
        rw [h']
      exact ⟨k, j, fun h => hnot (Or.inl ⟨h, h'⟩), fun h => hkl (h.trans h'.symm), Or.inr rfl, hkE, hkI, hI⟩
  have core : ∀ ka kc : ℕ, ka ≤ 2 → kc ≤ 2 →
      ∫⁻ Y, ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Y i) ^ ka *
            KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Y j) ^ kc) *
          (‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Y i j t Achoice‖ₑ ^ 2 *
            ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y i j t u) *
              (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y k l t u')))
          ∂densAtN f t N ≤
        ENNReal.ofReal (C * r ^ (2 * d) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2) +
          ENNReal.ofReal (b⁻¹ ^ (ka + kc) * Ab ^ 2) *
            densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} := by
    intro ka kc hka hkc
    simp only [hind]
    exact hq N hN H M hR t ht b hb ext I₂ Achoice Ab hAb i j c₂ p₂ hij.symm hc2i hc2j hp2 hiE hjE hc2E hiI hjI hc2I
      src hsrc ζ hζ r hrp hr1 u hu u' hu' ka kc hka hkc
  rcases hm with hm | hm <;> rw [hm]
  · simpa only [pow_zero, mul_one, add_zero] using core 2 0 (by norm_num) (by norm_num)
  · simpa only [pow_zero, one_mul, zero_add] using core 0 2 (by norm_num) (by norm_num)

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5 (Q-version, pair level, two shared labels).** `{k,l} = {i,j}`; the `‖A_i^{ij}‖²`-weighted moment with
score weight `σ_t(z_m)²`, `m ∈ {i,j}`; bound with the `min` time kernel. -/
theorem q_two_shared_pair_A (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) (he : 0 < e) (he2 : e < 1 / 2)
    {a₀ : Phase d → ℝ} {C₀ : ℝ} (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ (I₂ : Finset (Fin N)) (Achoice : Bool) (Ab : ℝ),
      (∀ (Z : Config d N) (m n : Fin N), ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Z m n t Achoice‖ ≤ Ab) →
      ∀ i j k l m : Fin N, i ≠ j → ((k = i ∧ l = j) ∨ (k = j ∧ l = i)) → (m = i ∨ m = j) →
      i ∉ ext → j ∉ ext → i ∉ I₂ → j ∉ I₂ →
      ∀ src : Finset (Fin N), (src \ ext).card ≤ 10 → ∀ ζ : ℝ, ζ ∈ Icc (0 : ℝ) 1 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ u ∈ Icc (max (t - τ₀) 0) t, ∀ u' ∈ Icc (max (t - τ₀) 0) t, u ≠ u' →
      ∫⁻ Y, ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Y m) ^ 2) *
          (‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Y i j t Achoice‖ₑ ^ 2 *
            ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y i j t u) *
              (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y k l t u')))
          ∂densAtN f t N ≤
        ENNReal.ofReal (min (C * r ^ d * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2)
            (C * r ^ d * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2 * r ^ d / |u' - u| ^ d)) +
          ENNReal.ofReal (b⁻¹ ^ 2 * Ab ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} := by
  obtain ⟨τ₀, hτ₀, C, hC0, N₀, hq⟩ := q_two_shared_pi hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs
    he he2 ha₀ hT δ hδ0 hδ1
  refine ⟨τ₀, hτ₀, C, hC0, N₀, fun N hN H M hR t ht b hb ext I₂ Achoice Ab hAb i j k l m hij hq2 hm hiE hjE hiI hjI
    src hsrc ζ hζ r hrp hr1 u hu u' hu' hne => ?_⟩
  have hind : ∀ Y : Config d N, (Metric.closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
        (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y k l t u') =
      (Metric.closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
        (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y i j t u') := by
    intro Y
    rcases hq2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]
      exact ind_hitDiff_swap src _ Y i j t u' (2 * r)
  have core : ∀ ka kc : ℕ, ka ≤ 2 → kc ≤ 2 →
      ∫⁻ Y, ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Y i) ^ ka *
            KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Y j) ^ kc) *
          (‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Y i j t Achoice‖ₑ ^ 2 *
            ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y i j t u) *
              (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y k l t u')))
          ∂densAtN f t N ≤
        ENNReal.ofReal (min (C * r ^ d * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2)
            (C * r ^ d * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2 * r ^ d / |u' - u| ^ d)) +
          ENNReal.ofReal (b⁻¹ ^ (ka + kc) * Ab ^ 2) *
            densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} := by
    intro ka kc hka hkc
    simp only [hind]
    have hb2 := hq N hN H M hR t ht b hb ext I₂ Achoice Ab hAb i j hij.symm hiE hjE hiI hjI src hsrc ζ hζ r hrp hr1
      u hu u' hu' ka kc hka hkc
    have hker : C * r ^ (2 * d) / |u - u'| ^ d * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2 =
        C * r ^ d * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2 * r ^ d / |u' - u| ^ d := by
      rw [abs_sub_comm u u', two_mul, pow_add]
      ring
    rcases le_total (C * r ^ d * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2)
        (C * r ^ d * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2 * r ^ d / |u' - u| ^ d) with hle | hle
    · rw [min_eq_left hle]
      exact hb2.1
    · rw [min_eq_right hle, ← hker]
      exact hb2.2 hne
  rcases hm with hm | hm <;> rw [hm]
  · simpa only [pow_zero, mul_one, add_zero] using core 2 0 (by norm_num) (by norm_num)
  · simpa only [pow_zero, one_mul, zero_add] using core 0 2 (by norm_num) (by norm_num)


include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ in
/-- **G5 (Q-version, `‖A‖`-weighted hit majorant of a product).** As `qPair_mul_le_hit`, but the sup bound `Ab` on the
displayed fields is NOT used: `|Q_p||Q_q| ≤ c² (σ_p² ‖A_p‖² + σ_q² ‖A_q‖²) ∫∫ 1_p(u) 1_q(u')`, `σ_p`, `σ_q` the score
weights of the two pairs at time `t` (AM-GM `xy ≤ x² + y²` applied to `σ_p ‖A_p‖` and `σ_q ‖A_q‖`). -/
theorem qPair_mul_le_hitA {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) :
    ∃ Cσ : ℝ, 0 ≤ Cσ ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ (r₀ M δ H α r b h u₀ t ζ : ℝ) (N : ℕ)
      (keep I₂ : Finset (Fin N)) (ξ : ℝ → ℝ) (P : ℝ → Phase d → Pos d →L[ℝ] Pos d)
      (Achoice scoreAt orient : Bool) (Z : Config d N) (i j k l : Fin N),
      0 < r → r ≤ 1 / 2 → 0 < b → 0 ≤ h → 1 < (N : ℝ) → (∀ u, |ξ u| ≤ 1) → (∀ u z, ‖P u z‖ ≤ 1) →
      t ∈ Icc (0 : ℝ) T → 0 ≤ u₀ → u₀ ≤ t →
      ENNReal.ofReal |qPair K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient I₂ Z i j| *
          ENNReal.ofReal |qPair K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient I₂
            Z k l| ≤
        ENNReal.ofReal ((h / ((N : ℝ) - 1) * (Cσ * (A * r ^ (-(1 + s + 1)))) ) ^ 2) *
          (ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t)
                (Z (if scoreAt then i else j)) ^ 2) *
              ‖Afield K χ r₀ M δ H α f Zf I₂ Z i j t Achoice‖ₑ ^ 2 +
            ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t)
                (Z (if scoreAt then k else l)) ^ 2) *
              ‖Afield K χ r₀ M δ H α f Zf I₂ Z k l t Achoice‖ₑ ^ 2) *
          ∫⁻ u in Ioc u₀ t, ∫⁻ u' in Ioc u₀ t,
            (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H α f Zf keep (Sum.inr (Sum.inl ζ)) Z i j t u) *
              (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H α f Zf keep (Sum.inr (Sum.inl ζ)) Z k l t u') := by
  obtain ⟨Cσ, hCσ, A, hA0, hhit⟩ := qPair_le_hit hd hs hK2 hKb hr hχ hw hf₀ hsol hZ ha₀ hT hψ
  refine ⟨Cσ, hCσ, A, hA0, fun r₀ M δ H α r b h u₀ t ζ N keep I₂ ξ P Achoice scoreAt orient Z i j k l
    hr0 hr1 hb hh hN hξ hP ht hu₀ hu₀t => ?_⟩
  set c : ℝ := h / ((N : ℝ) - 1) * (Cσ * (A * r ^ (-(1 + s + 1)))) with hc
  have hc0 : 0 ≤ c := by
    have hN0 : (0 : ℝ) ≤ h / ((N : ℝ) - 1) := div_nonneg hh (by linarith)
    exact mul_nonneg hN0 (mul_nonneg hCσ (mul_nonneg hA0 (Real.rpow_nonneg hr0.le _)))
  have ha01 : ∀ z, aAt a₀ Zf t z ∈ Icc (0 : ℝ) 1 := fun z => ha₀.2.1 _
  have hσ0 : ∀ z, 0 ≤ KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) z := fun z => by
    simp only [KineticRiesz.Impl.LaneB.Vacuum.regSigma]
    exact inv_nonneg.2 (by linarith [(ha01 z).1])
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
  have hfinq : ∫⁻ u in Ioc u₀ t, Iq u ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Ioc u₀ t, (1 : ℝ≥0∞)) ?_ (lintegral_mono fun u => indicator_one_le _ _)
    rw [setLIntegral_const, one_mul, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hprod : (∫⁻ u in Ioc u₀ t, Ip u) * (∫⁻ u in Ioc u₀ t, Iq u) =
      ∫⁻ u in Ioc u₀ t, ∫⁻ u' in Ioc u₀ t, Ip u * Iq u' := by
    rw [← lintegral_mul_const' _ _ hfinq]
    refine lintegral_congr fun u => ?_
    rw [lintegral_const_mul' _ _ (ne_top_of_le_ne_top ENNReal.one_ne_top (indicator_one_le _ _))]
  set σp : ℝ := KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Z (if scoreAt then i else j)) with hσp
  set σq : ℝ := KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Z (if scoreAt then k else l)) with hσq
  set Ap : ℝ := ‖Afield K χ r₀ M δ H α f Zf I₂ Z i j t Achoice‖ with hAp
  set Aq : ℝ := ‖Afield K χ r₀ M δ H α f Zf I₂ Z k l t Achoice‖ with hAq
  have hσp0 : 0 ≤ σp := hσ0 _
  have hσq0 : 0 ≤ σq := hσ0 _
  have hamgm : ENNReal.ofReal (σp * Ap) * ENNReal.ofReal (σq * Aq) ≤
      ENNReal.ofReal (σp ^ 2) * ‖Afield K χ r₀ M δ H α f Zf I₂ Z i j t Achoice‖ₑ ^ 2 +
        ENNReal.ofReal (σq ^ 2) * ‖Afield K χ r₀ M δ H α f Zf I₂ Z k l t Achoice‖ₑ ^ 2 := by
    refine (ofReal_mul_le_sq_add_sq (mul_nonneg hσp0 (norm_nonneg _)) _).trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm]
  calc ENNReal.ofReal |qPair K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient I₂ Z i j| *
        ENNReal.ofReal |qPair K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient I₂ Z k l|
      ≤ (ENNReal.ofReal (c * Ap) * (ENNReal.ofReal σp * ∫⁻ u in Ioc u₀ t, Ip u)) *
          (ENNReal.ofReal (c * Aq) * (ENNReal.ofReal σq * ∫⁻ u in Ioc u₀ t, Iq u)) :=
        mul_le_mul' h1 h2
    _ = ENNReal.ofReal (c ^ 2) * (ENNReal.ofReal (σp * Ap) * ENNReal.ofReal (σq * Aq)) *
          ((∫⁻ u in Ioc u₀ t, Ip u) * (∫⁻ u in Ioc u₀ t, Iq u)) := by
        rw [sq, ENNReal.ofReal_mul hc0, ENNReal.ofReal_mul hc0, ENNReal.ofReal_mul hc0,
          ENNReal.ofReal_mul hσp0, ENNReal.ofReal_mul hσq0]
        ring
    _ ≤ ENNReal.ofReal (c ^ 2) * (ENNReal.ofReal (σp ^ 2) *
            ‖Afield K χ r₀ M δ H α f Zf I₂ Z i j t Achoice‖ₑ ^ 2 +
          ENNReal.ofReal (σq ^ 2) * ‖Afield K χ r₀ M δ H α f Zf I₂ Z k l t Achoice‖ₑ ^ 2) *
          ((∫⁻ u in Ioc u₀ t, Ip u) * (∫⁻ u in Ioc u₀ t, Iq u)) :=
        mul_le_mul' (mul_le_mul' le_rfl hamgm) le_rfl
    _ = _ := by rw [hprod]


include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5 (Q-version, `‖A‖`-weighted), one shared label.** For `Q^{col}` pairs `(i,j)`, `(k,l)` sharing exactly
one label, all outside `ext` and outside `I₂`: `E|Q_{ij} Q_{kl}| ≤ c² |t-u₀|² · 2 (C r^{2d} Z² + b⁻² Ab² P(¬good))`,
`c = h (N-1)⁻¹ Cσ ‖∇K_r‖_∞`, `Z = N^{-1/2} H^{-e}`. The sup bound `Ab` appears ONLY in the bad-event term. -/
theorem qPair_pair_one_shared_A (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) (he : 0 < e) (he2 : e < 1 / 2)
    {a₀ : Phase d → ℝ} {C₀ : ℝ} (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ Cσ : ℝ, 0 ≤ Cσ ∧ ∃ A : ℝ, 0 ≤ A ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ,
      ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ (I₂ : Finset (Fin N)) (Achoice : Bool) (Ab : ℝ),
      (∀ (Z : Config d N) (m n : Fin N), ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Z m n t Achoice‖ ≤ Ab) →
      ∀ i j k l : Fin N, i ≠ j → k ≠ l → (k = i ∨ k = j ∨ l = i ∨ l = j) →
      ¬ ((k = i ∧ l = j) ∨ (k = j ∧ l = i)) →
      i ∉ ext → j ∉ ext → k ∉ ext → l ∉ ext → i ∉ I₂ → j ∉ I₂ → k ∉ I₂ → l ∉ I₂ →
      ∀ src : Finset (Fin N), (src \ ext).card ≤ 10 → ∀ ζ : ℝ, ζ ∈ Icc (0 : ℝ) 1 →
      ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      ∀ h : ℝ, 0 ≤ h → ∀ ξ : ℝ → ℝ, (∀ u, |ξ u| ≤ 1) →
      ∀ P : ℝ → Phase d → Pos d →L[ℝ] Pos d, (∀ u z, ‖P u z‖ ≤ 1) →
      ∀ (scoreAt orient : Bool) (u₀ : ℝ), max (t - τ₀) 0 ≤ u₀ → u₀ ≤ t →
      ∫⁻ Y, ENNReal.ofReal |qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ Y i j| *
          ENNReal.ofReal |qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ Y k l|
          ∂densAtN f t N ≤
        ENNReal.ofReal ((h / ((N : ℝ) - 1) * (Cσ * (A * r ^ (-(1 + s + 1)))) ) ^ 2) *
          ENNReal.ofReal (t - u₀) ^ 2 *
          (2 * (ENNReal.ofReal (C * r ^ (2 * d) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2) +
            ENNReal.ofReal (b⁻¹ ^ 2 * Ab ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y})) := by
  obtain ⟨Cσ, hCσ, A, hA0, hmul⟩ := qPair_mul_le_hitA hd hs hK2 hKb hr hχ hw hf₀ hsol hZ ha₀ hT hψ
  obtain ⟨τ₀, hτ₀, C, hC0, N₀, hK1⟩ := q_one_shared_pair_A hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ
    hαs he he2 ha₀ hT δ hδ0 hδ1
  refine ⟨τ₀, hτ₀, Cσ, hCσ, A, hA0, C, hC0, max N₀ 2, fun N hN H M hR t ht b hb ext I₂ Achoice Ab hAb i j k l hij hkl
    hsh hnot hiE hjE hkE hlE hiI hjI hkI hlI src hsrc ζ hζ r hrp hr1 h hh ξ hξ P hP scoreAt orient u₀ hu₀ hu₀t => ?_⟩
  have hN₀ : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 < (N : ℝ) := by
    have : (2 : ℕ) ≤ N := (le_max_right _ _).trans hN
    exact_mod_cast (by omega : 1 < N)
  have := isProbabilityMeasure_densAt hf₀ hsol ht
  have hSF : SFinite (densAtN f t N) := by unfold densAtN; infer_instance
  have hH : 0 < H := shiftRegime_H_pos hR
  set c : ℝ := h / ((N : ℝ) - 1) * (Cσ * (A * r ^ (-(1 + s + 1)))) with hc
  set W : Set ℝ := Ioc u₀ t with hWd
  set B : ℝ≥0∞ := ENNReal.ofReal (C * r ^ (2 * d) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2) +
    ENNReal.ofReal (b⁻¹ ^ 2 * Ab ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} with hBd
  have hW : ∀ u ∈ W, u ∈ Icc (max (t - τ₀) 0) t := fun u hu => ⟨hu₀.trans hu.1.le, hu.2⟩
  have hW0 : ∀ u ∈ W, u ∈ Icc (0 : ℝ) T := fun u hu =>
    ⟨(le_max_right _ _).trans (hW u hu).1, hu.2.trans ht.2⟩
  obtain ⟨G₁, hG₁m, hG₁⟩ : ∃ G : ℝ × Config d N → ℝ≥0∞, Measurable G ∧ ∀ u ∈ Icc (0 : ℝ) T,
      ∀ Y : Config d N, (Metric.closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
        (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y i j t u) = G (u, Y) :=
    ⟨_, measurable_hitVel_joint hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ hH
      (alpha d e) (2 * r) src i j ζ ht, fun _ _ _ => rfl⟩
  obtain ⟨G₂, hG₂m, hG₂⟩ : ∃ G : ℝ × Config d N → ℝ≥0∞, Measurable G ∧ ∀ u ∈ Icc (0 : ℝ) T,
      ∀ Y : Config d N, (Metric.closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
        (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y k l t u) = G (u, Y) :=
    ⟨_, measurable_hitVel_joint hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ hH
      (alpha d e) (2 * r) src k l ζ ht, fun _ _ _ => rfl⟩
  obtain ⟨CG, LG, hG⟩ := KineticRiesz.Impl.LaneB.Vacuum.glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  obtain ⟨hLa, -⟩ := hG t ht
  set σ : Phase d → ℝ := fun z => KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) z with hσd
  have hσm : Measurable σ := by
    simp only [hσd, KineticRiesz.Impl.LaneB.Vacuum.regSigma]
    exact (hLa.continuous.measurable.add_const b).inv
  have hAmp : Measurable fun Y : Config d N => ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Y i j t Achoice‖ₑ ^ 2 :=
    ((Afield_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ hH (alpha d e) I₂ i j ht Achoice).measurable.enorm).pow_const 2
  have hAmq : Measurable fun Y : Config d N => ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Y k l t Achoice‖ₑ ^ 2 :=
    ((Afield_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ hH (alpha d e) I₂ k l ht Achoice).measurable.enorm).pow_const 2
  have hσp : Measurable fun Y : Config d N => ENNReal.ofReal (σ (Y (if scoreAt then i else j)) ^ 2) :=
    ENNReal.measurable_ofReal.comp ((hσm.comp (measurable_pi_apply (if scoreAt then i else j))).pow_const 2)
  have hσq : Measurable fun Y : Config d N => ENNReal.ofReal (σ (Y (if scoreAt then k else l)) ^ 2) :=
    ENNReal.measurable_ofReal.comp ((hσm.comp (measurable_pi_apply (if scoreAt then k else l))).pow_const 2)
  set swp : Config d N → ℝ≥0∞ := fun Y => ENNReal.ofReal (σ (Y (if scoreAt then i else j)) ^ 2) *
    ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Y i j t Achoice‖ₑ ^ 2 with hswpd
  set swq : Config d N → ℝ≥0∞ := fun Y => ENNReal.ofReal (σ (Y (if scoreAt then k else l)) ^ 2) *
    ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Y k l t Achoice‖ₑ ^ 2 with hswqd
  have hswpm : Measurable swp := hσp.mul hAmp
  have hswqm : Measurable swq := hσq.mul hAmq
  set F : Config d N → ℝ → ℝ → ℝ≥0∞ := fun Y u u' => (swp Y + swq Y) * (G₁ (u, Y) * G₂ (u', Y)) with hFd
  have hFm : Measurable fun q : (Config d N × ℝ) × ℝ => F q.1.1 q.1.2 q.2 :=
    ((hswpm.comp (measurable_fst.comp measurable_fst)).add (hswqm.comp (measurable_fst.comp measurable_fst))).mul
      ((hG₁m.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))).mul
        (hG₂m.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))))
  -- pointwise bound
  have hpt : ∀ Y : Config d N,
      ENNReal.ofReal |qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ Y i j| *
          ENNReal.ofReal |qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ Y k l| ≤
        ENNReal.ofReal (c ^ 2) * ∫⁻ u in W, ∫⁻ u' in W, F Y u u' := by
    intro Y
    refine (hmul r₀ M δ H (alpha d e) r b h u₀ t ζ N src I₂ ξ P Achoice scoreAt orient Y i j k l hrp hr1 hb hh
      hN1 hξ hP ht ((le_max_right _ _).trans hu₀) hu₀t).trans ?_
    rw [mul_assoc]
    refine mul_le_mul' le_rfl (le_of_eq ?_)
    have hsw : swp Y + swq Y ≠ ⊤ := by
      refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩ <;> refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_ <;>
        exact ENNReal.pow_ne_top (by simp)
    have hrw : ∫⁻ u in W, ∫⁻ u' in W, F Y u u' = (swp Y + swq Y) * ∫⁻ u in W, ∫⁻ u' in W, G₁ (u, Y) * G₂ (u', Y) := by
      rw [← lintegral_const_mul' _ _ hsw]
      refine lintegral_congr fun u => ?_
      rw [← lintegral_const_mul' _ _ hsw]
    rw [hrw]
    congr 1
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
    have hm1 : Measurable fun Y : Config d N => swp Y * (G₁ (u, Y) * G₂ (u', Y)) :=
      hswpm.mul ((hG₁m.comp (measurable_const.prodMk measurable_id)).mul
        (hG₂m.comp (measurable_const.prodMk measurable_id)))
    have hsplit : ∫⁻ Y, F Y u u' ∂densAtN f t N =
        ∫⁻ Y, swp Y * (G₁ (u, Y) * G₂ (u', Y)) ∂densAtN f t N +
          ∫⁻ Y, swq Y * (G₂ (u', Y) * G₁ (u, Y)) ∂densAtN f t N := by
      rw [← lintegral_add_left hm1]
      refine lintegral_congr fun Y => ?_
      simp only [hFd]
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
    have b1 := hK1 N hN₀ H M hR t ht b hb ext I₂ Achoice Ab hAb i j k l (if scoreAt then i else j) hij hkl hsh hnot
      (by cases scoreAt <;> simp) hiE hjE hkE hlE hiI hjI hkI hlI src hsrc ζ hζ r hrp
      (by linarith) u (hW u hu) u' (hW u' hu')
    have b2 := hK1 N hN₀ H M hR t ht b hb ext I₂ Achoice Ab hAb k l i j (if scoreAt then k else l) hkl hij hsh' hnot'
      (by cases scoreAt <;> simp) hkE hlE hiE hjE hkI hlI hiI hjI src hsrc ζ hζ r hrp
      (by linarith) u' (hW u' hu') u (hW u hu)
    rw [hsplit, two_mul]
    refine add_le_add ?_ ?_
    · simp only [e1, e2, hswpd]
      refine le_of_eq_of_le (lintegral_congr fun Y => ?_) b1
      ring
    · simp only [e1, e2, hswqd]
      refine le_of_eq_of_le (lintegral_congr fun Y => ?_) b2
      ring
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
/-- **G5 (Q-version, `‖A‖`-weighted), two shared labels.** For `{k,l} = {i,j}` outside `ext` and `I₂`:
`E|Q_{ij} Q_{kl}| ≤ c² · 2 (|t-u₀| C r^d Z² · 2π r + |t-u₀|² b⁻² Ab² P(¬good))`; `Ab` only in the bad term. -/
theorem qPair_pair_two_shared_A (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) (he : 0 < e) (he2 : e < 1 / 2)
    {a₀ : Phase d → ℝ} {C₀ : ℝ} (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ Cσ : ℝ, 0 ≤ Cσ ∧ ∃ A : ℝ, 0 ≤ A ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ,
      ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ (I₂ : Finset (Fin N)) (Achoice : Bool) (Ab : ℝ),
      (∀ (Z : Config d N) (m n : Fin N), ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Z m n t Achoice‖ ≤ Ab) →
      ∀ i j k l : Fin N, i ≠ j → ((k = i ∧ l = j) ∨ (k = j ∧ l = i)) → i ∉ ext → j ∉ ext → i ∉ I₂ → j ∉ I₂ →
      ∀ src : Finset (Fin N), (src \ ext).card ≤ 10 → ∀ ζ : ℝ, ζ ∈ Icc (0 : ℝ) 1 →
      ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      ∀ h : ℝ, 0 ≤ h → ∀ ξ : ℝ → ℝ, (∀ u, |ξ u| ≤ 1) →
      ∀ P : ℝ → Phase d → Pos d →L[ℝ] Pos d, (∀ u z, ‖P u z‖ ≤ 1) →
      ∀ (scoreAt orient : Bool) (u₀ : ℝ), max (t - τ₀) 0 ≤ u₀ → u₀ ≤ t →
      ∫⁻ Y, ENNReal.ofReal |qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ Y i j| *
          ENNReal.ofReal |qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ Y k l|
          ∂densAtN f t N ≤
        ENNReal.ofReal ((h / ((N : ℝ) - 1) * (Cσ * (A * r ^ (-(1 + s + 1)))) ) ^ 2) *
          (2 * (ENNReal.ofReal (t - u₀) *
              ENNReal.ofReal (C * r ^ d * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2 * (2 * Real.pi * r)) +
            ENNReal.ofReal (t - u₀) ^ 2 *
              (ENNReal.ofReal (b⁻¹ ^ 2 * Ab ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y}))) := by
  obtain ⟨Cσ, hCσ, A, hA0, hmul⟩ := qPair_mul_le_hitA hd hs hK2 hKb hr hχ hw hf₀ hsol hZ ha₀ hT hψ
  obtain ⟨τ₀, hτ₀, C, hC0, N₀, hK2p⟩ := q_two_shared_pair_A hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ
    hαs he he2 ha₀ hT δ hδ0 hδ1
  refine ⟨τ₀, hτ₀, Cσ, hCσ, A, hA0, C, hC0, max N₀ 2, fun N hN H M hR t ht b hb ext I₂ Achoice Ab hAb i j k l hij hq
    hiE hjE hiI hjI src hsrc ζ hζ r hrp hr1 h hh ξ hξ P hP scoreAt orient u₀ hu₀ hu₀t => ?_⟩
  have hN₀ : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 < (N : ℝ) := by
    have : (2 : ℕ) ≤ N := (le_max_right _ _).trans hN
    exact_mod_cast (by omega : 1 < N)
  have := isProbabilityMeasure_densAt hf₀ hsol ht
  have hSF : SFinite (densAtN f t N) := by unfold densAtN; infer_instance
  have hH : 0 < H := shiftRegime_H_pos hR
  set c : ℝ := h / ((N : ℝ) - 1) * (Cσ * (A * r ^ (-(1 + s + 1)))) with hc
  set W : Set ℝ := Ioc u₀ t with hWd
  set Zq : ℝ := ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) with hZq
  set a : ℝ := C * r ^ d * Zq ^ 2 with had
  have ha0 : 0 ≤ a := mul_nonneg (mul_nonneg hC0 (pow_nonneg hrp.le _)) (sq_nonneg _)
  set Bad : ℝ≥0∞ := ENNReal.ofReal (b⁻¹ ^ 2 * Ab ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y}
    with hBadd
  set mk : ℝ → ℝ → ℝ≥0∞ := fun u u' => ENNReal.ofReal (min a (a * r ^ d / |u' - u| ^ d)) with hmkd
  have hkl : k ≠ l := by
    rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> [exact hij; exact hij.symm]
  have hkij : (k = i ∨ k = j) ∧ (l = i ∨ l = j) := by
    rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Or.inl h1, Or.inr h2⟩
    · exact ⟨Or.inr h1, Or.inl h2⟩
  have hkE : k ∉ ext := by rcases hkij.1 with h' | h' <;> rw [h'] <;> assumption
  have hlE : l ∉ ext := by rcases hkij.2 with h' | h' <;> rw [h'] <;> assumption
  have hkI : k ∉ I₂ := by rcases hkij.1 with h' | h' <;> rw [h'] <;> assumption
  have hlI : l ∉ I₂ := by rcases hkij.2 with h' | h' <;> rw [h'] <;> assumption
  have hq' : (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
    rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩
  have hW : ∀ u ∈ W, u ∈ Icc (max (t - τ₀) 0) t := fun u hu => ⟨hu₀.trans hu.1.le, hu.2⟩
  have hW0 : ∀ u ∈ W, u ∈ Icc (0 : ℝ) T := fun u hu =>
    ⟨(le_max_right _ _).trans (hW u hu).1, hu.2.trans ht.2⟩
  obtain ⟨G₁, hG₁m, hG₁⟩ : ∃ G : ℝ × Config d N → ℝ≥0∞, Measurable G ∧ ∀ u ∈ Icc (0 : ℝ) T,
      ∀ Y : Config d N, (Metric.closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
        (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y i j t u) = G (u, Y) :=
    ⟨_, measurable_hitVel_joint hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ hH
      (alpha d e) (2 * r) src i j ζ ht, fun _ _ _ => rfl⟩
  obtain ⟨G₂, hG₂m, hG₂⟩ : ∃ G : ℝ × Config d N → ℝ≥0∞, Measurable G ∧ ∀ u ∈ Icc (0 : ℝ) T,
      ∀ Y : Config d N, (Metric.closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ≥0∞)
        (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Y k l t u) = G (u, Y) :=
    ⟨_, measurable_hitVel_joint hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ hH
      (alpha d e) (2 * r) src k l ζ ht, fun _ _ _ => rfl⟩
  obtain ⟨CG, LG, hG⟩ := KineticRiesz.Impl.LaneB.Vacuum.glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  obtain ⟨hLa, -⟩ := hG t ht
  set σ : Phase d → ℝ := fun z => KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) z with hσd
  have hσm : Measurable σ := by
    simp only [hσd, KineticRiesz.Impl.LaneB.Vacuum.regSigma]
    exact (hLa.continuous.measurable.add_const b).inv
  have hAmp : Measurable fun Y : Config d N => ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Y i j t Achoice‖ₑ ^ 2 :=
    ((Afield_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ hH (alpha d e) I₂ i j ht Achoice).measurable.enorm).pow_const 2
  have hAmq : Measurable fun Y : Config d N => ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Y k l t Achoice‖ₑ ^ 2 :=
    ((Afield_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ hH (alpha d e) I₂ k l ht Achoice).measurable.enorm).pow_const 2
  have hσp : Measurable fun Y : Config d N => ENNReal.ofReal (σ (Y (if scoreAt then i else j)) ^ 2) :=
    ENNReal.measurable_ofReal.comp ((hσm.comp (measurable_pi_apply (if scoreAt then i else j))).pow_const 2)
  have hσq : Measurable fun Y : Config d N => ENNReal.ofReal (σ (Y (if scoreAt then k else l)) ^ 2) :=
    ENNReal.measurable_ofReal.comp ((hσm.comp (measurable_pi_apply (if scoreAt then k else l))).pow_const 2)
  set swp : Config d N → ℝ≥0∞ := fun Y => ENNReal.ofReal (σ (Y (if scoreAt then i else j)) ^ 2) *
    ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Y i j t Achoice‖ₑ ^ 2 with hswpd
  set swq : Config d N → ℝ≥0∞ := fun Y => ENNReal.ofReal (σ (Y (if scoreAt then k else l)) ^ 2) *
    ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Y k l t Achoice‖ₑ ^ 2 with hswqd
  have hswpm : Measurable swp := hσp.mul hAmp
  have hswqm : Measurable swq := hσq.mul hAmq
  set F : Config d N → ℝ → ℝ → ℝ≥0∞ := fun Y u u' => (swp Y + swq Y) * (G₁ (u, Y) * G₂ (u', Y)) with hFd
  have hFm : Measurable fun q : (Config d N × ℝ) × ℝ => F q.1.1 q.1.2 q.2 :=
    ((hswpm.comp (measurable_fst.comp measurable_fst)).add (hswqm.comp (measurable_fst.comp measurable_fst))).mul
      ((hG₁m.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))).mul
        (hG₂m.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))))
  -- pointwise bound
  have hpt : ∀ Y : Config d N,
      ENNReal.ofReal |qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ Y i j| *
          ENNReal.ofReal |qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ Y k l| ≤
        ENNReal.ofReal (c ^ 2) * ∫⁻ u in W, ∫⁻ u' in W, F Y u u' := by
    intro Y
    refine (hmul r₀ M δ H (alpha d e) r b h u₀ t ζ N src I₂ ξ P Achoice scoreAt orient Y i j k l hrp hr1 hb hh
      hN1 hξ hP ht ((le_max_right _ _).trans hu₀) hu₀t).trans ?_
    rw [mul_assoc]
    refine mul_le_mul' le_rfl (le_of_eq ?_)
    have hsw : swp Y + swq Y ≠ ⊤ := by
      refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩ <;> refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_ <;>
        exact ENNReal.pow_ne_top (by simp)
    have hrw : ∫⁻ u in W, ∫⁻ u' in W, F Y u u' = (swp Y + swq Y) * ∫⁻ u in W, ∫⁻ u' in W, G₁ (u, Y) * G₂ (u', Y) := by
      rw [← lintegral_const_mul' _ _ hsw]
      refine lintegral_congr fun u => ?_
      rw [← lintegral_const_mul' _ _ hsw]
    rw [hrw]
    congr 1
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
    have hm1 : Measurable fun Y : Config d N => swp Y * (G₁ (u, Y) * G₂ (u', Y)) :=
      hswpm.mul ((hG₁m.comp (measurable_const.prodMk measurable_id)).mul
        (hG₂m.comp (measurable_const.prodMk measurable_id)))
    have hsplit : ∫⁻ Y, F Y u u' ∂densAtN f t N =
        ∫⁻ Y, swp Y * (G₁ (u, Y) * G₂ (u', Y)) ∂densAtN f t N +
          ∫⁻ Y, swq Y * (G₂ (u', Y) * G₁ (u, Y)) ∂densAtN f t N := by
      rw [← lintegral_add_left hm1]
      refine lintegral_congr fun Y => ?_
      simp only [hFd]
      ring
    have b1 := hK2p N hN₀ H M hR t ht b hb ext I₂ Achoice Ab hAb i j k l (if scoreAt then i else j) hij hq
      (by cases scoreAt <;> simp) hiE hjE hiI hjI src hsrc ζ hζ r hrp (by linarith) u (hW u hu) u' (hW u' hu') hne
    have b2 := hK2p N hN₀ H M hR t ht b hb ext I₂ Achoice Ab hAb k l i j (if scoreAt then k else l) hkl hq'
      (by cases scoreAt <;> simp) hkE hlE hkI hlI src hsrc ζ hζ r hrp (by linarith) u' (hW u' hu') u (hW u hu)
      hne.symm
    rw [abs_sub_comm u u'] at b2
    rw [hsplit, two_mul]
    refine add_le_add ?_ ?_
    · simp only [e1, e2, hswpd]
      refine le_of_eq_of_le (lintegral_congr fun Y => ?_) b1
      ring
    · simp only [e1, e2, hswqd]
      refine le_of_eq_of_le (lintegral_congr fun Y => ?_) b2
      ring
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
    _ ≤ ENNReal.ofReal (c ^ 2) * ∫⁻ _ in W, 2 * (ENNReal.ofReal (a * (2 * Real.pi * r)) +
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
        exact lintegral_time_kernel_le hd ha0 hrp u
    _ = _ := by
        rw [setLIntegral_const, hWd, Real.volume_Ioc]
        ring



include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5 for `Q^{col}` (l.2519-2550), the `hA` input of `integral_sq_sum_le`, `‖A‖`-weighted version.**
CONDITIONAL HELPER (count lemma): the extra hypothesis `hI₂ : ∀ p ∈ Pr, p.1 ∉ I₂ ∧ p.2 ∉ I₂` (labels of the pairs are
not sources of the displayed field) is discharged by the caller (G13); it is never a hypothesis of the provider.
Over `Pr` the sum is `≤ |Pr| (4N B₁ + 2 B₂)` with `B₁`, `B₂` the one- and two-shared pair bounds of `qPair_pair_*_A`;
the sup bound `Ab` of the field enters only through the bad-event terms. -/
theorem qPair_intersecting_le_A (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) (he : 0 < e) (he2 : e < 1 / 2)
    {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ Cσ₁ : ℝ, 0 ≤ Cσ₁ ∧ ∃ A₁ : ℝ, 0 ≤ A₁ ∧ ∃ Cσ₂ : ℝ, 0 ≤ Cσ₂ ∧ ∃ A₂ : ℝ, 0 ≤ A₂ ∧
      ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ keep : Finset (Fin N),
      ∀ Pr : Finset (Fin N × Fin N), (∀ p ∈ Pr, p.1 ≠ p.2 ∧ p.1 ∈ keep ∧ p.2 ∈ keep) →
      ∀ ζ : ℝ, ζ ∈ Icc (0 : ℝ) 1 → ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∀ h : ℝ, 0 ≤ h →
      ∀ ξ : ℝ → ℝ, (∀ u, |ξ u| ≤ 1) → ∀ P : ℝ → Phase d → Pos d →L[ℝ] Pos d, (∀ u z, ‖P u z‖ ≤ 1) →
      ∀ (I₂ : Finset (Fin N)) (Achoice scoreAt orient : Bool) (Ab : ℝ),
      (∀ (Z : Config d N) (m n : Fin N), ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Z m n t Achoice‖ ≤ Ab) →
      (∀ p ∈ Pr, p.1 ∉ I₂ ∧ p.2 ∉ I₂) →
      ∀ u₀ : ℝ, max (t - τ₀) 0 ≤ u₀ → u₀ ≤ t →
      ∑ p ∈ Pr, ∑ q ∈ Pr.filter (fun q => ¬ Disjoint (pairSet p) (pairSet q)),
          |∫ Y, qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient I₂ Y p.1 p.2 *
            qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient I₂ Y q.1 q.2 ∂densAtN f t N| ≤
        (Pr.card : ℝ) * (4 * N *
            (ENNReal.ofReal ((h / ((N : ℝ) - 1) * (Cσ₁ * (A₁ * r ^ (-(1 + s + 1))))) ^ 2) *
              ENNReal.ofReal (t - u₀) ^ 2 *
              (2 * (ENNReal.ofReal (C₁ * r ^ (2 * d) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2) +
                ENNReal.ofReal (b⁻¹ ^ 2 * Ab ^ 2) *
                densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t keep Y}))).toReal +
          2 * (ENNReal.ofReal ((h / ((N : ℝ) - 1) * (Cσ₂ * (A₂ * r ^ (-(1 + s + 1))))) ^ 2) *
              (2 * (ENNReal.ofReal (t - u₀) *
                  ENNReal.ofReal (C₂ * r ^ d * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2 * (2 * Real.pi * r)) +
                ENNReal.ofReal (t - u₀) ^ 2 * (ENNReal.ofReal (b⁻¹ ^ 2 * Ab ^ 2) *
                  densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t keep Y})))).toReal) := by
  obtain ⟨τ₁, hτ₁, Cσ₁, hCσ₁, A₁, hA₁, C₁, hC₁, N₁, h1⟩ := qPair_pair_one_shared_A hd hs hK2 hKb hr hχ hw hf₀ hsol
    hZ hr₀ hd35 hr₀d hκ hαs he he2 ha₀ hT hψ δ hδ0 hδ1
  obtain ⟨τ₂, hτ₂, Cσ₂, hCσ₂, A₂, hA₂, C₂, hC₂, N₂, h2⟩ := qPair_pair_two_shared_A hd hs hK2 hKb hr hχ hw hf₀ hsol
    hZ hr₀ hd35 hr₀d hκ hαs he he2 ha₀ hT hψ δ hδ0 hδ1
  refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, Cσ₁, hCσ₁, A₁, hA₁, Cσ₂, hCσ₂, A₂, hA₂, C₁, hC₁, C₂, hC₂, max N₁ N₂,
    fun N hN H M hR t ht b hb keep Pr hPr ζ hζ r hrp hr1 h hh ξ hξ P hP I₂ Achoice scoreAt orient Ab hAb hI₂ u₀ hu₀
    hu₀t => ?_⟩
  have hw₁ : max (t - τ₁) 0 ≤ u₀ :=
    (max_le_max (by linarith [min_le_left τ₁ τ₂]) le_rfl).trans hu₀
  have hw₂ : max (t - τ₂) 0 ≤ u₀ :=
    (max_le_max (by linarith [min_le_right τ₁ τ₂]) le_rfl).trans hu₀
  have hprob := isProbabilityMeasure_densAt hf₀ hsol ht
  have : IsProbabilityMeasure (densAtN f t N) := by unfold densAtN; infer_instance
  have hN2 : 2 ≤ N := by exact_mod_cast hR.1
  have hH0 : 0 ≤ H := (shiftRegime_H_pos hR).le
  have hin : ∀ (S : Finset (Fin N)) (x : Fin N), x ∈ S → x ∉ keep \ S := fun S x hx h =>
    (Finset.mem_sdiff.1 h).2 hx
  have hsrcS : ∀ S : Finset (Fin N), S.card ≤ 10 → (keep \ (keep \ S)).card ≤ 10 := by
    intro S hS
    refine (Finset.card_le_card fun x hx => ?_).trans hS
    by_contra hxS
    exact (Finset.mem_sdiff.1 hx).2 (Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hx).1, hxS⟩)
  have hp1 : ∀ p : Fin N × Fin N, p.1 ∈ pairSet p := fun p => mem_pairSet.2 (Or.inl rfl)
  have hp2 : ∀ p : Fin N × Fin N, p.2 ∈ pairSet p := fun p => mem_pairSet.2 (Or.inr rfl)
  refine le_of_le_of_eq (sum_intersecting_le Pr _ _ _ ENNReal.toReal_nonneg ENNReal.toReal_nonneg ?_ ?_)
    (by rw [Fintype.card_fin])
  · intro p hp q hq hD hqp hqs
    obtain ⟨hp12, -, -⟩ := hPr p hp
    obtain ⟨hq12, -, -⟩ := hPr q hq
    set S := pairSet p ∪ pairSet q with hSd
    have hsh : q.1 = p.1 ∨ q.1 = p.2 ∨ q.2 = p.1 ∨ q.2 = p.2 := by
      obtain ⟨a, ha, haq⟩ := Finset.not_disjoint_iff.1 hD
      rcases mem_pairSet.1 ha with h' | h' <;> rcases mem_pairSet.1 haq with h'' | h''
      · exact Or.inl (h''.symm.trans h')
      · exact Or.inr (Or.inr (Or.inl (h''.symm.trans h')))
      · exact Or.inr (Or.inl (h''.symm.trans h'))
      · exact Or.inr (Or.inr (Or.inr (h''.symm.trans h')))
    have hnot : ¬ ((q.1 = p.1 ∧ q.2 = p.2) ∨ (q.1 = p.2 ∧ q.2 = p.1)) := by
      rintro (⟨h', h''⟩ | ⟨h', h''⟩)
      · exact hqp (Prod.ext h' h'')
      · exact hqs (Prod.ext h' h'')
    have hS4 : S.card ≤ 10 :=
      (Finset.card_union_le _ _).trans (by linarith [card_pairSet_le p, card_pairSet_le q])
    have hb1 := h1 N ((le_max_left _ _).trans hN) H M hR t ht b hb (keep \ S) I₂ Achoice Ab hAb p.1 p.2 q.1 q.2 hp12
      hq12 hsh hnot (hin S _ (Finset.mem_union_left _ (hp1 p))) (hin S _ (Finset.mem_union_left _ (hp2 p)))
      (hin S _ (Finset.mem_union_right _ (hp1 q))) (hin S _ (Finset.mem_union_right _ (hp2 q)))
      (hI₂ p hp).1 (hI₂ p hp).2 (hI₂ q hq).1 (hI₂ q hq).2 keep (hsrcS S hS4) ζ hζ r hrp hr1 h hh ξ hξ P hP
      scoreAt orient u₀ hw₁ hu₀t
    refine (abs_integral_mul_le_toReal _ _ _).trans (ENNReal.toReal_mono ?_ (hb1.trans ?_))
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) (ENNReal.mul_ne_top (by norm_num)
          (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (measure_ne_top _ _)⟩))
    · gcongr
      exact fun hG => goodEvent_mono hN2 hH0 (shiftRegime_M_pos hR) ht.1 Finset.sdiff_subset hG
  · intro p hp q hq hqs
    obtain ⟨hp12, -, -⟩ := hPr p hp
    have hq' : (q.1 = p.1 ∧ q.2 = p.2) ∨ (q.1 = p.2 ∧ q.2 = p.1) := by
      rcases hqs with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    have hS2 : (pairSet p).card ≤ 10 := (card_pairSet_le p).trans (by norm_num)
    have hb2 := h2 N ((le_max_right _ _).trans hN) H M hR t ht b hb (keep \ pairSet p) I₂ Achoice Ab hAb p.1 p.2 q.1 q.2
      hp12 hq' (hin _ _ (hp1 p)) (hin _ _ (hp2 p)) (hI₂ p hp).1 (hI₂ p hp).2 keep (hsrcS _ hS2) ζ hζ r hrp hr1 h hh
      ξ hξ P hP scoreAt orient u₀ hw₂ hu₀t
    refine (abs_integral_mul_le_toReal _ _ _).trans (ENNReal.toReal_mono ?_ (hb2.trans ?_))
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by norm_num)
        (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
          ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))⟩))
    · gcongr
      exact fun hG => goodEvent_mono hN2 hH0 (shiftRegime_M_pos hR) ht.1 Finset.sdiff_subset hG


end Regular

/-- The explicit deterministic sup bound of the displayed field (`Afield_norm_le`), as a function of the data
`(CA, K₀, δ, H, M, α, N)`; used only in the bad-event term of the rate. -/
def afieldBnd (CA K₀ δ H M α : ℝ) (N : ℕ) : ℝ :=
  2 * CA * (1 + (H + (max K₀ 0 / Real.log 2 * Real.log N + 1) *
      (H * M ^ (-α - 1) + ((N : ℝ) ^ (-1 + δ) * H)⁻¹)) +
    (max K₀ 0 / Real.log 2 * Real.log N + 1) * H ^ (-α))

theorem toReal_form1 {a1 a2 a3 a4 : ℝ} {μ : ℝ≥0∞} (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3) (h4 : 0 ≤ a4)
    (hμ : μ ≠ ⊤) :
    (ENNReal.ofReal a1 * ENNReal.ofReal a2 ^ 2 * (2 * (ENNReal.ofReal a3 + ENNReal.ofReal a4 * μ))).toReal =
      a1 * a2 ^ 2 * (2 * (a3 + a4 * μ.toReal)) := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ),
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2,
    ENNReal.toReal_ofReal h3, ENNReal.toReal_ofReal h4, ENNReal.toReal_ofNat]

theorem toReal_form2 {a1 a2 a3 a4 : ℝ} {μ : ℝ≥0∞} (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3) (h4 : 0 ≤ a4)
    (hμ : μ ≠ ⊤) :
    (ENNReal.ofReal a1 * (2 * (ENNReal.ofReal a2 * ENNReal.ofReal a3 +
        ENNReal.ofReal a2 ^ 2 * (ENNReal.ofReal a4 * μ)))).toReal =
      a1 * (2 * (a2 * a3 + a2 ^ 2 * (a4 * μ.toReal))) := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2, ENNReal.toReal_ofReal h3, ENNReal.toReal_ofReal h4,
    ENNReal.toReal_ofNat]

section Regular2

variable (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5 for `Q^{col}`, closed rate (l.2536-2550), with NO sup-bound binder on the displayed field.**
On the window `t - u₀ ≤ min τ₀ h`:
`∑_p ∑_{q ∩ p ≠ ∅} |E Q_p Q_q| ≤ C D₀² (1/N + 1/(N² r^{d-1} h)) + C (𝒜 h² A_b / r)² b⁻² P(bad)/(N r^{2d})`,
`D₀ = 𝒜 h² Zb / r`, `Zb = N^{-1/2} H^{-e}` (the Hilbert-space bound, via `hilbert_bounds` clause 1) in the main term;
`A_b = afieldBnd …` is the explicit deterministic bound of `Afield_norm_le`, used only in the bad-event term.
CONDITIONAL HELPER (count lemma): the hypothesis `hI₂ : ∀ p ∈ Pr, p.1 ∉ I₂ ∧ p.2 ∉ I₂` is discharged by the caller. -/
theorem qPair_intersecting_rate_A (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) (he : 0 < e) (he2 : e < 1 / 2)
    {a₀ : Phase d → ℝ} {C₀ : ℝ} (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ CA : ℝ, 0 < CA ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ keep : Finset (Fin N),
      ∀ Pr : Finset (Fin N × Fin N), (∀ p ∈ Pr, p.1 ≠ p.2 ∧ p.1 ∈ keep ∧ p.2 ∈ keep) →
      ∀ ζ : ℝ, ζ ∈ Icc (0 : ℝ) 1 → ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∀ h : ℝ, 0 < h →
      ∀ ξ : ℝ → ℝ, (∀ u, |ξ u| ≤ 1) → ∀ P : ℝ → Phase d → Pos d →L[ℝ] Pos d, (∀ u z, ‖P u z‖ ≤ 1) →
      ∀ (I₂ : Finset (Fin N)) (Achoice scoreAt orient : Bool),
      (∀ p ∈ Pr, p.1 ∉ I₂ ∧ p.2 ∉ I₂) →
      ∀ u₀ : ℝ, max (t - τ₀) 0 ≤ u₀ → u₀ ≤ t → t - u₀ ≤ h →
      ∑ p ∈ Pr, ∑ q ∈ Pr.filter (fun q => ¬ Disjoint (pairSet p) (pairSet q)),
          |∫ Y, qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient I₂ Y p.1 p.2 *
            qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient I₂ Y q.1 q.2 ∂densAtN f t N| ≤
        C * (Acal d e N r * h ^ 2 * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) / r) ^ 2 *
            (1 / N + 1 / (N ^ 2 * r ^ (d - 1) * h)) +
          C * (Acal d e N r * h ^ 2 * afieldBnd CA K₀ δ H M (alpha d e) N / r) ^ 2 *
            (b⁻¹ ^ 2 * (densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t keep Y}).toReal / (N * (r ^ d) ^ 2)) := by
  obtain ⟨CA, hCA, hAn⟩ := Afield_norm_le hd hs hK2 hKb hχ hw hsol hαs hr₀
  obtain ⟨τ₀, hτ₀, Cσ₁, hCσ₁, A₁, hA₁, Cσ₂, hCσ₂, A₂, hA₂, C₁, hC₁, C₂, hC₂, N₀, hmain⟩ :=
    qPair_intersecting_le_A hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs he he2 ha₀ hT hψ δ hδ0 hδ1
  set K₁ := Cσ₁ * A₁ with hK₁
  set K₂ := Cσ₂ * A₂ with hK₂
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  refine ⟨CA, hCA, τ₀, hτ₀, 32 * K₁ ^ 2 * C₁ + 32 * Real.pi * K₂ ^ 2 * C₂ + 32 * K₁ ^ 2 + 16 * K₂ ^ 2,
    by positivity, N₀, fun N hN H M hR t ht b hb keep Pr hPr ζ hζ r hrp hr1 h hh ξ hξ P hP I₂ Achoice scoreAt orient
      hI₂ u₀ hu₀ hu₀t hτh => ?_⟩
  set Ab : ℝ := afieldBnd CA K₀ δ H M (alpha d e) N with hAbd
  have hAb : ∀ (Z : Config d N) (m n : Fin N),
      ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Z m n t Achoice‖ ≤ Ab := fun Z m n =>
    hAn κ K₀ δ H M N hκ hR t ht I₂ Z m n Achoice
  have hb0 := hmain N hN H M hR t ht b hb keep Pr hPr ζ hζ r hrp hr1 h hh.le ξ hξ P hP I₂ Achoice scoreAt orient Ab
    hAb hI₂ u₀ hu₀ hu₀t
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hR.1
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (0 : ℝ) < N - 1 := by linarith
  have hH : 0 < H := shiftRegime_H_pos hR
  have hRpos : 0 < r ^ d := pow_pos hrp d
  have hτ0 : 0 ≤ t - u₀ := by linarith
  have hNpos : 0 < N := by exact_mod_cast hN0
  have hAb0 : 0 ≤ Ab := (norm_nonneg _).trans (hAb (fun _ => 0) ⟨0, hNpos⟩ ⟨0, hNpos⟩)
  set Zq : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e) with hZq
  have hZ0 : 0 < Zq := mul_pos (Real.rpow_pos_of_pos hN0 _) (Real.rpow_pos_of_pos hH _)
  set μb := densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t keep Y} with hμb
  have hμb_ne : μb ≠ ⊤ := by
    have : IsProbabilityMeasure (densAtN f t N) := by
      have := isProbabilityMeasure_densAt hf₀ hsol ht
      unfold densAtN; infer_instance
    exact measure_ne_top _ _
  have hr2d : r ^ (2 * d) = (r ^ d) ^ 2 := pow_mul' r 2 d
  have hE1 := toReal_form1 (a1 := (h / ((N : ℝ) - 1) * (Cσ₁ * (A₁ * r ^ (-(1 + s + 1))))) ^ 2) (a2 := t - u₀)
    (a3 := C₁ * r ^ (2 * d) * Zq ^ 2) (a4 := b⁻¹ ^ 2 * Ab ^ 2) (μ := μb) (sq_nonneg _) hτ0
    (by positivity) (by positivity) hμb_ne
  have hE2 := toReal_form2 (a1 := (h / ((N : ℝ) - 1) * (Cσ₂ * (A₂ * r ^ (-(1 + s + 1))))) ^ 2) (a2 := t - u₀)
    (a3 := C₂ * r ^ d * Zq ^ 2 * (2 * Real.pi * r)) (a4 := b⁻¹ ^ 2 * Ab ^ 2) (μ := μb) (sq_nonneg _) hτ0
    (by positivity) (by positivity) hμb_ne
  have hcard : (Pr.card : ℝ) ≤ (N : ℝ) ^ 2 := by
    have := Finset.card_le_univ Pr
    simp only [Fintype.card_prod, Fintype.card_fin] at this
    rw [sq]; exact_mod_cast this
  have hqN : ((N : ℝ) - 1)⁻¹ * N ≤ 2 := by
    rw [inv_mul_le_iff₀ hN1]; linarith
  have hrpow : r ^ (-(1 + s + 1)) = r ^ (-(1 + s)) / r := by
    rw [show -(1 + s + 1) = -(1 + s) + -1 by ring, Real.rpow_add hrp, Real.rpow_neg_one, div_eq_mul_inv]
  have hDA' : N * r ^ d * r ^ (-(1 + s + 1)) * h ^ 2 ≤ Acal d e N r * h ^ 2 / r := by
    rw [hrpow, show N * r ^ d * (r ^ (-(1 + s)) / r) * h ^ 2 =
      N * r ^ d * r ^ (-(1 + s)) * h ^ 2 / r by ring]
    have := rate_D_le_Acal hαs hN0.le hrp (by linarith : r ≤ 1)
    gcongr
  have hD0' : 0 ≤ N * r ^ d * r ^ (-(1 + s + 1)) * h ^ 2 := by positivity
  set Bb : ℝ := b⁻¹ ^ 2 * (Ab / Zq) ^ 2 with hBb
  have hN1' : (N : ℝ) - 1 ≠ 0 := hN1.ne'
  have hEq : (Pr.card : ℝ) * (4 * N * ((h / ((N : ℝ) - 1) * (Cσ₁ * (A₁ * r ^ (-(1 + s + 1))))) ^ 2 * (t - u₀) ^ 2 *
          (2 * (C₁ * r ^ (2 * d) * Zq ^ 2 + b⁻¹ ^ 2 * Ab ^ 2 * μb.toReal))) +
        2 * ((h / ((N : ℝ) - 1) * (Cσ₂ * (A₂ * r ^ (-(1 + s + 1))))) ^ 2 *
          (2 * ((t - u₀) * (C₂ * r ^ d * Zq ^ 2 * (2 * Real.pi * r)) +
            (t - u₀) ^ 2 * (b⁻¹ ^ 2 * Ab ^ 2 * μb.toReal))))) =
      (Pr.card : ℝ) * (4 * N * (((((N : ℝ) - 1)⁻¹) * (K₁ * (N * r ^ d * r ^ (-(1 + s + 1)) * h ^ 2 * Zq) /
            (N * r ^ d * h))) ^ 2 * (t - u₀) ^ 2 * (2 * (C₁ * (r ^ d) ^ 2 + Bb * μb.toReal))) +
        2 * ((((N : ℝ) - 1)⁻¹ * (K₂ * (N * r ^ d * r ^ (-(1 + s + 1)) * h ^ 2 * Zq) / (N * r ^ d * h))) ^ 2 *
          (2 * ((t - u₀) * (C₂ * r ^ d * (2 * Real.pi * r)) + (t - u₀) ^ 2 * (Bb * μb.toReal))))) := by
    rw [hr2d, hBb, hK₁, hK₂]
    field_simp
  rw [hE1, hE2] at hb0
  refine hb0.trans (le_of_eq_of_le hEq ?_)
  refine (g5_rate_real (Nat.pos_iff_ne_zero.1 (by omega)) (by linarith) hcard (inv_nonneg.2 hN1.le) hqN hh
    hτ0 hτh hC₁ hC₂ hrp rfl (by positivity) ENNReal.toReal_nonneg).trans ?_
  have hX1 : 0 ≤ 1 / (N : ℝ) + 1 / (N ^ 2 * r ^ (d - 1) * h) := by positivity
  have hX2 : 0 ≤ b⁻¹ ^ 2 * μb.toReal / (N * (r ^ d) ^ 2) := by positivity
  have hC0 : 0 ≤ 32 * K₁ ^ 2 * C₁ + 32 * Real.pi * K₂ ^ 2 * C₂ + 32 * K₁ ^ 2 + 16 * K₂ ^ 2 := by positivity
  have hD2 : (N * r ^ d * r ^ (-(1 + s + 1)) * h ^ 2 * Zq) ^ 2 * (Bb * μb.toReal / (N * (r ^ d) ^ 2)) =
      (N * r ^ d * r ^ (-(1 + s + 1)) * h ^ 2) ^ 2 * Ab ^ 2 * (b⁻¹ ^ 2 * μb.toReal / (N * (r ^ d) ^ 2)) := by
    rw [hBb]
    field_simp
  have hs1 : (N * r ^ d * r ^ (-(1 + s + 1)) * h ^ 2 * Zq) ^ 2 ≤ (Acal d e N r * h ^ 2 * Zq / r) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    calc N * r ^ d * r ^ (-(1 + s + 1)) * h ^ 2 * Zq = (N * r ^ d * r ^ (-(1 + s + 1)) * h ^ 2) * Zq := rfl
      _ ≤ (Acal d e N r * h ^ 2 / r) * Zq := mul_le_mul_of_nonneg_right hDA' hZ0.le
      _ = Acal d e N r * h ^ 2 * Zq / r := by ring
  have hs2 : (N * r ^ d * r ^ (-(1 + s + 1)) * h ^ 2 * Ab) ^ 2 ≤ (Acal d e N r * h ^ 2 * Ab / r) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    calc N * r ^ d * r ^ (-(1 + s + 1)) * h ^ 2 * Ab = (N * r ^ d * r ^ (-(1 + s + 1)) * h ^ 2) * Ab := rfl
      _ ≤ (Acal d e N r * h ^ 2 / r) * Ab := mul_le_mul_of_nonneg_right hDA' hAb0
      _ = Acal d e N r * h ^ 2 * Ab / r := by ring
  have hs2' : (N * r ^ d * r ^ (-(1 + s + 1)) * h ^ 2) ^ 2 * Ab ^ 2 ≤ (Acal d e N r * h ^ 2 * Ab / r) ^ 2 := by
    rw [← mul_pow]; exact hs2
  calc (32 * K₁ ^ 2 * C₁ + 32 * Real.pi * K₂ ^ 2 * C₂ + 32 * K₁ ^ 2 + 16 * K₂ ^ 2) *
          (N * r ^ d * r ^ (-(1 + s + 1)) * h ^ 2 * Zq) ^ 2 * (1 / N + 1 / (N ^ 2 * r ^ (d - 1) * h)) +
        (32 * K₁ ^ 2 * C₁ + 32 * Real.pi * K₂ ^ 2 * C₂ + 32 * K₁ ^ 2 + 16 * K₂ ^ 2) *
          (N * r ^ d * r ^ (-(1 + s + 1)) * h ^ 2 * Zq) ^ 2 * (Bb * μb.toReal / (N * (r ^ d) ^ 2))
      ≤ (32 * K₁ ^ 2 * C₁ + 32 * Real.pi * K₂ ^ 2 * C₂ + 32 * K₁ ^ 2 + 16 * K₂ ^ 2) *
            (Acal d e N r * h ^ 2 * Zq / r) ^ 2 * (1 / N + 1 / (N ^ 2 * r ^ (d - 1) * h)) +
          (32 * K₁ ^ 2 * C₁ + 32 * Real.pi * K₂ ^ 2 * C₂ + 32 * K₁ ^ 2 + 16 * K₂ ^ 2) *
            (Acal d e N r * h ^ 2 * Ab / r) ^ 2 * (b⁻¹ ^ 2 * μb.toReal / (N * (r ^ d) ^ 2)) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1 hC0) hX1
        · rw [mul_assoc, hD2, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2' hC0) hX2
    _ = _ := rfl

end Regular2

end KineticRiesz.Impl.LaneC.PropGradientAux
