module

public import KineticRiesz.Impl.LaneM.Grad.ZfixGen

/-!
# prop:gradient, G5-T `retain` clause, part 2: endpoint marginals in `Zdel` form

Author M (Lane M); copied from B's v2 `PropGradientInterEnd2` (`one_shared_pi`, `two_shared_pi`, `one_shared_pair`,
queued R320) with the integrand evaluated at `zdMap del Zfix Y` and the single replaced step
`lintegral_pi_le_good_split` -> `lintegral_pi_zd_le_good_split` (ZfixGen). The marginal bounds `one_shared_end` /
`two_shared_end` (B, staged) are used unchanged: they hold at any values off `ext ∪ S`.
Hypotheses added relative to B: `del`, `Zfix`, `ext ∩ del = ∅`, and the shared labels avoid `del`.
Source l.2501-2502 (fixed sources), l.2531-2546.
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
/-- **G5e-2, `Zdel` form (one shared label).** As `one_shared_pi`, but the integrand is evaluated at
`zdMap del Zfix Y` (labels of `del` held at the fixed values `Zfix`); `ext`, the shared labels `a, c₁, c₂` avoid `del`;
`src` is arbitrary with `(src \ ext).card ≤ 10`. The bad event is unchanged. -/
theorem one_shared_pi_zd (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ del : Finset (Fin N), (∀ k ∈ ext, k ∉ del) → ∀ Zfix : Config d N,
      ∀ a c₁ c₂ p₂ : Fin N, c₁ ≠ a → c₂ ≠ a → c₂ ≠ c₁ → (p₂ = a ∨ p₂ = c₁) →
      a ∉ ext → c₁ ∉ ext → c₂ ∉ ext → a ∉ del → c₁ ∉ del → c₂ ∉ del →
      ∀ src : Finset (Fin N), (src \ ext).card ≤ 10 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ u ∈ Icc (max (t - H) 0) t, ∀ u' ∈ Icc (max (t - H) 0) t,
      ∫⁻ Y, ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (zdMap del Zfix Y a) ^ 2) *
            ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) (zdMap del Zfix Y) c₁ a t u) *
              (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) (zdMap del Zfix Y) c₂ p₂ t u'))
          ∂densAtN f t N ≤
        ENNReal.ofReal (C * r ^ (2 * d)) +
          ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} := by
  obtain ⟨C, hC0, N₀, hend⟩ := one_shared_end hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs
    ha₀ hT δ hδ0 hδ1
  refine ⟨C, hC0, N₀, fun N hN H M hR t ht b hb ext del hed Zfix a c₁ c₂ p₂ h1a h2a h21 hp2 haE h1E h2E haD h1D h2D
    src hsrc r hrp hr1 u hu u' hu' => ?_⟩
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
  show ∫⁻ Y, F (zdMap del Zfix Y) ∂Measure.pi (fun _ : Fin N => densAt f t) ≤ _
  have hSd : ∀ k ∈ insert a ({c₁, c₂} : Finset (Fin N)), k ∉ del := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> assumption
  refine lintegral_pi_zd_le_good_split (fun _ => densAt f t) (insert a {c₁, c₂}) del Zfix hFm hSd
    (GoodEvent 1 e r₀ δ H M Zf t ext) (fun x hx => (goodEvent_zdMap hed Zfix x).2 hx) _ _ (fun x hx => ?_)
    (fun x => ?_)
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
/-- **G5e-2, `Zdel` form (two shared labels).** As `two_shared_pi` with the integrand at `zdMap del Zfix Y`. -/
theorem two_shared_pi_zd (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ del : Finset (Fin N), (∀ k ∈ ext, k ∉ del) → ∀ Zfix : Config d N,
      ∀ a c : Fin N, c ≠ a → a ∉ ext → c ∉ ext → a ∉ del → c ∉ del →
      ∀ src : Finset (Fin N), (src \ ext).card ≤ 10 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ u ∈ Icc (max (t - H) 0) t, ∀ u' ∈ Icc (max (t - H) 0) t,
      let J : ℝ≥0∞ := ∫⁻ Y, ENNReal.ofReal
            (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (zdMap del Zfix Y a) ^ 2) *
            ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) (zdMap del Zfix Y) c a t u) *
              (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) (zdMap del Zfix Y) c a t u'))
          ∂densAtN f t N
      let Bad : ℝ≥0∞ := ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y}
      J ≤ ENNReal.ofReal (C * r ^ d) + Bad ∧
        (u ≠ u' → J ≤ ENNReal.ofReal (C * r ^ (2 * d) / |u - u'| ^ d) + Bad) := by
  obtain ⟨C, hC0, N₀, hend⟩ := two_shared_end hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs
    ha₀ hT δ hδ0 hδ1
  refine ⟨C, hC0, N₀, fun N hN H M hR t ht b hb ext del hed Zfix a c hca haE hcE haD hcD src hsrc r hrp hr1
    u hu u' hu' => ?_⟩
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
  have hJ : J = ∫⁻ Y, F (zdMap del Zfix Y) ∂Measure.pi (fun _ : Fin N => densAt f t) := rfl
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
  have hSd : ∀ k ∈ insert a ({c} : Finset (Fin N)), k ∉ del := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  have hgood : ∀ x, GoodEvent 1 e r₀ δ H M Zf t ext x → GoodEvent 1 e r₀ δ H M Zf t ext (zdMap del Zfix x) :=
    fun x hx => (goodEvent_zdMap hed Zfix x).2 hx
  constructor
  · rw [hJ]
    exact lintegral_pi_zd_le_good_split (fun _ => densAt f t) (insert a {c}) del Zfix hFm hSd
      (GoodEvent 1 e r₀ δ H M Zf t ext) hgood _ _ (fun x hx => (hmarg x).trans_le
        (hend N hN H M hR t ht b hb ext x hx a c hca haE hcE src hsrc r hrp hr1 u hu u' hu').1) hBd
  · intro hne
    rw [hJ]
    exact lintegral_pi_zd_le_good_split (fun _ => densAt f t) (insert a {c}) del Zfix hFm hSd
      (GoodEvent 1 e r₀ δ H M Zf t ext) hgood _ _ (fun x hx => (hmarg x).trans_le
        ((hend N hN H M hR t ht b hb ext x hx a c hca haE hcE src hsrc r hrp hr1 u hu u' hu').2 hne)) hBd

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G5e-3 (K1), `Zdel` form.** One shared label between `(i,j)` and `(k,l)`, score weight at `i`, integrand at
`zdMap del Zfix Y` (the four shared-label configurations). -/
theorem one_shared_pair_zd (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ del : Finset (Fin N), (∀ k ∈ ext, k ∉ del) → ∀ Zfix : Config d N,
      ∀ i j k l : Fin N, i ≠ j → k ≠ l → (k = i ∨ k = j ∨ l = i ∨ l = j) →
      ¬ ((k = i ∧ l = j) ∨ (k = j ∧ l = i)) →
      i ∉ ext → j ∉ ext → k ∉ ext → l ∉ ext → i ∉ del → j ∉ del → k ∉ del → l ∉ del →
      ∀ src : Finset (Fin N), (src \ ext).card ≤ 10 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ u ∈ Icc (max (t - H) 0) t, ∀ u' ∈ Icc (max (t - H) 0) t,
      ∫⁻ Y, ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (zdMap del Zfix Y i) ^ 2) *
            ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) (zdMap del Zfix Y) i j t u) *
              (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inr ())) (zdMap del Zfix Y) k l t u'))
          ∂densAtN f t N ≤
        ENNReal.ofReal (C * r ^ (2 * d)) +
          ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} := by
  obtain ⟨C, hC0, N₀, h1⟩ := one_shared_pi_zd hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs
    ha₀ hT δ hδ0 hδ1
  refine ⟨C, hC0, N₀, fun N hN H M hR t ht b hb ext del hed Zfix i j k l hij hkl hsh hnot hiE hjE hkE hlE
    hiD hjD hkD hlD src hsrc r hrp hr1 u hu u' hu' => ?_⟩
  rcases hsh with h | h | h | h <;> subst h
  · -- k = i: a = k, c₁ = j, c₂ = l, p₂ = k
    have hlj : l ≠ j := fun h => hnot (Or.inl ⟨rfl, h⟩)
    refine (le_of_eq (lintegral_congr fun Y => ?_)).trans (h1 N hN H M hR t ht b hb ext del hed Zfix k j l k
      hij.symm hkl.symm hlj (Or.inl rfl) hiE hjE hlE hiD hjD hlD src hsrc r hrp hr1 u hu u' hu')
    rw [ind_hitDiff_swap src _ (zdMap del Zfix Y) j k t u, ind_hitDiff_swap src _ (zdMap del Zfix Y) l k t u']
  · -- k = j: a = i, c₁ = k, c₂ = l, p₂ = k
    have hli : l ≠ i := fun h => hnot (Or.inr ⟨rfl, h⟩)
    refine (le_of_eq (lintegral_congr fun Y => ?_)).trans (h1 N hN H M hR t ht b hb ext del hed Zfix i k l k
      hij.symm hli hkl.symm (Or.inr rfl) hiE hjE hlE hiD hjD hlD src hsrc r hrp hr1 u hu u' hu')
    rw [ind_hitDiff_swap src _ (zdMap del Zfix Y) k i t u, ind_hitDiff_swap src _ (zdMap del Zfix Y) l k t u']
  · -- l = i: a = l, c₁ = j, c₂ = k, p₂ = l
    have hkj : k ≠ j := fun h => hnot (Or.inr ⟨h, rfl⟩)
    refine (le_of_eq (lintegral_congr fun Y => ?_)).trans (h1 N hN H M hR t ht b hb ext del hed Zfix l j k l
      hij.symm hkl hkj (Or.inl rfl) hiE hjE hkE hiD hjD hkD src hsrc r hrp hr1 u hu u' hu')
    rw [ind_hitDiff_swap src _ (zdMap del Zfix Y) j l t u]
  · -- l = j: a = i, c₁ = l, c₂ = k, p₂ = l
    have hki : k ≠ i := fun h => hnot (Or.inl ⟨h, rfl⟩)
    refine (le_of_eq (lintegral_congr fun Y => ?_)).trans (h1 N hN H M hR t ht b hb ext del hed Zfix i l k l
      hij.symm hki hkl (Or.inr rfl) hiE hjE hkE hiD hjD hkD src hsrc r hrp hr1 u hu u' hu')
    rw [ind_hitDiff_swap src _ (zdMap del Zfix Y) l i t u]

end Regular

end KineticRiesz.Impl.LaneM.Grad
