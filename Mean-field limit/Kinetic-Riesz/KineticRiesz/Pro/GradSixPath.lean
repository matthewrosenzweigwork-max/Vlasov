module

public import KineticRiesz.Pro.GradSixTree
public import KineticRiesz.Impl.LaneC.PropGradientInterQEndU
public import KineticRiesz.Impl.LaneC.PropGradientRemoveD

/-!
# prop:gradient, node G6-Q (part 4): the `‖A‖²`-weighted fixed-time estimates of the `Q`-removal (`Zdel` form)

Based on B’s PropGradientQPi draft. Velocity-kind analogue of `path3_pi_zd` and `disj_pi_zd` (`PropGradientRemoveB`, `RemoveC`) with the displayed field `A_a^{a c₁}` in the root weight.
* `root_weight_zd_bound` (generic): good/bad splitting through a marginal with a configuration-dependent main bound
  `(∫ w(y) A(x[a ↦ y]) dy) Kc`; the root integral is handled by Tonelli and the Hilbert bound `afield_hilbert`
  (`‖A‖` carries no sup bound in the main term), and `Zdel` is transparent for `A` since `I₂ ∩ del = ∅`.
* `q_path3_pi_zd`: path of three edges `(c₁,a)`, `(c₂,p₂)`, `(c₃,c₂)` (velocity, unshifted, velocity).
This gives `C ρ₁^d ρ₂^d (ρ₃^d) Zp² + b^{-(ka+kc)} Ab² P(bad)` with `Zp = N^{-1/2} H^{-e}`, source l.2576-2590.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneM.Grad
open scoped ENNReal NNReal

variable {d : ℕ}

section Generic

variable {ι X : Type*} [DecidableEq ι] [MeasurableSpace X]

/-- Good/bad splitting through `Zdel`, with a configuration-dependent bound on the good event. -/
theorem lintegral_pi_zd_le_good_split_A [Fintype ι] (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (S del : Finset ι) (z : ι → X) {F : (ι → X) → ℝ≥0∞} (hF : Measurable F) (hS : ∀ k ∈ S, k ∉ del)
    (Good : (ι → X) → Prop) (hGood : ∀ x, Good x → Good (zdMap del z x)) (A : (ι → X) → ℝ≥0∞) (B : ℝ≥0∞)
    (hA : ∀ x, Good x → (∫⋯∫⁻_S, F ∂μ) x ≤ A x) (hB : ∀ x, (∫⋯∫⁻_S, F ∂μ) x ≤ B) :
    ∫⁻ x, F (zdMap del z x) ∂Measure.pi μ ≤
      ∫⁻ x, A (zdMap del z x) ∂Measure.pi μ + B * Measure.pi μ {x | ¬ Good x} :=
  lintegral_pi_le_good_split' μ S (F := fun x => F (zdMap del z x)) (hF.comp (measurable_zdMap del z)) Good
    (fun x => A (zdMap del z x)) B
    (fun x hx => by rw [lmarginal_comp_zdMap μ S del z F hS x]; exact hA _ (hGood x hx))
    (fun x => by rw [lmarginal_comp_zdMap μ S del z F hS x]; exact hB _)

/-- The generic root-weight bound: on the good event the `S`-marginal is `≤ (∫ w(y) Aw(x[a ↦ y]) dν(y)) Kc`; the root integral is
then handled by Tonelli and the `L²` bound `hhil` of `Aw` in the root variable (transparent for `Zdel` through `hcongr`). -/
theorem root_weight_zd_bound [Fintype ι] (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)] (ν : Measure X)
    [SFinite ν] (S del : Finset ι) (z0 : ι → X) {F : (ι → X) → ℝ≥0∞} (hF : Measurable F)
    (hS : ∀ k ∈ S, k ∉ del) (Good : (ι → X) → Prop) (hGood : ∀ x, Good x → Good (zdMap del z0 x)) (a : ι)
    (w : X → ℝ≥0∞) (Aw : (ι → X) → ℝ≥0∞) (hw : Measurable w) (hAw : Measurable Aw) (Kc B Zb : ℝ≥0∞)
    (hgood : ∀ x, Good x → (∫⋯∫⁻_S, F ∂μ) x ≤ (∫⁻ y, w y * Aw (Function.update x a y) ∂ν) * Kc)
    (hbad : ∀ x, (∫⋯∫⁻_S, F ∂μ) x ≤ B)
    (hcongr : ∀ x y, Aw (Function.update (zdMap del z0 x) a y) = Aw (Function.update x a y))
    (hhil : ∀ y, ∫⁻ x, Aw (Function.update x a y) ∂Measure.pi μ ≤ Zb) :
    ∫⁻ x, F (zdMap del z0 x) ∂Measure.pi μ ≤
      (∫⁻ y, w y ∂ν) * Zb * Kc + B * Measure.pi μ {x | ¬ Good x} := by
  refine (lintegral_pi_zd_le_good_split_A μ S del z0 hF hS Good hGood
    (fun x => (∫⁻ y, w y * Aw (Function.update x a y) ∂ν) * Kc) B hgood hbad).trans ?_
  refine add_le_add ?_ le_rfl
  have hjm : Measurable fun p : (ι → X) × X => w p.2 * Aw (Function.update p.1 a p.2) :=
    (hw.comp measurable_snd).mul (hAw.comp measurable_update')
  have hzd : Measurable (zdMap del z0 : (ι → X) → ι → X) := measurable_zdMap del z0
  have hjm' : Measurable fun p : (ι → X) × X => w p.2 * Aw (Function.update (zdMap del z0 p.1) a p.2) :=
    (hw.comp measurable_snd).mul
      (hAw.comp (measurable_update'.comp ((hzd.comp measurable_fst).prodMk measurable_snd)))
  have hmeas : Measurable fun x : ι → X => ∫⁻ y, w y * Aw (Function.update (zdMap del z0 x) a y) ∂ν :=
    hjm'.lintegral_prod_right'
  calc ∫⁻ x, (∫⁻ y, w y * Aw (Function.update (zdMap del z0 x) a y) ∂ν) * Kc ∂Measure.pi μ
      = (∫⁻ x, ∫⁻ y, w y * Aw (Function.update (zdMap del z0 x) a y) ∂ν ∂Measure.pi μ) * Kc :=
        lintegral_mul_const _ hmeas
    _ = (∫⁻ y, ∫⁻ x, w y * Aw (Function.update x a y) ∂Measure.pi μ ∂ν) * Kc := by
        congr 1
        calc ∫⁻ x, ∫⁻ y, w y * Aw (Function.update (zdMap del z0 x) a y) ∂ν ∂Measure.pi μ
            = ∫⁻ x, ∫⁻ y, w y * Aw (Function.update x a y) ∂ν ∂Measure.pi μ :=
              lintegral_congr fun x => lintegral_congr fun y => by rw [hcongr]
          _ = ∫⁻ y, ∫⁻ x, w y * Aw (Function.update x a y) ∂Measure.pi μ ∂ν :=
              lintegral_lintegral_swap hjm.aemeasurable
    _ ≤ (∫⁻ y, w y * Zb ∂ν) * Kc := by
        refine mul_le_mul' (lintegral_mono fun y => ?_) le_rfl
        have hm : Measurable (fun x => Aw (Function.update x a y)) :=
          hAw.comp (measurable_update'.comp (measurable_id.prodMk measurable_const))
        rw [lintegral_const_mul _ hm]
        exact mul_le_mul' le_rfl (hhil y)
    _ = (∫⁻ y, w y ∂ν) * Zb * Kc := by rw [lintegral_mul_const _ hw]

end Generic

section Regular

variable (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ in
/-- **G6-Q-7 (path of three edges, `‖A‖²`-weighted, `Zdel` form).** Under `f_t^{⊗N} ∘ Zdel`, with the displayed field `A_a^{a c₁}`
(sources `I₂`, disjoint from `del` and from the four labels), edges `(c₁,a)` velocity, `(c₂,p₂)` unshifted, `(c₃,c₂)` velocity:
`E[σ(a)^{ka} σ(c₁)^{kc} ‖A‖² 1 1 1] ≤ C ρ₁^d ρ₂^d ρ₃^d Zp² + b^{-(ka+kc)} Ab² P(¬ good(ext))`. -/
theorem q_path3_pi_zd (hd35 : 3 ≤ d ∧ d ≤ 5) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ (r₀ : ℝ), 0 < r₀ → (∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) →
      ∀ (e κ K₀ : ℝ), 0 < κ → 1 + s ≤ alpha d e → 0 < e → e < 1 / 2 → ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ del : Finset (Fin N), (∀ k ∈ ext, k ∉ del) → ∀ Zfix : Config d N,
      ∀ (I₂ : Finset (Fin N)) (Achoice : Bool) (Ab : ℝ),
      (∀ (Z : Config d N) (m n : Fin N), ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Z m n t Achoice‖ ≤ Ab) →
      (∀ k ∈ I₂, k ∉ del) →
      ∀ a c₁ c₂ c₃ p₂ : Fin N, c₁ ≠ a → c₂ ≠ a → c₃ ≠ a → c₂ ≠ c₁ → c₃ ≠ c₁ → c₃ ≠ c₂ →
      (p₂ = a ∨ p₂ = c₁) → a ∉ ext → c₁ ∉ ext → c₂ ∉ ext → c₃ ∉ ext →
      a ∉ del → c₁ ∉ del → c₂ ∉ del → c₃ ∉ del → a ∉ I₂ → c₁ ∉ I₂ → c₂ ∉ I₂ → c₃ ∉ I₂ →
      ∀ src₁ src₃ : Finset (Fin N), (src₁ \ ext).card ≤ 10 → (src₃ \ ext).card ≤ 10 →
      ∀ ζ : ℝ, ζ ∈ Icc (0 : ℝ) 1 →
      ∀ ρ₁ ρ₂ ρ₃ : ℝ, 0 < ρ₁ → ρ₁ ≤ 3 → 0 < ρ₂ → ρ₂ ≤ 3 → 0 < ρ₃ → ρ₃ ≤ 3 →
      ∀ u₁ ∈ Icc (max (t - τ₀) 0) t, ∀ u₂ ∈ Icc (max (t - H) 0) t, ∀ u₃ ∈ Icc (max (t - τ₀) 0) t,
      ∀ ka kc : ℕ, ka ≤ 2 → kc ≤ 2 →
      ∫⁻ Y, ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (zdMap del Zfix Y a) ^ ka *
            KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (zdMap del Zfix Y c₁) ^ kc) *
          (‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ (zdMap del Zfix Y) a c₁ t Achoice‖ₑ ^ 2 *
            ((closedBall (0 : Pos d) ρ₁).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src₁ (Sum.inr (Sum.inl ζ)) (zdMap del Zfix Y) c₁ a t u₁) *
              (closedBall (0 : Pos d) ρ₂).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) (zdMap del Zfix Y) c₂ p₂
                  t u₂) *
              (closedBall (0 : Pos d) ρ₃).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src₃ (Sum.inr (Sum.inl ζ)) (zdMap del Zfix Y) c₃ c₂ t u₃)))
          ∂densAtN f t N ≤
        ENNReal.ofReal (C * (ρ₁ ^ d * ρ₂ ^ d * ρ₃ ^ d) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2) +
          ENNReal.ofReal (b⁻¹ ^ (ka + kc) * Ab ^ 2) *
            densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} := by
  obtain ⟨τ₀, hτ₀, hend0⟩ := tree_end_u hd35 K s hs hK2 CK hKb hr w f₀ hw hf₀ T hT f Φ hsol Zf hZ χ hχ
  refine ⟨τ₀, hτ₀, ?_⟩
  intro r₀ hr₀ hr₀d e κ K₀ hκ hαs he he2 δ hδ0 hδ1
  obtain ⟨Ce, hCe, N₁, hend⟩ := hend0 r₀ hr₀ hr₀d e κ K₀ hκ hαs δ hδ0 hδ1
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
  refine ⟨Cg ^ 4 * Wm * Ce ^ 3 * CH ^ 2, by positivity, max N₁ N₂, fun N hN H M hR t ht b hb ext del hed Zfix I₂
    Achoice Ab hAb hI₂D a c₁ c₂ c₃ p₂ h1a h2a h3a h21 h31 h32 hp2 haE h1E h2E h3E haD h1D h2D h3D haI h1I h2I h3I
    src₁ src₃ hs1 hs3 ζ hζ ρ₁ ρ₂ ρ₃ hρ₁ hρ₁3 hρ₂ hρ₂3 hρ₃ hρ₃3 u₁ hu₁ u₂ hu₂ u₃ hu₃ ka kc hka hkc => ?_⟩
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN₂ : N₂ ≤ N := (le_max_right _ _).trans hN
  have hH : 0 < H := shiftRegime_H_pos hR
  have hM : 0 < M := shiftRegime_M_pos hR
  have := isProbabilityMeasure_densAt hf₀ hsol ht
  have hwinI : ∀ v ∈ Icc (max (t - τ₀) 0) t, v ∈ Icc (0 : ℝ) t := fun v hv => ⟨(le_max_right _ _).trans hv.1, hv.2⟩
  set E₁ : Config d N → ℝ≥0∞ := fun Y => (closedBall (0 : Pos d) ρ₁).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src₁ (Sum.inr (Sum.inl ζ)) Y c₁ a t u₁) with hE₁d
  set E₂ : Config d N → ℝ≥0∞ := fun Y => (closedBall (0 : Pos d) ρ₂).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) Y c₂ p₂ t u₂) with hE₂d
  set E₃ : Config d N → ℝ≥0∞ := fun Y => (closedBall (0 : Pos d) ρ₃).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src₃ (Sum.inr (Sum.inl ζ)) Y c₃ c₂ t u₃) with hE₃d
  have hE₁ : Measurable E₁ := measurable_hitVel hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH (alpha d e) ρ₁ src₁
    c₁ a ζ ht u₁
  have hE₂ : Measurable E₂ := measurable_hitInl hd hs hK2 hKb hr hw hsol hZ δ H (alpha d e) ρ₂ ∅ c₂ p₂ t u₂
  have hE₃ : Measurable E₃ := measurable_hitVel hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH (alpha d e) ρ₃ src₃
    c₃ c₂ ζ ht u₃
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
    Afield_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH (alpha d e) I₂ a c₁ ht Achoice
  set Aw : Config d N → ℝ≥0∞ := fun Y => ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Y a c₁ t Achoice‖ₑ ^ 2 with hAwd
  have hAm : Measurable Aw := (hAc.measurable.enorm).pow_const 2
  set wr : Phase d → ℝ≥0∞ := fun z => ENNReal.ofReal (f t z) * ENNReal.ofReal (σ z ^ ka) with hwr
  have hwrm : Measurable wr := hfm.mul (ENNReal.measurable_ofReal.comp ((hσm).pow_const ka))
  set F : Config d N → ℝ≥0∞ := fun Y => ENNReal.ofReal (σ (Y a) ^ ka * σ (Y c₁) ^ kc) *
    (Aw Y * (E₁ Y * E₂ Y * E₃ Y)) with hFd
  have hFm : Measurable F :=
    (ENNReal.measurable_ofReal.comp (((hσm.comp (measurable_pi_apply a)).pow_const ka).mul
      ((hσm.comp (measurable_pi_apply c₁)).pow_const kc))).mul (hAm.mul ((hE₁.mul hE₂).mul hE₃))
  have hg : ∀ k : ℕ, k ≤ 2 → ∀ z, ENNReal.ofReal (f t z) * ENNReal.ofReal (σ z ^ k) ≤
      ENNReal.ofReal Cg * ENNReal.ofReal (shearWeight w t z) := fun k hk z => by
    rw [← ENNReal.ofReal_mul (hf0 z), ← ENNReal.ofReal_mul hCg0]
    exact ENNReal.ofReal_le_ofReal (hCg t ht b hb k hk z)
  have hgm : ∀ k : ℕ, Measurable fun z => ENNReal.ofReal (f t z) * ENNReal.ofReal (σ z ^ k) := fun k =>
    hfm.mul (ENNReal.measurable_ofReal.comp (hσm.pow_const k))
  have hfω : ∀ z, ENNReal.ofReal (f t z) ≤ ENNReal.ofReal Cg * ENNReal.ofReal (shearWeight w t z) := fun z => by
    simpa using hg 0 (Nat.zero_le _) z
  have haS : a ∉ ({c₁, c₂, c₃} : Finset (Fin N)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm h1a, Ne.symm h2a, Ne.symm h3a⟩
  have h1S : c₁ ∉ ({c₂, c₃} : Finset (Fin N)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm h21, Ne.symm h31⟩
  have h2S : c₂ ∉ ({c₃} : Finset (Fin N)) := by simpa using h32.symm
  have : SigmaFinite ((volume : Measure (Phase d)).withDensity fun z => ENNReal.ofReal (f t z)) := by
    change SigmaFinite (densAt f t); infer_instance
  -- the tree data
  have hinj : Function.Injective ![c₁, c₂, c₃] := vec3_injective h21.symm h31.symm h32.symm
  have hdesc : ∀ n : Fin 3, ![a, p₂, c₂] n = a ∨ ∃ n' < n, ![c₁, c₂, c₃] n' = ![a, p₂, c₂] n := by
    intro n
    fin_cases n
    · exact Or.inl rfl
    · rcases hp2 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨0, by decide, by simp [h]⟩
    · exact Or.inr ⟨1, by decide, by simp⟩
  have hca : ∀ n : Fin 3, ![c₁, c₂, c₃] n ≠ a := by
    intro n; fin_cases n
    · exact h1a
    · exact h2a
    · exact h3a
  have hcE : ∀ n : Fin 3, ![c₁, c₂, c₃] n ∉ ext := by
    intro n; fin_cases n
    · exact h1E
    · exact h2E
    · exact h3E
  have himg : Finset.univ.image ![c₁, c₂, c₃] = {c₁, c₂, c₃} := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨n, rfl⟩
      fin_cases n <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hSd : ∀ k ∈ insert a ({c₁, c₂, c₃} : Finset (Fin N)), k ∉ del := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> assumption
  set gv : Fin 3 → Phase d → ℝ≥0∞ := ![fun z => ENNReal.ofReal (f t z) * ENNReal.ofReal (σ z ^ kc),
    fun z => ENNReal.ofReal (f t z), fun z => ENNReal.ofReal (f t z)] with hgvd
  set Kc : ℝ≥0∞ := ENNReal.ofReal (Cg ^ 3 * ∏ n : Fin 3, (Ce * ![ρ₁, ρ₂, ρ₃] n ^ d)) with hKcd
  show ∫⁻ Y, F (zdMap del Zfix Y) ∂Measure.pi (fun _ : Fin N => densAt f t) ≤ _
  have hmain := root_weight_zd_bound (fun _ : Fin N => densAt f t) (volume : Measure (Phase d))
    (insert a ({c₁, c₂, c₃} : Finset (Fin N))) del Zfix hFm hSd (GoodEvent 1 e r₀ δ H M Zf t ext)
    (fun x hx => (goodEvent_zdMap hed Zfix x).2 hx) a wr Aw hwrm hAm Kc
    (ENNReal.ofReal (b⁻¹ ^ (ka + kc) * Ab ^ 2)) (ENNReal.ofReal ((CH * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e))) ^ 2))
    (fun x hx => ?_) (fun x => ?_) (fun x y => ?_) (fun y => ?_)
  · refine hmain.trans ?_
    refine add_le_add ?_ le_rfl
    calc (∫⁻ y, wr y) * ENNReal.ofReal ((CH * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e))) ^ 2) * Kc
        ≤ (ENNReal.ofReal Cg * ENNReal.ofReal Wm) *
            ENNReal.ofReal ((CH * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e))) ^ 2) * Kc := by
          refine mul_le_mul' (mul_le_mul' ?_ le_rfl) le_rfl
          calc ∫⁻ z, wr z ≤ ∫⁻ z, ENNReal.ofReal Cg * ENNReal.ofReal (shearWeight w t z) :=
                lintegral_mono fun z => hg ka hka z
            _ = ENNReal.ofReal Cg * ∫⁻ z, ENNReal.ofReal (shearWeight w t z) := lintegral_const_mul _ hωm
            _ = ENNReal.ofReal Cg * ENNReal.ofReal Wm := by
                rw [lintegral_shearWeight_eq hw t, hWm, ENNReal.ofReal_toReal hwint]
      _ = ENNReal.ofReal (Cg ^ 4 * Wm * Ce ^ 3 * CH ^ 2 * (ρ₁ ^ d * ρ₂ ^ d * ρ₃ ^ d) *
            ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2) := by
          have hZ0 : 0 ≤ ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) := by
            have hN0 : (0 : ℝ) < N := by
              have := hR.1; linarith [(show (0 : ℝ) ≤ 2 from by norm_num)]
            exact mul_nonneg (Real.rpow_nonneg hN0.le _) (Real.rpow_nonneg hH.le _)
          have hρ0 : 0 ≤ ∏ n : Fin 3, (Ce * ![ρ₁, ρ₂, ρ₃] n ^ d) :=
            Finset.prod_nonneg fun n _ => mul_nonneg hCe (by fin_cases n <;> simp <;> positivity)
          rw [hKcd, ← ENNReal.ofReal_mul hCg0, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons]
          ring
  · -- good event: the tree end estimate with root weight `wr · Aw(x[a ↦ ·])`
    have hmarg : (∫⋯∫⁻_(insert a ({c₁, c₂, c₃} : Finset (Fin N))), F ∂(fun _ : Fin N => densAt f t)) x =
        (∫⋯∫⁻_(insert a ({c₁, c₂, c₃} : Finset (Fin N))), (fun Y : Config d N =>
          (wr (Y a) * Aw (Function.update x a (Y a))) * ((∏ n : Fin 3, gv n (Y (![c₁, c₂, c₃] n))) *
            ∏ n : Fin 3, (closedBall (0 : Pos d) (![ρ₁, ρ₂, ρ₃] n)).indicator 1
              (hitDiff K χ r₀ M δ H (alpha d e) f Zf (![src₁, (∅ : Finset (Fin N)), src₃] n)
                (![Sum.inr (Sum.inl ζ), Sum.inl (), Sum.inr (Sum.inl ζ)] n) Y (![c₁, c₂, c₃] n)
                (![a, p₂, c₂] n) t (![u₁, u₂, u₃] n))))
          ∂(fun _ => (volume : Measure (Phase d)))) x := by
      unfold densAt
      rw [lmarginal_withDensity _ hfm _ hFm]
      refine lmarginal_congr_off _ _ x fun Y hY => ?_
      have hA : Aw Y = Aw (Function.update x a (Y a)) := by
        simp only [hAwd]
        congr 2
        refine Afield_congr K χ r₀ M δ H (alpha d e) f Zf (by simp) (fun k hk hka hkc => ?_) t Achoice
        have hkS : k ∉ insert a ({c₁, c₂, c₃} : Finset (Fin N)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hka, hkc, fun h => h2I (h ▸ hk), fun h => h3I (h ▸ hk)⟩
        rw [hY k hkS, Function.update_of_ne hka]
      rw [Finset.prod_insert haS, Finset.prod_insert h1S, Finset.prod_insert h2S, Finset.prod_singleton]
      simp only [hFd, hwr, hA, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, hgvd, hE₁d, hE₂d, hE₃d]
      rw [ENNReal.ofReal_mul (pow_nonneg (hσ0 _) _)]
      ring
    rw [hmarg]
    have hφm : Measurable fun z => wr z * Aw (Function.update x a z) :=
      hwrm.mul (hAm.comp (measurable_update'.comp (measurable_const.prodMk measurable_id)))
    have h := hend N hN₁ H M hR t ht ext x hx 3 le_rfl a ![c₁, c₂, c₃] ![a, p₂, c₂]
      ![Sum.inr (Sum.inl ζ), Sum.inl (), Sum.inr (Sum.inl ζ)] ![src₁, (∅ : Finset (Fin N)), src₃] ![u₁, u₂, u₃]
      ![ρ₁, ρ₂, ρ₃] hinj hca hdesc haE hcE
      (fun n => by
        fin_cases n
        · exact hs1
        · simp
        · exact hs3)
      (fun n => by
        fin_cases n
        · exact ⟨hρ₁, hρ₁3⟩
        · exact ⟨hρ₂, hρ₂3⟩
        · exact ⟨hρ₃, hρ₃3⟩)
      (fun n hn => by
        fin_cases n
        · simp at hn
        · exact hu₂
        · simp at hn)
      (fun n ζ' hn => by
        fin_cases n
        · have he : ζ = ζ' := Sum.inl.inj (Sum.inr.inj hn)
          subst ζ'
          exact ⟨hζ, hwinI _ hu₁, show t - u₁ ≤ τ₀ by linarith [(le_max_left (t - τ₀) 0).trans hu₁.1]⟩
        · simp at hn
        · have he : ζ = ζ' := Sum.inl.inj (Sum.inr.inj hn)
          subst ζ'
          exact ⟨hζ, hwinI _ hu₃, show t - u₃ ≤ τ₀ by linarith [(le_max_left (t - τ₀) 0).trans hu₃.1]⟩)
      (fun n hn => by fin_cases n <;> simp at hn)
      (Or.inr (fun n => by fin_cases n <;> simp))
      (fun z => wr z * Aw (Function.update x a z)) gv Cg hCg0 hφm
      (fun n => by
        fin_cases n
        · exact hgm kc
        · exact hfm
        · exact hfm)
      (fun n z => by
        fin_cases n
        · exact hg kc hkc z
        · exact hfω z
        · exact hfω z)
      (fun n => by
        fin_cases n
        · exact hE₁
        · exact hE₂
        · exact hE₃)
    rw [himg] at h
    exact h.trans (le_of_eq (by rw [hKcd]))
  · -- the bad part: sup bounds
    refine (lmarginal_mono (fun Y => ?_) x).trans (le_of_eq (lmarginal_const_prob _ _ _ x))
    simp only [hFd, hAwd]
    have hAb0 : 0 ≤ Ab := (norm_nonneg _).trans (hAb Y a c₁)
    have hAY : ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Y a c₁ t Achoice‖ₑ ^ 2 ≤ ENNReal.ofReal (Ab ^ 2) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hAb Y a c₁) 2)
    have hσk : σ (Y a) ^ ka * σ (Y c₁) ^ kc ≤ b⁻¹ ^ (ka + kc) := by
      rw [pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (hσ0 _) (hσb _) _) (pow_le_pow_left₀ (hσ0 _) (hσb _) _)
        (pow_nonneg (hσ0 _) _) (pow_nonneg (inv_nonneg.2 hb.le) _)
    calc ENNReal.ofReal (σ (Y a) ^ ka * σ (Y c₁) ^ kc) *
          (‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Y a c₁ t Achoice‖ₑ ^ 2 * (E₁ Y * E₂ Y * E₃ Y))
        ≤ ENNReal.ofReal (b⁻¹ ^ (ka + kc)) * (ENNReal.ofReal (Ab ^ 2) * (1 * 1 * 1)) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hσk) (mul_le_mul' hAY
            (mul_le_mul' (mul_le_mul' (indicator_one_le _ _) (indicator_one_le _ _)) (indicator_one_le _ _)))
      _ = ENNReal.ofReal (b⁻¹ ^ (ka + kc) * Ab ^ 2) := by
          rw [mul_one, mul_one, mul_one, ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.2 hb.le) _)]
  · -- `Zdel` is transparent for `A`
    simp only [hAwd]
    congr 2
    refine Afield_congr K χ r₀ M δ H (alpha d e) f Zf (by simp) (fun k hk hka hkc => ?_) t Achoice
    rw [Function.update_of_ne hka, Function.update_of_ne hka, zdMap_of_notMem (hI₂D k hk)]
  · -- Hilbert bound for `A` in the root variable
    exact hhil N hN₂ H M hR t ht I₂ Achoice a c₁ haI h1I y

#print axioms root_weight_zd_bound
#print axioms q_path3_pi_zd

end Regular

end KineticRiesz.Impl.LaneC.PropGradientAux
