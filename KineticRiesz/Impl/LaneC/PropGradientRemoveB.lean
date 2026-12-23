module

public import KineticRiesz.Impl.LaneC.PropGradientTreeEnd
public import KineticRiesz.Impl.LaneC.PropGradientInterEnd2
public import KineticRiesz.Impl.LaneC.PropGradientMarg
public import KineticRiesz.Impl.LaneM.Grad.ZfixGen

/-!
# prop:gradient, node G6e (part 3): the endpoint marginal of a three-edge path (position kinds)

Author B. The removal estimate integrates the product of a hit of `(i,j)` (shifted), a hit of `(k,l)` (shifted) and an
unshifted hit of `(x,y)`, `x ∈ {i,j}`, `y ∈ {k,l}` (the edge of eq:remove). With the score label as root this is a rooted
path on four labels. `path3_end` is the endpoint marginal on the exterior good event (from `tree_end`);
`rem_end` is its four orientations (`x ∈ {i,j}`, `y ∈ {k,l}`) in the labelling of `(i,j)`, `(k,l)`.
Source l.2563-2580: "the tree estimate of Section geometry ... bounded by `C r^{2d} L^d`".
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneM.Grad
open scoped ENNReal NNReal

variable {d : ℕ}

theorem vec2_injective {α : Type*} {x y : α} (hxy : x ≠ y) : Function.Injective ![x, y] := by
  intro m n hmn
  fin_cases m <;> fin_cases n <;> simp_all

theorem vec3_injective {α : Type*} {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Function.Injective ![x, y, z] := by
  intro m n hmn
  fin_cases m <;> fin_cases n <;> simp_all

section Regular

variable (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)

include hd hs hK2 hKb hr hw hsol hZ in
/-- Unshifted hit indicators are Borel in the configuration. -/
theorem measurable_hitInl (δ H α ρ : ℝ) {N : ℕ} (src : Finset (Fin N)) (i j : Fin N) (t v : ℝ) :
    Measurable fun Y : Config d N => (Metric.closedBall (0 : Pos d) ρ).indicator (1 : Pos d → ℝ≥0∞)
      (hitDiff K χ r₀ M δ H α f Zf src (Sum.inl ()) Y i j t v) := by
  obtain ⟨-, hfc, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hfl : ∀ m : Fin N, Continuous fun Y : Config d N => flowAt Zf v t (Y m) := fun m =>
    hfc.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_apply m)))
  have hc : Continuous fun Y : Config d N => (flowAt Zf v t (Y i)).1 - (flowAt Zf v t (Y j)).1 :=
    (hfl i).fst.sub (hfl j).fst
  exact (measurable_const.indicator Metric.isClosed_closedBall.measurableSet).comp hc.measurable

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G6e-3 (path of three edges, rooted at the score label).** `∫∫∫∫ f σ_t[b]²(a) f(c₁) f(c₂) f(c₃)
1{hit c₁a}(u₁) 1{unshifted hit c₂p₂}(u₂) 1{hit c₃c₂}(u₃) ≤ C ρ₁^d ρ₂^d ρ₃^d` on the exterior good event, uniformly in `b > 0`;
`p₂ ∈ {a, c₁}`, so the labels `a, c₁, c₂, c₃` form a path. -/
theorem path3_end (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ (ext : Finset (Fin N)) (x : Config d N),
      GoodEvent 1 e r₀ δ H M Zf t ext x →
      ∀ a c₁ c₂ c₃ p₂ : Fin N, c₁ ≠ a → c₂ ≠ a → c₃ ≠ a → c₂ ≠ c₁ → c₃ ≠ c₁ → c₃ ≠ c₂ →
      (p₂ = a ∨ p₂ = c₁) → a ∉ ext → c₁ ∉ ext → c₂ ∉ ext → c₃ ∉ ext →
      ∀ src₁ src₃ : Finset (Fin N), (src₁ \ ext).card ≤ 10 → (src₃ \ ext).card ≤ 10 →
      ∀ ρ₁ ρ₂ ρ₃ : ℝ, 0 < ρ₁ → ρ₁ ≤ 3 → 0 < ρ₂ → ρ₂ ≤ 3 → 0 < ρ₃ → ρ₃ ≤ 3 →
      ∀ u₁ ∈ Icc (max (t - H) 0) t, ∀ u₂ ∈ Icc (max (t - H) 0) t, ∀ u₃ ∈ Icc (max (t - H) 0) t,
      (∫⋯∫⁻_(insert a {c₁, c₂, c₃}), (fun Y : Config d N =>
          ENNReal.ofReal (f t (Y a) * KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Y a) ^ 2) *
            (ENNReal.ofReal (f t (Y c₁)) * ENNReal.ofReal (f t (Y c₂)) * ENNReal.ofReal (f t (Y c₃)) *
              ((closedBall (0 : Pos d) ρ₁).indicator 1
                  (hitDiff K χ r₀ M δ H (alpha d e) f Zf src₁ (Sum.inr (Sum.inr ())) Y c₁ a t u₁) *
                (closedBall (0 : Pos d) ρ₂).indicator 1
                  (hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) Y c₂ p₂ t u₂) *
                (closedBall (0 : Pos d) ρ₃).indicator 1
                  (hitDiff K χ r₀ M δ H (alpha d e) f Zf src₃ (Sum.inr (Sum.inr ())) Y c₃ c₂ t u₃))))
        ∂(fun _ => (volume : Measure (Phase d)))) x ≤
        ENNReal.ofReal (C * (ρ₁ ^ d * ρ₂ ^ d * ρ₃ ^ d)) := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨Ct, hCt, N₀, htree⟩ := tree_end hd35 K s hs hK2 CK hKb hr w f₀ hw hf₀ T hT f Φ hsol Zf hZ χ hχ r₀ hr₀ hr₀d
    e κ K₀ hκ hαs δ hδ0 hδ1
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
  refine ⟨Cg ^ 4 * Wm * Ct ^ 3, by positivity, N₀, fun N hN H M hR t ht b hb ext x hGx a c₁ c₂ c₃ p₂ h1a h2a h3a
    h21 h31 h32 hp2 haE h1E h2E h3E src₁ src₃ hs1 hs3 ρ₁ ρ₂ ρ₃ hρ₁ hρ₁3 hρ₂ hρ₂3 hρ₃ hρ₃3 u₁ hu₁ u₂ hu₂ u₃ hu₃
    => ?_⟩
  have hwin : ∀ v ∈ Icc (max (t - H) 0) t, v ∈ Icc (0 : ℝ) T := fun v hv =>
    ⟨(le_max_right _ _).trans hv.1, hv.2.trans ht.2⟩
  set E₁ : Config d N → ℝ≥0∞ := fun Y => (closedBall (0 : Pos d) ρ₁).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src₁ (Sum.inr (Sum.inr ())) Y c₁ a t u₁) with hE₁d
  set E₂ : Config d N → ℝ≥0∞ := fun Y => (closedBall (0 : Pos d) ρ₂).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) Y c₂ p₂ t u₂) with hE₂d
  set E₃ : Config d N → ℝ≥0∞ := fun Y => (closedBall (0 : Pos d) ρ₃).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src₃ (Sum.inr (Sum.inr ())) Y c₃ c₂ t u₃) with hE₃d
  have hE₁ : Measurable E₁ := measurable_hitPos hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ H
    (alpha d e) ρ₁ src₁ c₁ a ht (hwin u₁ hu₁)
  have hE₂ : Measurable E₂ := measurable_hitInl hd hs hK2 hKb hr hw hsol hZ δ H (alpha d e) ρ₂ ∅ c₂ p₂ t u₂
  have hE₃ : Measurable E₃ := measurable_hitPos hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ H
    (alpha d e) ρ₃ src₃ c₃ c₂ ht (hwin u₃ hu₃)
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
  have hφm : Measurable φ := ENNReal.measurable_ofReal.comp (hfc.measurable.mul (hσm.pow_const 2))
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
  -- the tree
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
  have h := htree N hN H M hR t ht ext x hGx 3 le_rfl a ![c₁, c₂, c₃] ![a, p₂, c₂]
    ![Sum.inr (Sum.inr ()), Sum.inl (), Sum.inr (Sum.inr ())] ![src₁, ∅, src₃] ![u₁, u₂, u₃] ![ρ₁, ρ₂, ρ₃]
    hinj hca hdesc haE hcE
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
    (fun n hn => by
      fin_cases n
      · exact hu₁
      · simp at hn
      · exact hu₃)
    (fun n ζ => by fin_cases n <;> simp)
    φ (fun _ z => ENNReal.ofReal (f t z)) Cg hCg0 hφm (fun _ => hfm) (fun _ z => hfω z)
    (fun n => by
      fin_cases n
      · exact hE₁
      · exact hE₂
      · exact hE₃)
  rw [himg] at h
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · congr 1
    funext Y
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hφd, hE₂d, hE₃d]
  · calc (∫⁻ y, φ y) * ENNReal.ofReal (Cg ^ 3 * ∏ n : Fin 3, (Ct * ![ρ₁, ρ₂, ρ₃] n ^ d))
        ≤ (ENNReal.ofReal Cg * ENNReal.ofReal Wm) *
            ENNReal.ofReal (Cg ^ 3 * ∏ n : Fin 3, (Ct * ![ρ₁, ρ₂, ρ₃] n ^ d)) := by gcongr
      _ = ENNReal.ofReal (Cg ^ 4 * Wm * Ct ^ 3 * (ρ₁ ^ d * ρ₂ ^ d * ρ₃ ^ d)) := by
          rw [← ENNReal.ofReal_mul hCg0, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons]
          ring

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G6e-4 (path of three edges, `Zdel` form, integrated).** Under `f_t^{⊗N}` composed with the `Zdel` substitution:
`E[σ_t(z_a)² 1{hit c₁a}(u₁) 1{unshifted hit c₂p₂}(u₂) 1{hit c₃c₂}(u₃)] ≤ C ρ₁^d ρ₂^d ρ₃^d + b⁻² P(¬ good(ext))`
(`ext ∩ del = ∅`, the four labels outside `ext` and `del`). -/
theorem path3_pi_zd (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ del : Finset (Fin N), (∀ k ∈ ext, k ∉ del) → ∀ Zfix : Config d N,
      ∀ a c₁ c₂ c₃ p₂ : Fin N, c₁ ≠ a → c₂ ≠ a → c₃ ≠ a → c₂ ≠ c₁ → c₃ ≠ c₁ → c₃ ≠ c₂ →
      (p₂ = a ∨ p₂ = c₁) → a ∉ ext → c₁ ∉ ext → c₂ ∉ ext → c₃ ∉ ext →
      a ∉ del → c₁ ∉ del → c₂ ∉ del → c₃ ∉ del →
      ∀ src₁ src₃ : Finset (Fin N), (src₁ \ ext).card ≤ 10 → (src₃ \ ext).card ≤ 10 →
      ∀ ρ₁ ρ₂ ρ₃ : ℝ, 0 < ρ₁ → ρ₁ ≤ 3 → 0 < ρ₂ → ρ₂ ≤ 3 → 0 < ρ₃ → ρ₃ ≤ 3 →
      ∀ u₁ ∈ Icc (max (t - H) 0) t, ∀ u₂ ∈ Icc (max (t - H) 0) t, ∀ u₃ ∈ Icc (max (t - H) 0) t,
      ∫⁻ Y, ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (zdMap del Zfix Y a) ^ 2) *
            ((closedBall (0 : Pos d) ρ₁).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src₁ (Sum.inr (Sum.inr ())) (zdMap del Zfix Y) c₁ a t u₁) *
              (closedBall (0 : Pos d) ρ₂).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) (zdMap del Zfix Y) c₂ p₂
                  t u₂) *
              (closedBall (0 : Pos d) ρ₃).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src₃ (Sum.inr (Sum.inr ())) (zdMap del Zfix Y) c₃ c₂ t u₃))
          ∂densAtN f t N ≤
        ENNReal.ofReal (C * (ρ₁ ^ d * ρ₂ ^ d * ρ₃ ^ d)) +
          ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} := by
  obtain ⟨C, hC0, N₀, hend⟩ := path3_end hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs ha₀ hT δ hδ0 hδ1
  refine ⟨C, hC0, N₀, fun N hN H M hR t ht b hb ext del hed Zfix a c₁ c₂ c₃ p₂ h1a h2a h3a h21 h31 h32 hp2 haE h1E
    h2E h3E haD h1D h2D h3D src₁ src₃ hs1 hs3 ρ₁ ρ₂ ρ₃ hρ₁ hρ₁3 hρ₂ hρ₂3 hρ₃ hρ₃3 u₁ hu₁ u₂ hu₂ u₃ hu₃ => ?_⟩
  have := isProbabilityMeasure_densAt hf₀ hsol ht
  have hwin : ∀ v ∈ Icc (max (t - H) 0) t, v ∈ Icc (0 : ℝ) T := fun v hv =>
    ⟨(le_max_right _ _).trans hv.1, hv.2.trans ht.2⟩
  set E₁ : Config d N → ℝ≥0∞ := fun Y => (closedBall (0 : Pos d) ρ₁).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src₁ (Sum.inr (Sum.inr ())) Y c₁ a t u₁) with hE₁d
  set E₂ : Config d N → ℝ≥0∞ := fun Y => (closedBall (0 : Pos d) ρ₂).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) Y c₂ p₂ t u₂) with hE₂d
  set E₃ : Config d N → ℝ≥0∞ := fun Y => (closedBall (0 : Pos d) ρ₃).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src₃ (Sum.inr (Sum.inr ())) Y c₃ c₂ t u₃) with hE₃d
  have hE₁ : Measurable E₁ := measurable_hitPos hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ H
    (alpha d e) ρ₁ src₁ c₁ a ht (hwin u₁ hu₁)
  have hE₂ : Measurable E₂ := measurable_hitInl hd hs hK2 hKb hr hw hsol hZ δ H (alpha d e) ρ₂ ∅ c₂ p₂ t u₂
  have hE₃ : Measurable E₃ := measurable_hitPos hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ H
    (alpha d e) ρ₃ src₃ c₃ c₂ ht (hwin u₃ hu₃)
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
  set F : Config d N → ℝ≥0∞ := fun Y => ENNReal.ofReal (σ (Y a) ^ 2) * (E₁ Y * E₂ Y * E₃ Y) with hFd
  have hFm : Measurable F :=
    (ENNReal.measurable_ofReal.comp ((hσm.comp (measurable_pi_apply a)).pow_const 2)).mul
      ((hE₁.mul hE₂).mul hE₃)
  have hfm : Measurable fun z => ENNReal.ofReal (f t z) :=
    ENNReal.measurable_ofReal.comp (hsol.regular t ht).1.continuous.measurable
  have : SigmaFinite ((volume : Measure (Phase d)).withDensity fun z => ENNReal.ofReal (f t z)) := by
    change SigmaFinite (densAt f t); infer_instance
  show ∫⁻ Y, F (zdMap del Zfix Y) ∂Measure.pi (fun _ : Fin N => densAt f t) ≤ _
  have hSd : ∀ k ∈ insert a ({c₁, c₂, c₃} : Finset (Fin N)), k ∉ del := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> assumption
  refine lintegral_pi_zd_le_good_split (fun _ => densAt f t) (insert a {c₁, c₂, c₃}) del Zfix hFm hSd
    (GoodEvent 1 e r₀ δ H M Zf t ext) (fun x hx => (goodEvent_zdMap hed Zfix x).2 hx) _ _ (fun x hx => ?_)
    (fun x => ?_)
  · have haS : a ∉ ({c₁, c₂, c₃} : Finset (Fin N)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm h1a, Ne.symm h2a, Ne.symm h3a⟩
    have h1S : c₁ ∉ ({c₂, c₃} : Finset (Fin N)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm h21, Ne.symm h31⟩
    have h2S : c₂ ∉ ({c₃} : Finset (Fin N)) := by simpa using h32.symm
    refine le_trans (le_of_eq ?_) (hend N hN H M hR t ht b hb ext x hx a c₁ c₂ c₃ p₂ h1a h2a h3a h21 h31 h32 hp2
      haE h1E h2E h3E src₁ src₃ hs1 hs3 ρ₁ ρ₂ ρ₃ hρ₁ hρ₁3 hρ₂ hρ₂3 hρ₃ hρ₃3 u₁ hu₁ u₂ hu₂ u₃ hu₃)
    unfold densAt
    rw [lmarginal_withDensity _ hfm _ hFm]
    congr 1
    funext Y
    rw [Finset.prod_insert haS, Finset.prod_insert h1S, Finset.prod_insert h2S, Finset.prod_singleton]
    simp only [hFd, hσd, hE₁d, hE₂d, hE₃d]
    rw [ENNReal.ofReal_mul' (sq_nonneg _)]
    ring
  · refine (lmarginal_mono (fun Y => ?_) x).trans (le_of_eq (lmarginal_const_prob _ _ _ x))
    simp only [hFd]
    calc ENNReal.ofReal (σ (Y a) ^ 2) * (E₁ Y * E₂ Y * E₃ Y) ≤ ENNReal.ofReal (b⁻¹ ^ 2) * (1 * 1 * 1) := by
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hσ0 _) (hσb _) 2))
            (mul_le_mul' (mul_le_mul' (indicator_one_le _ _) (indicator_one_le _ _)) (indicator_one_le _ _))
      _ = ENNReal.ofReal (b⁻¹ ^ 2) := by rw [mul_one, mul_one, mul_one]

end Regular

end KineticRiesz.Impl.LaneC.PropGradientAux
