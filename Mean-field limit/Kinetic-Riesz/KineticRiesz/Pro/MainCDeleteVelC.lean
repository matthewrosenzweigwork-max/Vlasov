module
public import KineticRiesz.Impl.LaneC.PropGradientRemoveC
public import KineticRiesz.Impl.LaneC.PropGradientRemoveD
public import KineticRiesz.Impl.LaneC.PropGradientRemoveSum
public import KineticRiesz.Pro.GradSixTree
public import KineticRiesz.Impl.LaneC.PropGradientInterPair2

/-! Adapted from the position estimates in PropGradientRemoveC (author B).
The first and last edges use the velocity shift with ζ=1, with the middle
unshifted edge on the force interval. The first or last hit may be at t.
This implements the source-removal step at manuscript lines 3028–3045. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneC.PropGradientAux
open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneM.Grad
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
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **Velocity-shifted version of G6e-5 (two components, `Zdel` form, integrated).** `ext ∩ del = ∅`, all four labels outside `ext` and `del`. -/
theorem mid_disj_pi_zd (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ del : Finset (Fin N), (∀ k ∈ ext, k ∉ del) → ∀ Zfix : Config d N,
      ∀ a₁ a₂ c₁ c₂ : Fin N, a₂ ≠ a₁ → c₁ ≠ a₁ → c₁ ≠ a₂ → c₂ ≠ a₁ → c₂ ≠ a₂ → c₂ ≠ c₁ →
      a₁ ∉ ext → a₂ ∉ ext → c₁ ∉ ext → c₂ ∉ ext → a₁ ∉ del → a₂ ∉ del → c₁ ∉ del → c₂ ∉ del →
      ∀ src₁ src₂ : Finset (Fin N), (src₁ \ ext).card ≤ 10 → (src₂ \ ext).card ≤ 10 →
      ∀ ρ₁ ρ₂ : ℝ, 0 < ρ₁ → ρ₁ ≤ 3 → 0 < ρ₂ → ρ₂ ≤ 3 →
      ∀ u₁ ∈ Icc (max (t - τ) 0) t, ∀ u₂ ∈ Icc (max (t - τ) 0) t,
      ∫⁻ Y, ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (zdMap del Zfix Y a₁) ^ 2) *
            ((closedBall (0 : Pos d) ρ₁).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src₁ (Sum.inr (Sum.inl (1:ℝ))) (zdMap del Zfix Y) c₁ a₁ t u₁) *
              (closedBall (0 : Pos d) ρ₂).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src₂ (Sum.inr (Sum.inl (1:ℝ))) (zdMap del Zfix Y) c₂ a₂ t u₂))
          ∂densAtN f t N ≤
        ENNReal.ofReal (C * (ρ₁ ^ d * ρ₂ ^ d)) +
          ENNReal.ofReal (b⁻¹ ^ 2) * densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨τ,hτ,htree₀⟩ := tree_end2_u hd35 K s hs hK2 CK hKb hr w f₀ hw hf₀ T hT f Φ hsol Zf hZ χ hχ
  obtain ⟨Ct,hCt,N₀,htree⟩ := htree₀ r₀ hr₀
    hr₀d e κ K₀ hκ hαs δ hδ0 hδ1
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
  refine ⟨τ,hτ,Cg ^ 4 * Wm ^ 2 * Ct ^ 2, by positivity, N₀, fun N hN H M hR t ht b hb ext del hed Zfix a₁ a₂ c₁ c₂ h21
    h1a h12 h2a h22 h21' ha1E ha2E h1E h2E ha1D ha2D h1D h2D src₁ src₂ hs1 hs2 ρ₁ ρ₂ hρ₁ hρ₁3 hρ₂ hρ₂3 u₁ hu₁ u₂ hu₂
    => ?_⟩
  have := isProbabilityMeasure_densAt hf₀ hsol ht
  set E₁ : Config d N → ℝ≥0∞ := fun Y => (closedBall (0 : Pos d) ρ₁).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src₁ (Sum.inr (Sum.inl (1:ℝ))) Y c₁ a₁ t u₁) with hE₁d
  set E₂ : Config d N → ℝ≥0∞ := fun Y => (closedBall (0 : Pos d) ρ₂).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src₂ (Sum.inr (Sum.inl (1:ℝ))) Y c₂ a₂ t u₂) with hE₂d
  have hE₁ : Measurable E₁ := measurable_hitVel hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ (KineticRiesz.Impl.LaneC.PropGradientAux.shiftRegime_H_pos hR)
    (alpha d e) ρ₁ src₁ c₁ a₁ 1 ht u₁
  have hE₂ : Measurable E₂ := measurable_hitVel hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ (shiftRegime_M_pos hR) δ (KineticRiesz.Impl.LaneC.PropGradientAux.shiftRegime_H_pos hR)
    (alpha d e) ρ₂ src₂ c₂ a₂ 1 ht u₂
  have hfc : Continuous (f t) := (hsol.regular t ht).1.continuous
  have hfm : Measurable fun z => ENNReal.ofReal (f t z) := ENNReal.measurable_ofReal.comp hfc.measurable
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
  set φ₁ : Phase d → ℝ≥0∞ := fun z => ENNReal.ofReal (f t z * σ z ^ 2) with hφ₁d
  set φ₂ : Phase d → ℝ≥0∞ := fun z => ENNReal.ofReal (f t z) with hφ₂d
  have hφ₁m : Measurable φ₁ := ENNReal.measurable_ofReal.comp (hfc.measurable.mul (hσm.pow_const 2))
  have hfω : ∀ z, ENNReal.ofReal (f t z) ≤ ENNReal.ofReal Cg * ENNReal.ofReal (shearWeight w t z) := by
    intro z
    rw [← ENNReal.ofReal_mul hCg0]
    exact ENNReal.ofReal_le_ofReal (by simpa using hCg t ht b hb 0 (by norm_num) z)
  have hωint : ∫⁻ y, ENNReal.ofReal (shearWeight w t y) = ENNReal.ofReal Wm := by
    rw [lintegral_shearWeight_eq hw t, hWm, ENNReal.ofReal_toReal hwint]
  have hint1 : ∫⁻ y, φ₁ y ≤ ENNReal.ofReal Cg * ENNReal.ofReal Wm := by
    calc ∫⁻ y, φ₁ y ≤ ∫⁻ y, ENNReal.ofReal Cg * ENNReal.ofReal (shearWeight w t y) :=
          lintegral_mono fun y => by
            rw [← ENNReal.ofReal_mul hCg0]
            exact ENNReal.ofReal_le_ofReal (hCg t ht b hb 2 le_rfl y)
      _ = ENNReal.ofReal Cg * ∫⁻ y, ENNReal.ofReal (shearWeight w t y) := lintegral_const_mul _ hωm
      _ = ENNReal.ofReal Cg * ENNReal.ofReal Wm := by rw [hωint]
  have hint2 : ∫⁻ y, φ₂ y ≤ ENNReal.ofReal Cg * ENNReal.ofReal Wm := by
    calc ∫⁻ y, φ₂ y ≤ ∫⁻ y, ENNReal.ofReal Cg * ENNReal.ofReal (shearWeight w t y) :=
          lintegral_mono fun y => hfω y
      _ = ENNReal.ofReal Cg * ∫⁻ y, ENNReal.ofReal (shearWeight w t y) := lintegral_const_mul _ hωm
      _ = ENNReal.ofReal Cg * ENNReal.ofReal Wm := by rw [hωint]
  set F : Config d N → ℝ≥0∞ := fun Y => ENNReal.ofReal (σ (Y a₁) ^ 2) * (E₁ Y * E₂ Y) with hFd
  have hFm : Measurable F :=
    (ENNReal.measurable_ofReal.comp ((hσm.comp (measurable_pi_apply a₁)).pow_const 2)).mul (hE₁.mul hE₂)
  have : SigmaFinite ((volume : Measure (Phase d)).withDensity fun z => ENNReal.ofReal (f t z)) := by
    change SigmaFinite (densAt f t); infer_instance
  show ∫⁻ Y, F (zdMap del Zfix Y) ∂Measure.pi (fun _ : Fin N => densAt f t) ≤ _
  have hSd : ∀ k ∈ insert a₁ (insert a₂ ({c₁, c₂} : Finset (Fin N))), k ∉ del := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> assumption
  refine lintegral_pi_zd_le_good_split (fun _ => densAt f t) (insert a₁ (insert a₂ {c₁, c₂})) del Zfix hFm hSd
    (GoodEvent 1 e r₀ δ H M Zf t ext) (fun x hx => (goodEvent_zdMap hed Zfix x).2 hx) _ _ (fun x hx => ?_)
    (fun x => ?_)
  · have ha1S : a₁ ∉ insert a₂ ({c₁, c₂} : Finset (Fin N)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm h21, Ne.symm h1a, Ne.symm h2a⟩
    have ha2S : a₂ ∉ ({c₁, c₂} : Finset (Fin N)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm h12, Ne.symm h22⟩
    have h1S : c₁ ∉ ({c₂} : Finset (Fin N)) := by simpa using h21'.symm
    have hinj : Function.Injective ![c₁, c₂] := vec2_injective h21'.symm
    have hdesc : ∀ n : Fin 2, ![a₁, a₂] n = a₁ ∨ ![a₁, a₂] n = a₂ ∨
        ∃ n' < n, ![c₁, c₂] n' = ![a₁, a₂] n := by
      intro n
      fin_cases n
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    have hca1 : ∀ n : Fin 2, ![c₁, c₂] n ≠ a₁ := by
      intro n; fin_cases n
      · exact h1a
      · exact h2a
    have hca2 : ∀ n : Fin 2, ![c₁, c₂] n ≠ a₂ := by
      intro n; fin_cases n
      · exact h12
      · exact h22
    have hcE : ∀ n : Fin 2, ![c₁, c₂] n ∉ ext := by
      intro n; fin_cases n
      · exact h1E
      · exact h2E
    have himg : Finset.univ.image ![c₁, c₂] = {c₁, c₂} := by
      ext k
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨n, rfl⟩
        fin_cases n <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    have h := htree N hN H M hR t ht ext x hx 2 le_rfl a₁ a₂ ![c₁, c₂] ![a₁, a₂]
      ![Sum.inr (Sum.inl (1:ℝ)), Sum.inr (Sum.inl (1:ℝ))] ![src₁, src₂] ![u₁, u₂] ![ρ₁, ρ₂]
      (Ne.symm h21) hinj hca1 hca2 hdesc ha1E ha2E hcE
      (fun n => by
        fin_cases n
        · exact hs1
        · exact hs2)
      (fun n => by
        fin_cases n
        · exact ⟨hρ₁, hρ₁3⟩
        · exact ⟨hρ₂, hρ₂3⟩)
      (fun n hn => by fin_cases n <;> simp at hn)
      (fun n ζ hn => by
        fin_cases n
        · simp at hn; subst ζ; exact ⟨⟨by norm_num,le_rfl⟩,vel_window hu₁⟩
        · simp at hn; subst ζ; exact ⟨⟨by norm_num,le_rfl⟩,vel_window hu₂⟩)
      (fun n hn => by fin_cases n <;> simp at hn)
      (Or.inr fun n => by fin_cases n <;> simp)
      φ₁ φ₂ (fun _ z => ENNReal.ofReal (f t z)) Cg hCg0 hφ₁m hfm (fun _ => hfm) (fun _ z => hfω z)
      (fun n => by
        fin_cases n
        · exact hE₁
        · exact hE₂)
    rw [himg] at h
    unfold densAt
    rw [lmarginal_withDensity _ hfm _ hFm]
    refine le_trans (le_of_eq ?_) (h.trans ?_)
    · congr 1
      funext Y
      rw [Finset.prod_insert ha1S, Finset.prod_insert ha2S, Finset.prod_insert h1S, Finset.prod_singleton]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hFd, hσd,
        hφ₁d, hφ₂d, hE₁d, hE₂d]
      rw [ENNReal.ofReal_mul' (sq_nonneg _)]
      ring
    · have e1 : ENNReal.ofReal Cg * ENNReal.ofReal Wm = ENNReal.ofReal (Cg * Wm) := (ENNReal.ofReal_mul hCg0).symm
      calc (∫⁻ z, φ₁ z) * ((∫⁻ z, φ₂ z) * ENNReal.ofReal (Cg ^ 2 * ∏ n : Fin 2, (Ct * ![ρ₁, ρ₂] n ^ d)))
          ≤ (ENNReal.ofReal Cg * ENNReal.ofReal Wm) * ((ENNReal.ofReal Cg * ENNReal.ofReal Wm) *
              ENNReal.ofReal (Cg ^ 2 * ∏ n : Fin 2, (Ct * ![ρ₁, ρ₂] n ^ d))) :=
            mul_le_mul' hint1 (mul_le_mul' hint2 le_rfl)
        _ = ENNReal.ofReal (Cg ^ 4 * Wm ^ 2 * Ct ^ 2 * (ρ₁ ^ d * ρ₂ ^ d)) := by
            rw [e1, ← ENNReal.ofReal_mul (mul_nonneg hCg0 hWm0), ← ENNReal.ofReal_mul (mul_nonneg hCg0 hWm0)]
            congr 1
            simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
            ring
  · refine (lmarginal_mono (fun Y => ?_) x).trans (le_of_eq (lmarginal_const_prob _ _ _ x))
    simp only [hFd]
    calc ENNReal.ofReal (σ (Y a₁) ^ 2) * (E₁ Y * E₂ Y) ≤ ENNReal.ofReal (b⁻¹ ^ 2) * (1 * 1) := by
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hσ0 _) (hσb _) 2))
            (mul_le_mul' (indicator_one_le _ _) (indicator_one_le _ _))
      _ = ENNReal.ofReal (b⁻¹ ^ 2) := by rw [mul_one, mul_one]

end Regular

#print axioms mid_disj_pi_zd
end KineticRiesz.Pro.MainC
