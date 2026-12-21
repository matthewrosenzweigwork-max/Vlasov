module

public import KineticRiesz.Impl.LaneA.LocalUniqInner

/-!
# A, L8 (lem:local uniqueness): the short-interval contraction

On `[c, t']` with `t' - c ≤ h`, `f_c = f'_c` and `|ρ_u - ρ'_u| ≤ P ⟨x⟩^{-(d+1)}` imply the same bound
with `P / 2` (density Duhamel + `inner_bound` + `∫_c^t (1 + (t-u)^{-σ}) du ≤ h + h^{1-σ}/(1-σ)`).
-/

set_option autoImplicit false

public section

namespace KineticRiesz.LaneA.LocalUniq

open Set MeasureTheory Filter Topology
open scoped ContDiff
open KineticRiesz KineticRiesz.LaneA.LocalFlow

variable {d : ℕ}

/-- The density Duhamel identity with the `v`-integral inside. -/
theorem duhamel_density {κ a b BF Kdec : ℝ} (hab : a < b) {f f' : ℝ → Phase d → ℝ}
    {F F' : ℝ → Pos d → Pos d} {Y Yi : ℝ → Phase d → Phase d} {Dp : ℝ → Phase d → Phase d →L[ℝ] ℝ}
    (hsm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry f) (Icc a b ×ˢ univ))
    (hsm' : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry f') (Icc a b ×ˢ univ))
    (heq : ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => f u z)
      (-(fderiv ℝ (f t) z (z.2, κ • F t z.1))) (Icc a b) t)
    (heq' : ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => f' u z)
      (-(fderiv ℝ (f' t) z (z.2, κ • F' t z.1))) (Icc a b) t)
    (hF : IsJC F) (hF' : Continuous (fun p : ℝ × Pos d => F' p.1 p.2))
    (hB0 : ∀ σ x, ‖F σ x‖ ≤ BF) (hB0' : ∀ σ x, ‖F' σ x‖ ≤ BF)
    (hYJ : IsJC Y) (hYi : ∀ t, ContDiff ℝ ∞ (Yi t))
    (hYeq : ∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, (((Y u z).2, κ • F u (Y u z).1) : Phase d))
    (hinv : ∀ t z, Y t (Yi t z) = z)
    (hDpc : Continuous (fun p : ℝ × Phase d => Dp p.1 p.2))
    (hDp : ∀ u ∈ Icc a b, fderiv ℝ (f' u) = Dp u)
    (hKdec : ∀ u ∈ Icc a b, ∀ z, ∀ j ≤ 2,
      ‖iteratedFDeriv ℝ j (f' u) z‖ ≤ Kdec * ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹) (hK0 : 0 ≤ Kdec)
    (hdi : ∀ t ∈ Icc a b, ∀ x, Integrable (fun v => f t (x, v)))
    (hdi' : ∀ t ∈ Icc a b, ∀ x, Integrable (fun v => f' t (x, v)))
    {c t : ℝ} (hc : c ∈ Icc a b) (ht : t ∈ Icc a b) (hct : c ≤ t) (h1 : t - c ≤ 1)
    (hfc : f c = f' c) (x : Pos d) :
    spatialDensity (f t) x - spatialDensity (f' t) x = -∫ u in c..t, ∫ v,
      Dp u (Y u (Yi t (x, v))) (0, κ • (F u (Y u (Yi t (x, v))).1 - F' u (Y u (Yi t (x, v))).1)) := by
  have hFc := hF.continuous
  have hYc := hYJ.continuous
  have hcY : ∀ w, Continuous (fun u => Y u w) := fun w => hYc.comp (continuous_id.prodMk continuous_const)
  have hYd : ∀ w u, HasDerivAt (fun u => Y u w) (((Y u w).2, κ • F u (Y u w).1) : Phase d) u :=
    fun w u => by
      have h := ((kin_cont (κ := κ) hFc hYc w).integral_hasStrictDerivAt 0 u).hasDerivAt.const_add w
      have e : (fun u => Y u w) = fun u => w + ∫ r in (0 : ℝ)..u,
          (((Y r w).2, κ • F r (Y r w).1) : Phase d) := funext fun u => hYeq u w
      rw [e]; exact h
  set Φ : ℝ → Phase d → ℝ := fun u z => Dp u z (0, κ • (F u z.1 - F' u z.1)) with hΦdef
  have hΦc : Continuous (fun p : ℝ × Phase d => Φ p.1 p.2) := by
    have h2 : Continuous (fun p : ℝ × Phase d => (((0 : Pos d), κ • (F p.1 p.2.1 - F' p.1 p.2.1)) :
        Phase d)) :=
      continuous_const.prodMk (((hFc.comp (continuous_fst.prodMk (continuous_fst.comp
        continuous_snd))).sub (hF'.comp (continuous_fst.prodMk (continuous_fst.comp
        continuous_snd)))).const_smul κ)
    exact hDpc.clm_apply h2
  have hΦ : ∀ u ∈ Icc a b, ∀ z, fderiv ℝ (f' u) z ((z.2, κ • F u z.1) - (z.2, κ • F' u z.1)) =
      Φ u z := fun u hu z => by
    rw [hDp u hu]
    congr 1
    ext <;> simp [smul_sub]
  have hpt : ∀ v, f t (x, v) - f' t (x, v) = -∫ u in c..t, Φ u (Y u (Yi t (x, v))) := fun v => by
    have := duhamel_point hab hsm hsm' heq heq' (Y := Y) hYd (Φ := Φ) hΦ
      (fun w => hΦc.comp (continuous_id.prodMk (hcY w))) hc ht hct hfc (Yi t (x, v))
    rwa [hinv] at this
  have hφc : Continuous (Function.uncurry (fun u v => Φ u (Y u (Yi t (x, v))))) := by
    have hψ : Continuous (fun v : Pos d => Yi t (x, v)) :=
      (hYi t).continuous.comp (continuous_const.prodMk continuous_id)
    exact hΦc.comp (continuous_fst.prodMk (hYc.comp (continuous_fst.prodMk (hψ.comp continuous_snd))))
  refine density_fubini hct x (hdi t ht x) (hdi' t ht x) hpt hφc
    (Kφ := Kdec * (2 * (1 + |κ| * BF)) ^ (2 * (d + 1)) * (|κ| * (2 * BF))) fun u hu v => ?_
  have huI : u ∈ Icc a b := ⟨hc.1.trans hu.1, hu.2.trans ht.2⟩
  have hcg := cg_bound hFc hYc hYeq hinv hB0 (hKdec u huI) hK0 hu.2 (by linarith [hu.1]) x v 1
    (by norm_num)
  rw [norm_iteratedFDeriv_one, hDp u huI] at hcg
  have hW : 0 ≤ Kdec * (2 * (1 + |κ| * BF)) ^ (2 * (d + 1)) := by
    have : 0 ≤ BF := (norm_nonneg _).trans (hB0 0 0)
    positivity
  have hpair : ‖(((0 : Pos d), κ • (F u (Y u (Yi t (x, v))).1 - F' u (Y u (Yi t (x, v))).1)) :
      Phase d)‖ ≤ |κ| * (2 * BF) := by
    have hBF : 0 ≤ BF := (norm_nonneg _).trans (hB0 0 0)
    refine norm_prod_le_iff.2 ⟨by simp; positivity, ?_⟩
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (abs_nonneg _)
    linarith [hB0 u (Y u (Yi t (x, v))).1, hB0' u (Y u (Yi t (x, v))).1]
  rw [← Real.norm_eq_abs]
  refine ((Dp u _).le_opNorm _).trans ?_
  calc ‖Dp u (Y u (Yi t (x, v)))‖ * ‖(((0 : Pos d), κ • (F u (Y u (Yi t (x, v))).1 -
        F' u (Y u (Yi t (x, v))).1)) : Phase d)‖
      ≤ (Kdec * (2 * (1 + |κ| * BF)) ^ (2 * (d + 1)) * (1 + ‖x‖) ^ (-((d : ℝ) + 1)) *
          (1 + ‖v‖) ^ (-((d : ℝ) + 1))) * (|κ| * (2 * BF)) :=
        mul_le_mul hcg hpair (norm_nonneg _) (le_trans (norm_nonneg _) hcg)
    _ ≤ (Kdec * (2 * (1 + |κ| * BF)) ^ (2 * (d + 1)) * 1 *
          (1 + ‖v‖) ^ (-((d : ℝ) + 1))) * (|κ| * (2 * BF)) := by
        have : 0 ≤ BF := (norm_nonneg _).trans (hB0 0 0)
        gcongr
        exact vweight_le_one x
    _ = _ := by ring


/-- The contraction on a short interval. -/
theorem contract {s κ σ a b BF C Kdec C3 h : ℝ} (hab : a < b) {f f' : ℝ → Phase d → ℝ}
    {F F' : ℝ → Pos d → Pos d} {Y Yi : ℝ → Phase d → Phase d} {Dp : ℝ → Phase d → Phase d →L[ℝ] ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hC30 : 0 ≤ C3)
    (hC3 : ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      ∀ (w amp : Pos d → Pos d), ContDiff ℝ 2 w → ContDiff ℝ 1 amp →
        (∀ v, ‖fderiv ℝ w v + τ • ContinuousLinearMap.id ℝ (Pos d)‖ ≤ τ / 2) →
        (∀ v, ‖iteratedFDeriv ℝ 2 w v‖ ≤ (2 * (|κ| * BF) * C ^ 4) * τ) →
        ∀ Mamp : ℝ, (∀ v, ‖amp v‖ + ‖fderiv ℝ amp v‖ ≤ Mamp * (1 + ‖v‖) ^ (-((d : ℝ) + 1))) →
        ∀ (ρ : Pos d → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ →
          (∀ k L : ℕ, ∃ C' : ℝ, ∀ x, ‖x‖ ^ L * ‖iteratedFDeriv ℝ k ρ x‖ ≤ C') →
          ∀ B : ℝ, (∀ x, |ρ x| ≤ B) → ∫ x, |ρ x| ≤ B →
            |∫ v, inner ℝ (amp v) (-∫ y, rieszPotential s y • gradient ρ (w v - y))| ≤
              C3 * (1 + τ ^ (-σ)) * Mamp * B)
    (hsm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry f) (Icc a b ×ˢ univ))
    (hsm' : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry f') (Icc a b ×ˢ univ))
    (heq : ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => f u z)
      (-(fderiv ℝ (f t) z (z.2, κ • F t z.1))) (Icc a b) t)
    (heq' : ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => f' u z)
      (-(fderiv ℝ (f' t) z (z.2, κ • F' t z.1))) (Icc a b) t)
    (hF : IsJC F) (hF' : Continuous (fun p : ℝ × Pos d => F' p.1 p.2))
    (hFeq : ∀ u ∈ Icc a b, F u = rieszFieldSmooth s (f u))
    (hF'eq : ∀ u ∈ Icc a b, F' u = rieszFieldSmooth s (f' u))
    (hFb : ∀ σ x, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (F σ) x‖ ≤ BF) (hB0' : ∀ σ x, ‖F' σ x‖ ≤ BF)
    (hYJ : IsJC Y) (hYi : ∀ t, ContDiff ℝ ∞ (Yi t))
    (hYeq : ∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, (((Y u z).2, κ • F u (Y u z).1) : Phase d))
    (hinv : ∀ t z, Y t (Yi t z) = z) (hC : 1 ≤ C)
    (hYb : ∀ σ ∈ Icc a b, ∀ z, ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j (Y σ) z‖ ≤ C)
    (hYib : ∀ σ ∈ Icc a b, ∀ z, ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j (Yi σ) z‖ ≤ C)
    (hDpc : Continuous (fun p : ℝ × Phase d => Dp p.1 p.2))
    (hDp : ∀ u ∈ Icc a b, fderiv ℝ (f' u) = Dp u)
    (hf's : ∀ u ∈ Icc a b, ContDiff ℝ ∞ (f' u))
    (hKdec : ∀ u ∈ Icc a b, ∀ z, ∀ j ≤ 2,
      ‖iteratedFDeriv ℝ j (f' u) z‖ ≤ Kdec * ((1 + ‖z‖) ^ (2 * (d + 1)))⁻¹) (hK0 : 0 ≤ Kdec)
    (hdi : ∀ t ∈ Icc a b, ∀ x, Integrable (fun v => f t (x, v)))
    (hdi' : ∀ t ∈ Icc a b, ∀ x, Integrable (fun v => f' t (x, v)))
    (hd1 : ∀ u ∈ Icc a b, Differentiable ℝ (spatialDensity (f u)))
    (hd2 : ∀ u ∈ Icc a b, Differentiable ℝ (spatialDensity (f' u)))
    (hi1 : ∀ u ∈ Icc a b, ∀ p,
      Integrable (fun y => rieszPotential s y • gradient (spatialDensity (f u)) (p - y)))
    (hi2 : ∀ u ∈ Icc a b, ∀ p,
      Integrable (fun y => rieszPotential s y • gradient (spatialDensity (f' u)) (p - y)))
    (hρs : ∀ u ∈ Icc a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y => spatialDensity (f u) y - spatialDensity (f' u) y))
    (hρd : ∀ u ∈ Icc a b, ∀ k L : ℕ, ∃ C' : ℝ, ∀ x, ‖x‖ ^ L *
      ‖iteratedFDeriv ℝ k (fun y => spatialDensity (f u) y - spatialDensity (f' u) y) x‖ ≤ C')
    (hh1 : h ≤ 1) (hhs : |κ| * BF * C ^ 3 * h ≤ 1 / 2)
    (hhA : |κ| * C3 * ‖(ContinuousLinearMap.compL ℝ (Pos d) (Phase d) ℝ).flip
            (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖ * Kdec *
          (2 * (1 + |κ| * BF)) ^ (2 * (d + 1)) * (1 + C * C) *
          (1 + ∫ y : Pos d, (1 + ‖y‖) ^ (-((d : ℝ) + 1))) *
          (h + h ^ (1 - σ) / (1 - σ)) ≤ 1 / 2)
    {c t' : ℝ} (hc : c ∈ Icc a b) (ht' : t' ∈ Icc a b) (hct' : c ≤ t') (hth : t' - c ≤ h)
    (hfc : f c = f' c) {P : ℝ} (hP : 0 ≤ P)
    (hS : ∀ u ∈ Icc c t', ∀ y, |spatialDensity (f u) y - spatialDensity (f' u) y| ≤
      P * (1 + ‖y‖) ^ (-((d : ℝ) + 1))) :
    ∀ t ∈ Icc c t', ∀ x, |spatialDensity (f t) x - spatialDensity (f' t) x| ≤
      P / 2 * (1 + ‖x‖) ^ (-((d : ℝ) + 1)) := by
  intro t ht x
  have hB0 : ∀ σ x, ‖F σ x‖ ≤ BF := fun σ x => by
    have := hFb σ x 0 (by norm_num); rwa [norm_iteratedFDeriv_zero] at this
  have htI : t ∈ Icc a b := ⟨hc.1.trans ht.1, ht.2.trans ht'.2⟩
  have htc : t - c ≤ h := by linarith [ht.2]
  rw [duhamel_density hab hsm hsm' heq heq' hF hF' hB0 hB0' hYJ hYi hYeq hinv hDpc hDp hKdec hK0
    hdi hdi' hc htI ht.1 (by linarith) hfc x, abs_neg]
  set Kω : ℝ := ∫ y : Pos d, (1 + ‖y‖) ^ (-((d : ℝ) + 1))
  set PL := ‖(ContinuousLinearMap.compL ℝ (Pos d) (Phase d) ℝ).flip
    (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖
  set W := (2 * (1 + |κ| * BF)) ^ (2 * (d + 1))
  set ωx := (1 + ‖x‖) ^ (-((d : ℝ) + 1))
  set K1 := |κ| * C3 * (PL * (Kdec * W * ωx) * (1 + C * C)) * (P * (1 + Kω))
  have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ t := by
    rw [ae_iff]; simp
  have hbd : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Ioc c t →
      ‖∫ v, Dp u (Y u (Yi t (x, v))) (0, κ • (F u (Y u (Yi t (x, v))).1 -
        F' u (Y u (Yi t (x, v))).1))‖ ≤ K1 * (1 + (t - u) ^ (-σ)) := by
    filter_upwards [hne] with u hu hmem
    have hut : u < t := lt_of_le_of_ne hmem.2 hu
    have huI : u ∈ Icc a b := ⟨hc.1.trans hmem.1.le, hmem.2.trans htI.2⟩
    have h1 : t - u ≤ 1 := by linarith [hmem.1]
    have hsm2 : |κ| * BF * C ^ 3 * (t - u) ≤ 1 / 2 := by
      have hBF : 0 ≤ BF := (norm_nonneg _).trans (hB0 0 0)
      have : |κ| * BF * C ^ 3 * (t - u) ≤ |κ| * BF * C ^ 3 * h :=
        mul_le_mul_of_nonneg_left (by linarith [hmem.1]) (by positivity)
      linarith
    have hib := inner_bound (s := s) (σ := σ) (C3 := C3) (P := P) (a := a) (b := b) hC3 hF (hFeq u huI)
      (hF'eq u huI) hFb hYJ hYi hYeq hinv hut h1 hC hsm2
      (fun σ' hσ' => hYb σ' ⟨huI.1.trans hσ'.1, hσ'.2.trans htI.2⟩) (hYib t htI)
      (hf's u huI) (hDp u huI) (hKdec u huI) hK0 (hd1 u huI) (hd2 u huI) (hi1 u huI) (hi2 u huI)
      (hρs u huI) (hρd u huI) hP (hS u ⟨hmem.1.le, hmem.2.trans ht.2⟩) x
    rw [Real.norm_eq_abs]
    refine hib.trans (le_of_eq ?_)
    simp only [K1, PL, W, ωx, Kω]
    ring
  have hint : IntervalIntegrable (fun u => K1 * (1 + (t - u) ^ (-σ))) volume c t :=
    (intervalIntegrable_sing hσ1).const_mul K1
  have hle := intervalIntegral.norm_integral_le_of_norm_le ht.1 hbd hint
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_sing hσ0 hσ1 ht.1] at hle
  refine hle.trans ?_
  have hJ : (t - c) + (t - c) ^ (1 - σ) / (1 - σ) ≤ h + h ^ (1 - σ) / (1 - σ) := by
    have : (t - c) ^ (1 - σ) ≤ h ^ (1 - σ) :=
      Real.rpow_le_rpow (by linarith [ht.1]) htc (by linarith)
    have h1σ : 0 < 1 - σ := by linarith
    have := div_le_div_of_nonneg_right this h1σ.le
    linarith
  have hBF : 0 ≤ BF := (norm_nonneg _).trans (hB0 0 0)
  have hK1 : 0 ≤ K1 := by
    have : 0 ≤ ωx := vweight_nonneg x
    have : 0 ≤ Kω := integral_nonneg fun y => vweight_nonneg y
    have : 0 ≤ PL := ContinuousLinearMap.opNorm_nonneg _
    positivity
  have e : K1 * (h + h ^ (1 - σ) / (1 - σ)) = (P * ωx) * (|κ| * C3 * PL * Kdec * W * (1 + C * C) *
      (1 + Kω) * (h + h ^ (1 - σ) / (1 - σ))) := by
    simp only [K1]; ring
  have hPω : 0 ≤ P * ωx := mul_nonneg hP (vweight_nonneg x)
  calc K1 * ((t - c) + (t - c) ^ (1 - σ) / (1 - σ)) ≤ K1 * (h + h ^ (1 - σ) / (1 - σ)) :=
        mul_le_mul_of_nonneg_left hJ hK1
    _ = (P * ωx) * (|κ| * C3 * PL * Kdec * W * (1 + C * C) *
      (1 + Kω) * (h + h ^ (1 - σ) / (1 - σ))) := e
    _ ≤ (P * ωx) * (1 / 2) := mul_le_mul_of_nonneg_left hhA hPω
    _ = P / 2 * ωx := by ring

end KineticRiesz.LaneA.LocalUniq
