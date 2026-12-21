module
public import KineticRiesz.Pro.MainCAllMom
public import KineticRiesz.Impl.LaneC.LemPairAssembly

/-! The speed cutoff is imposed also above c₀ for clipping. Adapt the
row estimates of MainCWindowRows and MainCMomentBounds, then the power
comparison of MainCMomentPower on the full interval ending at c₁. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}


open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneB.LemStats

open KineticRiesz.Impl.LaneA.ForceC1

attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos isAddHaarMeasure_volume_phase

variable {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

open KineticRiesz.Impl.LaneC.PairFlow
variable {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    {P : ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}

variable {e a' c₀ c₁ c₂ κ p ξ γ s h₀ : ℝ} {Cp : ℝ → ℝ}

theorem speed_neg (hN : 2 ≤ N) (hpow : FirstPowers d s e a' c₀ c₁ c₂ κ p ξ γ)
    (hr : 0 < r) (hr1 : r ≤ 1) (hNr : (N:ℝ)^(-c₁) ≤ r) :
    (N:ℝ)^(-(1/2:ℝ)) * (bb d e κ N r)⁻¹ * r^(xStar e + a'/2) ≤ r^(2*ξ) := by
  have hN1 : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0:ℝ) < N := by linarith
  obtain ⟨c,hc,rfl⟩ := scale_exponent hN1 hr hr1 hNr
  have h := (hpow.hbound c ⟨hc.1,hc.2⟩).2
  rw [bb_eq_rpow hN1.le,Real.rpow_neg hN0.le (zExpK _ _ _ _),inv_inv]
  simp only [← Real.rpow_mul hN0.le,← Real.rpow_add hN0]
  apply Real.rpow_le_rpow_of_exponent_le hN1.le
  unfold allmomPowP at h
  linarith [hpow.hγ]

theorem speed_costs (hN : 2 ≤ N) (hpow : FirstPowers d s e a' c₀ c₁ c₂ κ p ξ γ)
    (hh₀ : 0 < h₀) (hr : 0 < r) (hr1 : r ≤ 1) (hNr : (N:ℝ)^(-c₁) ≤ r) (C : ℝ) :
    let b := bb d e κ N r
    let l := lam d e κ N r
    let L := 4 * (|C| * r^xStar e * Real.sqrt (h₀ * r^a'))
    L ≤ rootCost C h₀ * r^(2*ξ) ∧
    (N:ℝ)^(-(1/2:ℝ)) * ((1+b⁻¹)*L) ≤ 2 * rootCost C h₀ * r^(2*ξ) ∧
    (N:ℝ)⁻¹ * (4 * (|C| * r^(1-alpha d e) / l)) ≤ (4 * |C|) * r^(2*ξ) := by
  intro b l L
  have hN1 : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0:ℝ) < N := by linarith
  have hroot := rootCost_nonneg (C := C) (h₀ := h₀)
  have hL : L = rootCost C h₀ * r^(xStar e+a'/2) := root_eq hh₀ hr
  have hL' : L ≤ rootCost C h₀ * r^(2*ξ) := hL.trans_le
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr1 hpow.hxξ.le) hroot)
  refine ⟨hL',?_,?_⟩
  · have hleft : (N:ℝ)^(-(1/2:ℝ)) * L ≤ rootCost C h₀ * r^(2*ξ) := by
      exact (mul_le_of_le_one_left (by rw [hL]; positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos hN1.le (by norm_num))).trans hL'
    have hright := mul_le_mul_of_nonneg_left (speed_neg hN hpow hr hr1 hNr) hroot
    unfold b
    rw [hL] at hleft ⊢
    linarith
  · have he : (N:ℝ)⁻¹ * (4 * (|C| * r^(1-alpha d e) / l)) = 4 * |C| * r^κ := by
      unfold l lam
      rw [Real.rpow_sub hr (1-alpha d e) κ]
      field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr1 hpow.hξκ)
      (by positivity)


theorem speed_moment_costs {l : ℝ} {Cp : ℝ → ℝ} {C₀ : ℝ}
    (hQ : WindowBounds K χ ψ f a T N e c₀ r R b l h C₀ Cp Q)
    (ht : t ∈ Icc (0:ℝ) T) [IsProbabilityMeasure (densMeas (f t))]
    (hU : LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ)
      (B K χ ψ f a r b l h true Q)) (ha : ∀ x, 0 ≤ a t x)
    (hB2 : eLpNorm (fun z => B K χ ψ f a r b l h true Q (t,z)) 2
      ((densAt f t).prod (densAt f t)) ≤ ENNReal.ofReal (C * r ^ xStar e * Real.sqrt h))
    (hrows : ∀ z : Phase d,
      let U := B K χ ψ f a r b l h true Q
      eLpNorm (fun y => U (t,z,y)) 2 (densAt f t) +
        eLpNorm (fun y => U (t,y,z)) 2 (densAt f t) ≤
        ENNReal.ofReal (C * (a t z + b)⁻¹ * r ^ xStar e * Real.sqrt h))
    (hsup : ∀ z, |B K χ ψ f a r b l h true Q (t,z)| ≤ C * r ^ (1 - alpha d e) / l) :
    let U := B K χ ψ f a r b l h true Q
    let V := fun x y => project (fun v => densMeas (f v)) U (t,x,y)
    let μ := densMeas (f t)
    let D := 4 * (|C| * r^xStar e * Real.sqrt h)
    IsCentered μ μ V ∧
    eLpNorm (Function.uncurry V) 2 (μ.prod μ) ≤ ENNReal.ofReal D ∧
    max (essSup (fun z => eLpNorm (V z) 2 μ) μ)
      (essSup (fun z => eLpNorm (fun y => V y z) 2 μ) μ) ≤ ENNReal.ofReal ((1+b⁻¹)*D) ∧
    eLpNorm (Function.uncurry V) ∞ (μ.prod μ) ≤ ENNReal.ofReal (4*(|C| * r^(1-alpha d e)/l)) := by
  intro U V μ D
  have hr := hQ.hr
  have hl := hQ.hl
  have hb := hl.trans_le hQ.hlb
  have hm : Continuous (fun p => U (t,p)) := hU.continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩)
  have hb' (x y) : |U (t,x,y)| ≤ |C| * r^(1-alpha d e)/l := by
    unfold U
    exact (hsup (x,y)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hl.le)
  obtain ⟨hVm,hVb,hVc⟩ := recenter_props (μ := μ) (T := fun x y => U (t,x,y))
    hm.stronglyMeasurable _ hb'
  have hproj (x : Phase d) (ha : 0 ≤ a t x) :
      eLpNorm (V x) 2 μ + eLpNorm (fun y => V y x) 2 μ ≤
        ENNReal.ofReal (1+regSigma b (a t) x) * ENNReal.ofReal D := by
    have hs : 0 ≤ regSigma b (a t) x := by unfold regSigma; positivity
    have hm : Continuous (fun q => U (t,q)) := hU.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩)
    refine projected_row_bound (μ := μ) (V := fun x y => U (t,x,y)) hm.stronglyMeasurable x
      hs (by positivity) ?_ ?_
    · refine hB2.trans (ENNReal.ofReal_le_ofReal ?_)
      gcongr
      exact le_abs_self _
    · refine (hrows x).trans (ENNReal.ofReal_le_ofReal ?_)
      unfold regSigma
      rw [mul_right_comm C, mul_right_comm (C * _)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (by positivity)) hs
  
  refine ⟨hVc,?_,?_,?_⟩
  · have hB : eLpNorm (fun p => U (t,p)) 2 (μ.prod μ) ≤
        ENNReal.ofReal (|C| * r^xStar e * Real.sqrt h) := by
      refine hB2.trans (ENNReal.ofReal_le_ofReal ?_)
      gcongr
      exact le_abs_self _
    unfold D
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_ofNat]
    exact (recenter_square (V := fun x y => U (t,x,y)) hm.stronglyMeasurable).trans
      (mul_le_mul_right hB _)
  · have hrow (z) : eLpNorm (V z) 2 μ + eLpNorm (fun y => V y z) 2 μ ≤
        ENNReal.ofReal ((1+b⁻¹)*D) := by
      rw [ENNReal.ofReal_mul (by positivity)]
      refine (hproj z (ha z)).trans (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_)) _)
      exact inv_anti₀ hb (le_add_of_nonneg_left (ha z))
    exact max_le (essSup_le_of_ae_le _ (Eventually.of_forall fun z =>
      (le_add_right le_rfl).trans (hrow z))) (essSup_le_of_ae_le _ (Eventually.of_forall fun z =>
      (le_add_left le_rfl).trans (hrow z)))
  · have := eLpNorm_le_of_ae_bound (p := ∞) (μ := μ.prod μ)
      (C := 4*(|C| * r^(1-alpha d e)/l)) hVm.aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hVb _ _)
    simpa [V, project, μ] using this


#print axioms speed_moment_costs
end KineticRiesz.Pro.MainC
