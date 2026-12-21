module

public import KineticRiesz.Impl.LaneE.X5cUnifGt
public import KineticRiesz.Impl.LaneE.X5cBootAux

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open Set MeasureTheory Filter Topology Metric
open KineticRiesz KineticRiesz.Impl.LaneE KineticRiesz.Impl.LaneE.X5d
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Above Coulomb, the common rough envelope is a fixed comparison density on
both smooth flows, not itself assumed to solve the equation. The two changes
of data are then estimated separately with the true kernels. -/
theorem uniform_pair_force (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s + 1 < d)
    {g : Phase d → ℝ} (hg : IsProbDensity g)
    (hsup : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤)
    (hlipg : (∑' ν, KineticRiesz.Impl.IntFlow.slabLip g ν) < ⊤)
    {T : ℝ} (R L : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F G : Phase d → ℝ} {Φ Ψ : ℝ → Phase d → Phase d},
      IsProbDensity F → IsProbDensity G →
      IsRieszCharSol s F T Φ → IsRieszCharSol s G T Ψ →
      (∀ t ∈ Icc (0 : ℝ) T, (pushDensity F Φ t).map Prod.fst ≤ (R : ℝ≥0∞) • volume ∧
        (pushDensity G Ψ t).map Prod.fst ≤ (R : ℝ≥0∞) • volume ∧
        (pushDensity g Φ t).map Prod.fst ≤ (R : ℝ≥0∞) • volume ∧
        (pushDensity g Ψ t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      (∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (rieszField s ((pushDensity F Φ t).map Prod.fst))) →
      (∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (rieszField s ((pushDensity G Ψ t).map Prod.fst))) →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ δ : ℝ, 0 < δ → (∫ z, |g z - F z|) ≤ δ →
        (∫ z, |g z - G z|) ≤ δ → ∀ D : ℝ, 0 < D →
      (∀ z, ‖Φ t z - Ψ t z‖ ≤ D) → ∀ x y : Pos d, ‖x - y‖ ≤ D →
      ‖rieszField s ((pushDensity F Φ t).map Prod.fst) x -
        rieszField s ((pushDensity G Ψ t).map Prod.fst) y‖ ≤
        C * (δ ^ (1 - (s + 1) / d) + D) := by
  have hd1 : 1 ≤ d := by omega
  let B : ℝ≥0 := ⟨superB d s R 1, superB_nonneg hs1 R 1⟩
  obtain ⟨C₀,hC₀⟩ := KineticRiesz.Impl.IntFlow.density_gap hg.1 (ae_eq_refl g) hsup hlipg T L B
  let N := KineticRiesz.LaneA.nearConst d s
  have hN0 : 0 ≤ N := KineticRiesz.LaneA.nearConst_nonneg hs1
  let V1 := (d : ℝ) * volume.real (ball (0 : Pos d) 1) * (2 ^ (d - 1) * 2)
  have hV10 : 0 ≤ V1 := by dsimp [V1]; positivity
  let cF := (s + 3) * 2 ^ (s + 2)
  have hcF0 : 0 ≤ cF := by dsimp [cF]; positivity
  have hmass := massConst_nonneg hs1 R
  let C := (L : ℝ) + max C₀ 0 * N + cF + R * V1 + 12 * (B : ℝ) + 2 * massConst d s R
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro F G Φ Ψ hF hG hΦ hΨ hR hLip hLip' t ht δ hδ hδF hδG D hD hdisp x y hxy
  have hβ : 0 ≤ δ ^ (1 - (s + 1) / d) := Real.rpow_nonneg hδ.le _
  have hBF := field_bound_sol hd1 hs0 hs1 hΦ (X5c.mass_le_one hF) (fun u hu => (hR u hu).1)
  have hBG := field_bound_sol hd1 hs0 hs1 hΨ (X5c.mass_le_one hG) (fun u hu => (hR u hu).2.1)
  have hfirst : ‖rieszField s ((pushDensity F Φ t).map Prod.fst) x -
      rieszField s ((pushDensity F Φ t).map Prod.fst) y‖ ≤ L * D := by
    have h := (hLip t ht).dist_le_mul x y
    rw [dist_eq_norm,dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left hxy L.coe_nonneg)
  rcases le_or_gt D (1 / 6) with hDsmall | hDlarge
  swap
  · have hCbig : 12 * (B : ℝ) ≤ C := by
      dsimp only [C]
      linarith [L.coe_nonneg, mul_nonneg (le_max_right C₀ 0) hN0, hcF0,
        mul_nonneg R.coe_nonneg hV10, hmass]
    calc
      _ ≤ ‖rieszField s ((pushDensity F Φ t).map Prod.fst) x‖ +
          ‖rieszField s ((pushDensity G Ψ t).map Prod.fst) y‖ := norm_sub_le _ _
      _ ≤ (B : ℝ) + B := add_le_add (hBF t ht x) (hBG t ht y)
      _ ≤ 12 * (B : ℝ) * D := by nlinarith [B.coe_nonneg]
      _ ≤ C * (δ ^ (1 - (s + 1) / d) + D) :=
        (mul_le_mul_of_nonneg_right hCbig hD.le).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
  have hc := KineticRiesz.LaneA.rieszCharSol_continuous_slice hΦ ht
  have hc' := KineticRiesz.LaneA.rieszCharSol_continuous_slice hΨ ht
  have hX : Measurable (fun z => (Φ t z).1) := measurable_fst.comp hc.measurable
  have hX' : Measurable (fun z => (Ψ t z).1) := measurable_fst.comp hc'.measurable
  have hgmap := KineticRiesz.LaneA.pushDensity_map_fst g hc.measurable
  have hgmap' := KineticRiesz.LaneA.pushDensity_map_fst g hc'.measurable
  have hFmap := KineticRiesz.LaneA.pushDensity_map_fst F hc.measurable
  have hGmap := KineticRiesz.LaneA.pushDensity_map_fst G hc'.measurable
  have hmeas := fun y => KineticRiesz.Impl.IntFlow.rieszCharSol_force_meas hΦ y
  have hmeas' := fun y => KineticRiesz.Impl.IntFlow.rieszCharSol_force_meas hΨ y
  obtain ⟨χ, -, hχ, hχL⟩ := KineticRiesz.Impl.IntFlow.intFlow_lipschitz_inverse hLip hBF hmeas
    hΦ.field_integrable hΦ.flow_eq t ht
  obtain ⟨χ', -, hχ', hχL'⟩ := KineticRiesz.Impl.IntFlow.intFlow_lipschitz_inverse hLip' hBG hmeas'
    hΨ.field_integrable hΨ.flow_eq t ht
  have hμg := KineticRiesz.Impl.IntFlow.pushDensity_map_fst hg.1 (ae_eq_refl g) hsup hlipg hLip hBF hmeas
    hΦ.field_integrable hΦ.flow_eq ht hχ
  have hμg' := KineticRiesz.Impl.IntFlow.pushDensity_map_fst hg.1 (ae_eq_refl g) hsup hlipg hLip' hBG hmeas'
    hΨ.field_integrable hΨ.flow_eq ht hχ'
  have hgc := KineticRiesz.LaneA.continuous_of_slabLip_sum hlipg
  have hrm : Measurable (fun y : Pos d => ∫ v, g (χ (y, v))) :=
    ((hgc.comp hχL.continuous).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hrm' : Measurable (fun y : Pos d => ∫ v, g (χ' (y, v))) :=
    ((hgc.comp hχL'.continuous).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hr0 : ∀ y : Pos d, 0 ≤ ∫ v, g (χ (y, v)) := fun y => integral_nonneg (fun v => hg.1 _)
  have hr0' : ∀ y : Pos d, 0 ≤ ∫ v, g (χ' (y, v)) := fun y => integral_nonneg (fun v => hg.1 _)
  have hgap : ∀ y : Pos d, |(∫ v, g (χ (y, v))) - ∫ v, g (χ' (y, v))| ≤ max C₀ 0 * D := fun y =>
    (hC₀ _ _ Φ Ψ hLip hBF hΦ.field_integrable hΦ.flow_eq hLip' hBG hΨ.field_integrable hΨ.flow_eq
      t ht χ χ' hχ hχ' D (by linarith) hdisp y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hD.le)
  have hXX : ∀ w, ‖(Φ t w).1 - (Ψ t w).1‖ ≤ D := fun w =>
    (norm_fst_le (Φ t w - Ψ t w)).trans (hdisp w)
  have hrF := (hR t ht).1
  have hrG := (hR t ht).2.1
  have hrg := (hR t ht).2.2.1
  have hrg' := (hR t ht).2.2.2
  rw [hFmap] at hrF
  rw [hGmap] at hrG
  rw [hgmap] at hrg
  rw [hgmap'] at hrg'
  have hbetween := same_density_gap hd1 hs0 hs1 (X5c.mass_le_one hg) hX hX' hrg hrm hrm' hr0 hr0'
    (by rw [← hgmap]; exact hμg) (by rw [← hgmap']; exact hμg') (mul_nonneg (le_max_right _ _) hD.le) hgap y
    (integrable_force_map hd1 hs0 hs1 hg.1 hg.2.1 hX hrg y)
    (integrable_force_map hd1 hs0 hs1 hg.1 hg.2.1 hX' hrg' y) hD hDsmall hXX
  have hmassF := norm_rieszField_sub_le_mass hd1 hs0 hs1 hg.1 hF.1 hg.2.1 hF.2.1
    hX hrg hrF hδ hδF y
  have hmassG := norm_rieszField_sub_le_mass hd1 hs0 hs1 hg.1 hG.1 hg.2.1 hG.2.1
    hX' hrg' hrG hδ hδG y
  rw [← hgmap, ← hgmap'] at hbetween
  rw [← hgmap, ← hFmap, norm_sub_rev] at hmassF
  rw [← hgmap', ← hGmap] at hmassG
  set a := rieszField s ((pushDensity F Φ t).map Prod.fst) x
  set b := rieszField s ((pushDensity F Φ t).map Prod.fst) y
  set c := rieszField s ((pushDensity g Φ t).map Prod.fst) y
  set c' := rieszField s ((pushDensity g Ψ t).map Prod.fst) y
  set e := rieszField s ((pushDensity G Ψ t).map Prod.fst) y
  have hdec : a - e = (a - b) + ((b - c) + ((c - c') + (c' - e))) := by abel
  have hbound : ‖a - e‖ ≤ ‖a - b‖ + (‖b - c‖ + (‖c - c'‖ + ‖c' - e‖)) := by
    rw [hdec]
    exact (norm_add_le _ _).trans (add_le_add le_rfl
      ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))))
  have hcoef : (L : ℝ) + max C₀ 0 * N + cF + R * V1 ≤ C := by
    dsimp only [C]
    linarith [B.coe_nonneg,hmass]
  have hcoef' : 2 * massConst d s R ≤ C := by
    dsimp only [C]
    linarith [L.coe_nonneg,mul_nonneg (le_max_right C₀ 0) hN0,hcF0,
      mul_nonneg R.coe_nonneg hV10,B.coe_nonneg]
  have hb := hbound.trans (add_le_add hfirst (add_le_add hmassF (add_le_add hbetween hmassG)))
  have heq : cF * D * ((1 : ℝ≥0) : ℝ) = cF * D := by simp
  rw [heq] at hb
  have hv : (R : ℝ) * (d * volume.real (ball (0 : Pos d) 1) * (2 ^ (d - 1) * (2 * D))) =
    R * V1 * D := by dsimp [V1]; ring
  rw [hv] at hb
  nlinarith [mul_le_mul_of_nonneg_right hcoef hD.le,
    mul_le_mul_of_nonneg_right hcoef' hβ]

end KineticRiesz.Impl.LaneF.ContinuumUltra
