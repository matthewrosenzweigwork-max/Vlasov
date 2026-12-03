import Mathlib
import TerminalFieldCoulomb.Hierarchy.FluxForm
import TerminalFieldCoulomb.Hierarchy.LqRegular
import TerminalFieldCoulomb.Hierarchy.MarkedBounded
import TerminalFieldCoulomb.Hierarchy.MarginalC2
import TerminalFieldCoulomb.Hierarchy.MarkedObs
import TerminalFieldCoulomb.Hierarchy.MarkedFubini
import TerminalFieldCoulomb.Hierarchy.MarkedS3
import TerminalFieldCoulomb.Hierarchy.MarkedFlux
import TerminalFieldCoulomb.Hierarchy.MarkedFlux2

/-!
# Uniform bounds on observable marginals and the fluxes (node `hier_smooth_regularity`, A42 (c))
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν : ℝ}

/-- **Observable marginals of `G_N` are bounded uniformly in `t ∈ [0, T]`** (the corresponding source passage): the
version of `zetaAux_obsMarginal_bounded` with the box radius of `zetaAux_support_box_unif`. -/
theorem zetaAux_obsMarginal_bounded_unif [IsProbabilityMeasure P] (k m : ℕ)
    {W' : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ} (hW' : HRS.IsBrownianFiltration P ℱ W')
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    (hE : IsLipSpaceField E) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (ν : ℝ)
    {G₀ : PS (k + m) → ℝ} (hG₀m : Measurable G₀) (hG₀0 : ∀ y, 0 ≤ G₀ y) {M₀ : ℝ}
    (hG₀M : ∀ y, G₀ y ≤ M₀) {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ y, G₀ y ≠ 0 → ‖y‖ ≤ R)
    {T : ℝ} (hT : 0 ≤ T) (Ψ : ℝ → Ω → PS (k + m) ≃ₜ PS (k + m))
    (hΨ : ∀ t ∈ Icc 0 T, ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E (k + m))
      (noiseVec (k + m) ν) (fun s => W' s ω) y t) = y)
    (hjm : ∀ t ∈ Icc 0 T, Measurable fun p : Ω × PS (k + m) => Ψ t p.1 p.2)
    {u : ℝ → (Fin k → Phase1) × (Fin m → Phase1) → ℝ} (hu : ∀ t ∈ Icc 0 T, Measurable (u t))
    {cu : ℝ} (hucu : ∀ t ∈ Icc 0 T, ∀ q, |u t q| ≤ cu) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ Zk,
      |obsMarginal k m (fun z => ∫ ω, G₀ (Ψ t ω z) ∂P) (u t) Zk| ≤ C := by
  obtain ⟨ρ, hρ0, hbox⟩ := zetaAux_support_box_unif (N := k + m) hψ hξ hζ ha hb hbpos hE hEM
    ν hT hR
  refine ⟨_, fun t ht Zk => abs_obsMarginal_le_of_box k m (g := fun ω z => G₀ (Ψ t ω z))
    (M := M₀) (ρ := ρ) (hG₀m.comp (hjm t ht)) (fun ω z => hG₀0 _) (fun ω z => hG₀M _)
    (fun ω => ?_) (hu t ht) (hucu t ht) Zk⟩
  exact ⟨noiseVel ν (fun s => W' s ω) t, ∫ s in Icc 0 t, noiseVel ν (fun s => W' s ω) s,
    fun z hz => let h := hbox ht (hW'.cont ω) (hW'.zero ω) (Ψ t ω) (hΨ t ht ω) hsupp hz;
      ⟨h.1, h.2⟩⟩


/-- Integrating out the first omitted label against `H_{k+1}`, pointwise a.e., with a weight
`u(Z_k, z)` depending on the retained variables (generalises `omInt_first_ae`); the weighted
integrand is integrable in `z`. -/
theorem omInt_first_ae' {k m : ℕ} {G : PS (k + (m + 1)) → ℝ} {w : Phase1 → ℝ}
    {u : (Fin k → Phase1) → Phase1 → ℝ}
    (hg : Integrable fun y => G y * (u (retProj k (m + 1) y) (omProj k (m + 1) 0 y) *
      ∏ l ∈ Finset.univ.erase 0, w (omProj k (m + 1) l y))) :
    ∀ᵐ Z, Integrable (fun z => u Z z * markedMarginal1 k m G w Z z) ∧
      omInt k (m + 1) (fun y => G y * (u (retProj k (m + 1) y) (omProj k (m + 1) 0 y) *
        ∏ l ∈ Finset.univ.erase 0, w (omProj k (m + 1) l y))) Z =
        ∫ z, u Z z * markedMarginal1 k m G w Z z := by
  filter_upwards [ae_integrable_omInt_fiber hg] with Z hZ
  unfold omInt
  simp only [omProj_markSplit_symm, retProj_markSplit_symm] at hZ ⊢
  obtain ⟨h1, h2⟩ := integral_fin_cons hZ
  have hfun : ∀ z, (∫ Z'' : Fin m → Phase1, G ((markSplit k (m + 1)).symm (Z, Fin.cons z Z'')) *
      (u Z ((Fin.cons z Z'' : Fin (m + 1) → Phase1) 0) *
        ∏ l ∈ Finset.univ.erase (0 : Fin (m + 1)), w ((Fin.cons z Z'' : Fin (m + 1) → Phase1) l))) =
      u Z z * markedMarginal1 k m G w Z z := fun z => by
    simp only [prod_erase_zero, Fin.cons_zero, Fin.cons_succ, markedMarginal1]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun Z'' => ?_)
    simp only
    ring
  refine ⟨?_, ?_⟩
  · have := sigmaFinite_volume_pi m
    have := h2.integral_prod_left
    refine this.congr (ae_of_all _ fun z => ?_)
    simpa only using hfun z
  · rw [h1]
    exact integral_congr_ae (ae_of_all _ hfun)


theorem markedMarginal1_nonneg {k m : ℕ} {G : PS (k + (m + 1)) → ℝ} (hG0 : ∀ y, 0 ≤ G y)
    {w : Phase1 → ℝ} (hw0 : ∀ z, 0 ≤ w z) (Z : Fin k → Phase1) (z : Phase1) :
    0 ≤ markedMarginal1 k m G w Z z :=
  integral_nonneg fun _ => mul_nonneg (hG0 _) (Finset.prod_nonneg fun _ _ => hw0 _)

theorem integrable_first_weight {k m : ℕ} {G : PS (k + (m + 1)) → ℝ} (hG : Integrable G)
    {w : Phase1 → ℝ} (hwm : Measurable w) {B : ℝ} (hwB : ∀ z, |w z| ≤ B)
    {u : (Fin k → Phase1) → Phase1 → ℝ}
    (hum : Measurable fun p : (Fin k → Phase1) × Phase1 => u p.1 p.2) {cu : ℝ}
    (hucu : ∀ Z z, |u Z z| ≤ cu) :
    Integrable fun y : PS (k + (m + 1)) => G y * (u (retProj k (m + 1) y) (omProj k (m + 1) 0 y) *
      ∏ l ∈ Finset.univ.erase 0, w (omProj k (m + 1) l y)) := by
  have hB1 : 1 ≤ max B 1 := le_max_right _ _
  refine hG.mul_bdd (c := cu * max B 1 ^ m) ?_ (ae_of_all _ fun y => ?_)
  · refine (hum.comp ((retProj k (m + 1)).continuous.measurable.prodMk
      (omProj k (m + 1) 0).continuous.measurable)).mul
      (Finset.measurable_prod _ fun l _ => hwm.comp (omProj k (m + 1) l).continuous.measurable)
      |>.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (hucu _ _) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hucu 0 0))
    exact abs_prod_le_of_card_le (Finset.univ.erase (0 : Fin (m + 1)))
      (g := fun l => w (omProj k (m + 1) l y)) hB1 (n := m) (by simp) fun _ =>
      (hwB _).trans (le_max_left _ _)

/-- **Pointwise a.e. bound of the flux `J`** (the corresponding source passage): `|J_i| ≤ K H_k` with `K ≥ ‖K_ζ − K_a‖`,
since `(N−k)/N ≤ 1` and `∫ w H_{k+1}(Z_k, z) dz = H_k(Z_k)`. -/
theorem norm_fluxJ_le_ae {ψ : Space → ℝ} {ζ a : ℝ} {k m : ℕ} {G : PS (k + (m + 1)) → ℝ}
    (hG : Integrable G) (hG0 : ∀ y, 0 ≤ G y) {w : Phase1 → ℝ} (hwm : Measurable w)
    (hw0 : ∀ z, 0 ≤ w z) {B : ℝ} (hwB : ∀ z, |w z| ≤ B) {K : ℝ}
    (hK : ∀ x, ‖kLoc ψ ζ a x‖ ≤ K) :
    ∀ᵐ Z, ∀ i, ‖fluxJ ψ ζ a k (m + 1) G w Z i‖ ≤ K * markedMarginal k (m + 1) G w Z := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hg := integrable_first_weight (k := k) (m := m) hG hwm hwB
    (u := fun _ z => w z) (hwm.comp measurable_snd) (cu := B) (fun _ z => hwB z)
  filter_upwards [omInt_first_ae' (w := w) (u := fun _ z => w z) hg] with Z ⟨hZi, hZe⟩ i
  have hH : markedMarginal k (m + 1) G w Z = ∫ z, w z * markedMarginal1 k m G w Z z := by
    rw [← hZe, markedMarginal_eq_omInt]
    have : (fun y : PS (k + (m + 1)) => G y * ∏ j, w (omProj k (m + 1) j y)) =
        fun y => G y * (w (omProj k (m + 1) 0 y) *
          ∏ l ∈ Finset.univ.erase 0, w (omProj k (m + 1) l y)) := by
      funext y
      rw [← Finset.mul_prod_erase Finset.univ (fun l => w (omProj k (m + 1) l y))
        (Finset.mem_univ 0)]
    rw [this]
  simp only [fluxJ]
  rw [norm_smul, hH]
  have hc : ‖(((m + 1 : ℕ) : ℝ) / ((k + (m + 1) : ℕ) : ℝ))‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by positivity)]
    exact_mod_cast Nat.le_add_left _ _
  have hint : ‖∫ z, markedMarginal1 k m G w Z z • (w z • kLoc ψ ζ a ((Z i).1 - z.1))‖ ≤
      K * ∫ z, w z * markedMarginal1 k m G w Z z := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hZi.const_mul K) (ae_of_all _ fun z => ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (markedMarginal1_nonneg hG0 hw0 Z z),
      Real.norm_of_nonneg (hw0 z)]
    have := mul_le_mul_of_nonneg_left (hK ((Z i).1 - z.1))
      (mul_nonneg (hw0 z) (markedMarginal1_nonneg hG0 hw0 Z z))
    nlinarith [this]
  have h0 : 0 ≤ K * ∫ z, w z * markedMarginal1 k m G w Z z := (norm_nonneg _).trans hint
  calc _ ≤ 1 * (K * ∫ z, w z * markedMarginal1 k m G w Z z) :=
        mul_le_mul hc hint (norm_nonneg _) zero_le_one
    _ = _ := by ring


/-- The bounded factor of `S₁` on the carrier `PS (k + (m+1))` (a function of `y` only). -/
noncomputable def s1Factor (ψ : Space → ℝ) (ζ a : ℝ) (k m : ℕ) (w : Phase1 → ℝ)
    (y : PS (k + (m + 1))) : ℝ :=
  (∑ i, fderiv ℝ w (omProj k (m + 1) 0 y)
      ((0 : Space), kLoc ψ ζ a ((omProj k (m + 1) 0 y).1 - (retProj k (m + 1) y i).1))) *
    ∏ l ∈ Finset.univ.erase 0, w (omProj k (m + 1) l y)

theorem measurable_s1Factor {ψ : Space → ℝ} {ζ a : ℝ} (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ)
    (ha : 0 < a) {k m : ℕ} {w : Phase1 → ℝ} (hwm : Measurable w)
    (hDw : Continuous (fderiv ℝ w)) : Measurable (s1Factor ψ ζ a k m w) := by
  have hk := continuous_kLoc hψ hζ ha
  unfold s1Factor
  refine Measurable.mul ?_
    (Finset.measurable_prod _ fun l _ => hwm.comp (omProj k (m + 1) l).continuous.measurable)
  refine (continuous_finsetSum _ fun i _ => ?_).measurable
  refine isBoundedBilinearMap_apply.continuous.comp
    ((hDw.comp (omProj k (m + 1) 0).continuous).prodMk (continuous_const.prodMk (hk.comp ?_)))
  exact (continuous_fst.comp (omProj k (m + 1) 0).continuous).sub
    (continuous_fst.comp ((continuous_apply i).comp (retProj k (m + 1)).continuous))

theorem abs_s1Factor_le {ψ : Space → ℝ} {ζ a : ℝ} {k m : ℕ} {w : Phase1 → ℝ} {B : ℝ}
    (hwB : ∀ z, |w z| ≤ B) (hDwB : ∀ z, ‖fderiv ℝ w z‖ ≤ B) {K : ℝ}
    (hK : ∀ x, ‖kLoc ψ ζ a x‖ ≤ K) (y : PS (k + (m + 1))) :
    |s1Factor ψ ζ a k m w y| ≤ (k * (B * K)) * max B 1 ^ m := by
  have hB1 : 1 ≤ max B 1 := le_max_right _ _
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hDwB 0)
  unfold s1Factor
  rw [abs_mul]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i : Fin k, B * K := Finset.sum_le_sum fun i _ => by
          rw [← Real.norm_eq_abs]
          refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hDwB _) ?_ (norm_nonneg _) hB0)
          rw [Prod.norm_def, norm_zero]
          exact max_le hK0 (hK _)
      _ = _ := by simp
  · exact abs_prod_le_of_card_le (Finset.univ.erase (0 : Fin (m + 1)))
      (g := fun l => w (omProj k (m + 1) l y)) hB1 (n := m) (by simp) fun _ =>
      (hwB _).trans (le_max_left _ _)

theorem srcS1_eq_obs {ψ : Space → ℝ} {ζ a : ℝ} (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ)
    (ha : 0 < a) {k m : ℕ} {G : PS (k + (m + 1)) → ℝ} (hG : Integrable G) {w : Phase1 → ℝ}
    (hwm : Measurable w) (hDw : Continuous (fderiv ℝ w)) {B : ℝ} (hwB : ∀ z, |w z| ≤ B)
    (hDwB : ∀ z, ‖fderiv ℝ w z‖ ≤ B) {K : ℝ} (hK : ∀ x, ‖kLoc ψ ζ a x‖ ≤ K) :
    ∀ᵐ Z, srcS1 ψ ζ a k (m + 1) G w Z =
      (((m + 1 : ℕ) : ℝ) / ((k + (m + 1) : ℕ) : ℝ)) *
        obsMarginal k (m + 1) G (fun q => s1Factor ψ ζ a k m w ((markSplit k (m + 1)).symm q)) Z := by
  set u : (Fin k → Phase1) → Phase1 → ℝ := fun Z z =>
    ∑ i, fderiv ℝ w z ((0 : Space), kLoc ψ ζ a (z.1 - (Z i).1)) with hu
  have hk := continuous_kLoc hψ hζ ha
  have hum : Measurable fun p : (Fin k → Phase1) × Phase1 => u p.1 p.2 := by
    refine (continuous_finsetSum _ fun i _ => ?_).measurable
    refine isBoundedBilinearMap_apply.continuous.comp
      ((hDw.comp continuous_snd).prodMk (continuous_const.prodMk (hk.comp ?_)))
    exact (continuous_fst.comp continuous_snd).sub
      (continuous_fst.comp ((continuous_apply i).comp continuous_fst))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hDwB 0)
  have hucu : ∀ Z z, |u Z z| ≤ k * (B * K) := fun Z z => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i : Fin k, B * K := Finset.sum_le_sum fun i _ => by
          rw [← Real.norm_eq_abs]
          refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hDwB _) ?_ (norm_nonneg _) hB0)
          rw [Prod.norm_def, norm_zero]
          exact max_le hK0 (hK _)
      _ = _ := by simp
  have hg := integrable_first_weight (k := k) (m := m) hG hwm hwB hum hucu
  filter_upwards [omInt_first_ae' (w := w) (u := u) hg] with Z ⟨_, hZe⟩
  simp only [srcS1]
  congr 1
  have : omInt k (m + 1) (fun y => G y * (u (retProj k (m + 1) y) (omProj k (m + 1) 0 y) *
      ∏ l ∈ Finset.univ.erase 0, w (omProj k (m + 1) l y))) Z =
      obsMarginal k (m + 1) G (fun q => s1Factor ψ ζ a k m w ((markSplit k (m + 1)).symm q)) Z := rfl
  rw [← this, hZe]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [hu]
  ring


/-- The bounded factor of `S₂` as a function of the omitted labels `Z'`. -/
noncomputable def s2Factor (ψ : Space → ℝ) (ζ a : ℝ) {m : ℕ} (w : Phase1 → ℝ)
    (Z' : Fin (m + 2) → Phase1) : ℝ :=
  fderiv ℝ w (Z' 0) ((0 : Space), kLoc ψ ζ a ((Z' 0).1 - (Z' 1).1)) * w (Z' 1) *
    ∏ j : Fin m, w (Z' j.succ.succ)

theorem measurable_s2Factor {ψ : Space → ℝ} {ζ a : ℝ} (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ)
    (ha : 0 < a) {m : ℕ} {w : Phase1 → ℝ} (hwm : Measurable w)
    (hDw : Continuous (fderiv ℝ w)) : Measurable (s2Factor ψ ζ a (m := m) w) := by
  have hk := continuous_kLoc hψ hζ ha
  unfold s2Factor
  refine Measurable.mul (Measurable.mul ?_ (hwm.comp (measurable_pi_apply 1)))
    (Finset.measurable_prod _ fun j _ => hwm.comp (measurable_pi_apply _))
  refine (isBoundedBilinearMap_apply.continuous.comp
    ((hDw.comp (continuous_apply 0)).prodMk (continuous_const.prodMk (hk.comp ?_)))).measurable
  exact (continuous_fst.comp (continuous_apply 0)).sub (continuous_fst.comp (continuous_apply 1))

theorem abs_s2Factor_le {ψ : Space → ℝ} {ζ a : ℝ} {m : ℕ} {w : Phase1 → ℝ} {B : ℝ}
    (hwB : ∀ z, |w z| ≤ B) (hDwB : ∀ z, ‖fderiv ℝ w z‖ ≤ B) {K : ℝ}
    (hK : ∀ x, ‖kLoc ψ ζ a x‖ ≤ K) (Z' : Fin (m + 2) → Phase1) :
    |s2Factor ψ ζ a (m := m) w Z'| ≤ (B * K) * max B 1 * max B 1 ^ m := by
  have hB1 : 1 ≤ max B 1 := le_max_right _ _
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hDwB 0)
  unfold s2Factor
  rw [abs_mul, abs_mul]
  refine mul_le_mul (mul_le_mul ?_ ((hwB _).trans (le_max_left _ _)) (abs_nonneg _) (by positivity))
    ?_ (abs_nonneg _) (by positivity)
  · rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hDwB _) ?_ (norm_nonneg _) hB0)
    rw [Prod.norm_def, norm_zero]
    exact max_le hK0 (hK _)
  · exact abs_prod_le_of_card_le Finset.univ (g := fun j : Fin m => w (Z' j.succ.succ)) hB1
      (n := m) (by simp) fun _ => (hwB _).trans (le_max_left _ _)

theorem srcS2_eq_obs {ψ : Space → ℝ} {ζ a : ℝ} (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ)
    (ha : 0 < a) {k m : ℕ} {G : PS (k + (m + 2)) → ℝ} (hG : Integrable G) {w : Phase1 → ℝ}
    (hwm : Measurable w) (hDw : Continuous (fderiv ℝ w)) {B : ℝ} (hwB : ∀ z, |w z| ≤ B)
    (hDwB : ∀ z, ‖fderiv ℝ w z‖ ≤ B) {K : ℝ} (hK : ∀ x, ‖kLoc ψ ζ a x‖ ≤ K) :
    ∀ᵐ Z, srcS2 ψ ζ a k (m + 2) G w Z =
      (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / ((k + (m + 2) : ℕ) : ℝ)) *
        obsMarginal k (m + 2) G (fun q => s2Factor ψ ζ a (m := m) w q.2) Z := by
  have := sigmaFinite_volume_pi (m + 1)
  set U : PS (k + (m + 2)) → ℝ := fun y => s2Factor ψ ζ a (m := m) w (fun l => omProj k (m + 2) l y)
    with hU
  have hUm : Measurable U := by
    refine (measurable_s2Factor hψ hζ ha hwm hDw).comp ?_
    exact Measurable.of_eval fun l => (omProj k (m + 2) l).continuous.measurable
  have hUb : ∀ y, |U y| ≤ (B * K) * max B 1 * max B 1 ^ m := fun y => abs_s2Factor_le hwB hDwB hK _
  have hgi : Integrable fun y => G y * U y :=
    hG.mul_bdd hUm.aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact hUb y)
  filter_upwards [ae_integrable_omInt_fiber hgi] with Z hZ
  set F : (Fin (m + 2) → Phase1) → ℝ := fun Z' =>
    G ((markSplit k (m + 2)).symm (Z, Z')) * s2Factor ψ ζ a (m := m) w Z' with hF
  have hZ' : Integrable F := by
    refine hZ.congr (ae_of_all _ fun Z' => ?_)
    simp only [hF, hU, omProj_markSplit_symm]
  obtain ⟨h1, h2⟩ := integral_fin_cons (m := m + 1) hZ'
  have h3 := h2.prod_right_ae
  have hobs : obsMarginal k (m + 2) G (fun q => s2Factor ψ ζ a (m := m) w q.2) Z = ∫ Z', F Z' := rfl
  rw [hobs, h1]
  simp only [srcS2]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h3] with z hz
  obtain ⟨h4, h5⟩ := integral_fin_cons (m := m) (f := fun Z1 : Fin (m + 1) → Phase1 =>
    F (Fin.cons z Z1)) hz
  rw [h4]
  refine integral_congr_ae (ae_of_all _ fun z' => ?_)
  simp only [markedMarginal2, hF, s2Factor]
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun Z'' => ?_)
  have hone : (Fin.cons z (Fin.cons z' Z'') : Fin (m + 2) → Phase1) 1 = z' := rfl
  simp only [Fin.cons_zero, Fin.cons_succ, hone]
  ring



/-- **`S₁` is bounded uniformly in `s ∈ [0,T]`, a.e. in `Z_k`** (the corresponding source passage, the corresponding source passage). -/
theorem srcS1_bound_unif [IsProbabilityMeasure P] {k m : ℕ}
    {W' : ℝ≥0 → Ω → Fin (k + (m + 1)) × Fin 3 → ℝ} (hW' : HRS.IsBrownianFiltration P ℱ W')
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    (hE : IsLipSpaceField E) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (ν : ℝ)
    {G₀ : PS (k + (m + 1)) → ℝ} (hG₀m : Measurable G₀) (hG₀0 : ∀ y, 0 ≤ G₀ y) {M₀ : ℝ}
    (hG₀M : ∀ y, G₀ y ≤ M₀) {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ y, G₀ y ≠ 0 → ‖y‖ ≤ R)
    {T : ℝ} (hT : 0 ≤ T) (Ψ : ℝ → Ω → PS (k + (m + 1)) ≃ₜ PS (k + (m + 1)))
    (hΨ : ∀ t ∈ Icc 0 T, ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E (k + (m + 1)))
      (noiseVec (k + (m + 1)) ν) (fun s => W' s ω) y t) = y)
    (hjm : ∀ t ∈ Icc 0 T, Measurable fun p : Ω × PS (k + (m + 1)) => Ψ t p.1 p.2)
    (hGi : ∀ s ∈ Icc 0 T, Integrable (auxDens P G₀ Ψ s))
    {w : ℝ → Phase1 → ℝ} (hwm : ∀ s, Measurable (w s)) {B : ℝ}
    (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B)
    (hDwB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ B)
    (hDwc : ∀ s ∈ Icc 0 T, Continuous (fderiv ℝ (w s))) {K : ℝ}
    (hK : ∀ x, ‖kLoc ψ ζ a x‖ ≤ K) :
    ∃ c : ℝ, ∀ s ∈ Icc 0 T, ∀ᵐ Z, |srcS1 ψ ζ a k (m + 1) (auxDens P G₀ Ψ s) (w s) Z| ≤ c := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hDwB 0 ⟨le_rfl, hT⟩ 0)
  obtain ⟨C, hC⟩ := zetaAux_obsMarginal_bounded_unif (P := P) k (m + 1) hW' hψ hξ hζ ha hb hbpos hE
    hEM ν hG₀m hG₀0 hG₀M hR hsupp hT Ψ hΨ hjm
    (u := fun s q => s1Factor ψ ζ a k m (w s) ((markSplit k (m + 1)).symm q))
    (fun s _ => (measurable_s1Factor hψ hζ ha (hwm s) (hDwc s ‹_›)).comp
      (markSplit k (m + 1)).symm.measurable)
    (cu := (k * (B * K)) * max B 1 ^ m)
    (fun s hs q => abs_s1Factor_le (hwB s hs) (hDwB s hs) hK _)
  refine ⟨|C|, fun s hs => ?_⟩
  filter_upwards [srcS1_eq_obs hψ hζ ha (hGi s hs) (hwm s) (hDwc s hs) (hwB s hs) (hDwB s hs) hK]
    with Z hZ
  rw [hZ, abs_mul]
  have hc : |(((m + 1 : ℕ) : ℝ) / ((k + (m + 1) : ℕ) : ℝ))| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
    exact_mod_cast Nat.le_add_left _ _
  calc _ ≤ 1 * |C| := mul_le_mul hc ((hC s hs Z).trans (le_abs_self C)) (abs_nonneg _) zero_le_one
    _ = |C| := one_mul _

/-- **`S₂` is bounded uniformly in `s ∈ [0,T]`, a.e. in `Z_k`.** -/
theorem srcS2_bound_unif [IsProbabilityMeasure P] {k m : ℕ}
    {W' : ℝ≥0 → Ω → Fin (k + (m + 2)) × Fin 3 → ℝ} (hW' : HRS.IsBrownianFiltration P ℱ W')
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    (hE : IsLipSpaceField E) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (ν : ℝ)
    {G₀ : PS (k + (m + 2)) → ℝ} (hG₀m : Measurable G₀) (hG₀0 : ∀ y, 0 ≤ G₀ y) {M₀ : ℝ}
    (hG₀M : ∀ y, G₀ y ≤ M₀) {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ y, G₀ y ≠ 0 → ‖y‖ ≤ R)
    {T : ℝ} (hT : 0 ≤ T) (Ψ : ℝ → Ω → PS (k + (m + 2)) ≃ₜ PS (k + (m + 2)))
    (hΨ : ∀ t ∈ Icc 0 T, ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E (k + (m + 2)))
      (noiseVec (k + (m + 2)) ν) (fun s => W' s ω) y t) = y)
    (hjm : ∀ t ∈ Icc 0 T, Measurable fun p : Ω × PS (k + (m + 2)) => Ψ t p.1 p.2)
    (hGi : ∀ s ∈ Icc 0 T, Integrable (auxDens P G₀ Ψ s))
    {w : ℝ → Phase1 → ℝ} (hwm : ∀ s, Measurable (w s)) {B : ℝ}
    (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B)
    (hDwB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ B)
    (hDwc : ∀ s ∈ Icc 0 T, Continuous (fderiv ℝ (w s))) {K : ℝ}
    (hK : ∀ x, ‖kLoc ψ ζ a x‖ ≤ K) :
    ∃ c : ℝ, ∀ s ∈ Icc 0 T, ∀ᵐ Z, |srcS2 ψ ζ a k (m + 2) (auxDens P G₀ Ψ s) (w s) Z| ≤ c := by
  obtain ⟨C, hC⟩ := zetaAux_obsMarginal_bounded_unif (P := P) k (m + 2) hW' hψ hξ hζ ha hb hbpos hE
    hEM ν hG₀m hG₀0 hG₀M hR hsupp hT Ψ hΨ hjm
    (u := fun s q => s2Factor ψ ζ a (m := m) (w s) q.2)
    (fun s hs => (measurable_s2Factor hψ hζ ha (hwm s) (hDwc s hs)).comp measurable_snd)
    (cu := (B * K) * max B 1 * max B 1 ^ m)
    (fun s hs q => abs_s2Factor_le (hwB s hs) (hDwB s hs) hK _)
  refine ⟨((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / ((k + (m + 2) : ℕ) : ℝ) * |C|, fun s hs => ?_⟩
  filter_upwards [srcS2_eq_obs hψ hζ ha (hGi s hs) (hwm s) (hDwc s hs) (hwB s hs) (hDwB s hs) hK]
    with Z hZ
  rw [hZ, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((hC s hs Z).trans (le_abs_self C)) (by positivity)

/-- **`S₃` is bounded uniformly in `s ∈ [0,T]`** (its integrand is a bounded observable). -/
theorem omSource_bound_unif [IsProbabilityMeasure P] {k m : ℕ}
    {W' : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ} (hW' : HRS.IsBrownianFiltration P ℱ W')
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    (hE : IsLipSpaceField E) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (ν : ℝ)
    {G₀ : PS (k + m) → ℝ} (hG₀m : Measurable G₀) (hG₀0 : ∀ y, 0 ≤ G₀ y) {M₀ : ℝ}
    (hG₀M : ∀ y, G₀ y ≤ M₀) {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ y, G₀ y ≠ 0 → ‖y‖ ≤ R)
    {T : ℝ} (hT : 0 ≤ T) (Ψ : ℝ → Ω → PS (k + m) ≃ₜ PS (k + m))
    (hΨ : ∀ t ∈ Icc 0 T, ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E (k + m))
      (noiseVec (k + m) ν) (fun s => W' s ω) y t) = y)
    (hjm : ∀ t ∈ Icc 0 T, Measurable fun p : Ω × PS (k + m) => Ψ t p.1 p.2)
    (hGi : ∀ s ∈ Icc 0 T, Integrable (auxDens P G₀ Ψ s))
    {w : ℝ → Phase1 → ℝ} (hwm : ∀ s, Measurable (w s)) {B : ℝ}
    (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B)
    (hDwB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ B)
    (hDwc : ∀ s ∈ Icc 0 T, Continuous (fderiv ℝ (w s))) (hE' : Continuous (uncurry E)) {bB : ℝ} (hbB : ∀ s ∈ Icc 0 T, b s ≤ bB)
    (hB1 : 1 ≤ B) (hwc : ∀ s ∈ Icc 0 T, Continuous (w s)) :
    ∃ c : ℝ, ∀ s ∈ Icc 0 T, ∀ Z, |omSource (auxDens P G₀ Ψ s) (w s)
      (fun j y => clipTerm ψ ξ a b E (k + m) s y.1 (Fin.natAdd k j)) Z| ≤ c := by
  have hcX : ∀ s ∈ Icc 0 T, ∀ (j : Fin m) (y : PS (k + m)),
      ‖clipTerm ψ ξ a b E (k + m) s y.1 (Fin.natAdd k j)‖ ≤ 2 * bB := fun s hs j y =>
    (norm_clipTerm_le hξ (hbpos s) E a _ _ _).trans (by linarith [hbB s hs])
  have hbd := fun s (hs : s ∈ Icc 0 T) => (omSum_cont_bound' (k := k) (m := m) (hwc s hs) (hDwc s hs)
    hB1 (hwB s hs) (hDwB s hs) (X := fun j y => clipTerm ψ ξ a b E (k + m) s y.1 (Fin.natAdd k j))
    (fun j => continuous_clipTerm_slice hξ hψ ha hb hbpos hE' s _) (hcX s hs))
  obtain ⟨C, hC⟩ := zetaAux_obsMarginal_bounded_unif (P := P) k m hW' hψ hξ hζ ha hb hbpos hE
    hEM ν hG₀m hG₀0 hG₀M hR hsupp hT Ψ hΨ hjm
    (u := fun s q => ∑ j, fderiv ℝ (w s) (omProj k m j ((markSplit k m).symm q))
        ((0 : Space), clipTerm ψ ξ a b E (k + m) s ((markSplit k m).symm q).1 (Fin.natAdd k j)) *
        ∏ l ∈ Finset.univ.erase j, w s (omProj k m l ((markSplit k m).symm q)))
    (fun s hs => (continuous_finsetSum _ fun j _ => (hbd s hs j).1).measurable.comp
      (markSplit k m).symm.measurable)
    (cu := m * (B * (2 * bB) * B ^ m)) (fun s hs q => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _j : Fin m, B * (2 * bB) * B ^ m :=
            Finset.sum_le_sum fun j _ => (hbd s hs j).2 _
        _ = _ := by simp)
  exact ⟨|C|, fun s hs Z => (hC s hs Z).trans (le_abs_self C)⟩

end TerminalFieldCoulomb.Hierarchy
