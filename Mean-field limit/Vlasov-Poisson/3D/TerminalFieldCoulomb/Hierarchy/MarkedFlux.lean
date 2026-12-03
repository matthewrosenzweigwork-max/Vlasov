import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarkedEqPre

/-!
# The fluxes `J_i, S_1, S_2` of eq:markedeq via symmetry (`cmp_marked_eq`, the corresponding source passage)

Source (the corresponding source passage): "Symmetry among the omitted labels gives
`J_i = (N−k)/N ∫ K_L(x_i − y) w(z) H_{k+1} dz`,
`S_1 = (N−k)/N ∑_{i ≤ k} ∫ K_L(y − x_i) · ∇_u w(z) H_{k+1} dz`,
`S_2 = (N−k)(N−k−1)/N ∫ K_L(y − y') · ∇_u w(z) w(z') H_{k+2} dz dz'` …
In `S_2` we count ordered pairs, with the derivative on the first label. … Terms with missing
levels are zero."

Here `fluxJ`, `srcS1`, `srcS2` are these expressions (`markedMarginal1/2` are `H_{k+1}, H_{k+2}`;
for `N − k = 0` resp. `N − k ≤ 1` the terms are zero).  For a density `G` whose integrals are
relabelling invariant (`zetaAux_density_relabel`), the retained-test pairings of the
pre-symmetrization fluxes `preJ`, `omSource markRet`, `omSource markOm` equal those of
`fluxJ`, `srcS1`, `srcS2` (`integral_preJ_eq`, `integral_srcS1_eq`, `integral_srcS2_eq`).
In `srcS1` the sum over the retained labels is taken inside the `z`-integral.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

/-- `J_i(Z_k) = (N−k)/N ∫ K_L(xᵢ − y) w(z) H_{k+1}(Z_k, z) dz` (zero if `N = k`). -/
noncomputable def fluxJ (ψ : Space → ℝ) (ζ a : ℝ) (k : ℕ) :
    (m : ℕ) → (PS (k + m) → ℝ) → (Phase1 → ℝ) → (Fin k → Phase1) → Fin k → Space
  | 0, _, _, _, _ => 0
  | m + 1, G, w, Z, i => (((m + 1 : ℕ) : ℝ) / ((k + (m + 1) : ℕ) : ℝ)) •
      ∫ z, markedMarginal1 k m G w Z z • (w z • kLoc ψ ζ a ((Z i).1 - z.1))

/-- `S_1(Z_k) = (N−k)/N ∫ ∑_{i ≤ k} K_L(y − xᵢ) · ∇_u w(z) H_{k+1}(Z_k, z) dz`. -/
noncomputable def srcS1 (ψ : Space → ℝ) (ζ a : ℝ) (k : ℕ) :
    (m : ℕ) → (PS (k + m) → ℝ) → (Phase1 → ℝ) → (Fin k → Phase1) → ℝ
  | 0, _, _, _ => 0
  | m + 1, G, w, Z => (((m + 1 : ℕ) : ℝ) / ((k + (m + 1) : ℕ) : ℝ)) *
      ∫ z, markedMarginal1 k m G w Z z *
        ∑ i, fderiv ℝ w z ((0 : Space), kLoc ψ ζ a (z.1 - (Z i).1))

/-- `S_2(Z_k) = (N−k)(N−k−1)/N ∫∫ K_L(y − y') · ∇_u w(z) w(z') H_{k+2}(Z_k, z, z') dz dz'`. -/
noncomputable def srcS2 (ψ : Space → ℝ) (ζ a : ℝ) (k : ℕ) :
    (m : ℕ) → (PS (k + m) → ℝ) → (Phase1 → ℝ) → (Fin k → Phase1) → ℝ
  | 0, _, _, _ => 0
  | 1, _, _, _ => 0
  | m + 2, G, w, Z => (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / ((k + (m + 2) : ℕ) : ℝ)) *
      ∫ z, ∫ z', markedMarginal2 k m G w Z z z' *
        (fderiv ℝ w z ((0 : Space), kLoc ψ ζ a (z.1 - z'.1)) * w z')

variable {k m : ℕ}

theorem markProd_relabel_omSwap (w : Phase1 → ℝ) (p q : Fin m) (y : PS (k + m)) :
    ∏ j, w (omProj k m j (relabel (omSwap p q) y)) = ∏ j, w (omProj k m j y) := by
  simp only [omProj_relabel_omSwap]
  exact Equiv.prod_comp (Equiv.swap p q) fun j => w (omProj k m j y)

/-- Summing a label-symmetric family over the omitted labels. -/
theorem sum_integral_omSwap {G : PS (k + (m + 1)) → ℝ}
    (hsym : ∀ (σ : Equiv.Perm (Fin (k + (m + 1)))) {h : PS (k + (m + 1)) → ℝ}, Measurable h →
      (∃ c, ∀ y, |h y| ≤ c) → ∫ y, G y * h (relabel σ y) = ∫ y, G y * h y)
    {h : Fin (m + 1) → PS (k + (m + 1)) → ℝ} (hm : Measurable (h 0)) (hb : ∃ c, ∀ y, |h 0 y| ≤ c)
    (hj : ∀ j y, h j y = h 0 (relabel (omSwap 0 j) y)) :
    ∑ j, ∫ y, G y * h j y = ((m + 1 : ℕ) : ℝ) * ∫ y, G y * h 0 y := by
  calc ∑ j, ∫ y, G y * h j y = ∑ _j : Fin (m + 1), ∫ y, G y * h 0 y :=
        Finset.sum_congr rfl fun j _ => by
          rw [show (fun y => G y * h j y) = fun y => G y * h 0 (relabel (omSwap 0 j) y) from
            funext fun y => by rw [hj]]
          exact hsym _ hm hb
    _ = _ := by simp

variable {ψ : Space → ℝ} {ζ a : ℝ}

theorem abs_prod_le_pow_of_le {ι : Type*} [Fintype ι] {g : ι → ℝ} {B : ℝ} (hB : 1 ≤ B)
    (hg : ∀ i, |g i| ≤ B) : |∏ i, g i| ≤ B ^ Fintype.card ι := by
  simpa using abs_prod_le_of_card_le (Finset.univ : Finset ι) hB le_rfl hg

/-- **Symmetrization of `J_i`.** -/
theorem integral_preJ_eq (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ) (ha : 0 < a)
    {G : PS (k + (m + 1)) → ℝ} (hG : Integrable G)
    (hsym : ∀ (σ : Equiv.Perm (Fin (k + (m + 1)))) {h : PS (k + (m + 1)) → ℝ}, Measurable h →
      (∃ c, ∀ y, |h y| ≤ c) → ∫ y, G y * h (relabel σ y) = ∫ y, G y * h y)
    {w : Phase1 → ℝ} (hwc : Continuous w) {B : ℝ} (hB : 1 ≤ B) (hwB : ∀ z, |w z| ≤ B)
    {L : (Fin k → Phase1) → Space →L[ℝ] ℝ} (hL : Continuous L) {cL : ℝ} (hLc : ∀ Z, ‖L Z‖ ≤ cL)
    (i : Fin k) :
    ∫ Z, L Z (preJ ψ ζ a G w Z i) = ∫ Z, L Z (fluxJ ψ ζ a k (m + 1) G w Z i) := by
  obtain ⟨Kb, hKb0, hKb⟩ := exists_bound_kLoc hψ hζ ha
  have hcL : 0 ≤ cL := (norm_nonneg _).trans (hLc 0)
  have hK := continuous_kLoc hψ hζ ha
  set N : ℝ := ((k + (m + 1) : ℕ) : ℝ)
  set Q : PS (k + (m + 1)) → ℝ := fun y => ∏ j, w (omProj k (m + 1) j y) with hQ
  have hQc : Continuous Q := continuous_finsetProd _ fun j _ => hwc.comp (omProj _ _ j).continuous
  have hQb : ∀ y, |Q y| ≤ B ^ (m + 1) := fun y => by
    have := abs_prod_le_pow_of_le hB fun j => hwB (omProj k (m + 1) j y)
    simp only [Fintype.card_fin] at this
    exact this
  have hGQ : Integrable fun y => G y * Q y :=
    hG.mul_bdd hQc.aestronglyMeasurable (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hQb y)
  have hg : Integrable fun y => (G y * Q y) • omPair ψ ζ a i y := by
    refine hGQ.smul_bdd (|N⁻¹| * ((Finset.univ : Finset (Fin (m + 1))).card * Kb))
      (continuous_omPair hψ hζ ha i).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    have := norm_smul_sum_kLoc_le hKb (N⁻¹) (Finset.univ : Finset (Fin (m + 1)))
      (fun j => y.1 (Fin.castAdd (m + 1) i) - y.1 (Fin.natAdd k j))
    unfold omPair; exact this
  unfold preJ
  rw [← integral_clm_retProj hg hL hLc]
  set h : Fin (m + 1) → PS (k + (m + 1)) → ℝ := fun j y =>
    Q y * L (retProj k (m + 1) y) (kLoc ψ ζ a (y.1 (Fin.castAdd (m + 1) i) - y.1 (Fin.natAdd k j)))
    with hh
  have hhc : ∀ j, Continuous (h j) := fun j => hQc.mul
    (isBoundedBilinearMap_apply.continuous.comp ((hL.comp (retProj _ _).continuous).prodMk
      (hK.comp (by fun_prop))))
  have hhb : ∀ j y, |h j y| ≤ B ^ (m + 1) * (cL * Kb) := fun j y => by
    simp only [hh]
    rw [abs_mul]
    refine mul_le_mul (hQb y) ?_ (abs_nonneg _) (by positivity)
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hLc _) (hKb _) (norm_nonneg _) hcL)
  have e1 : ∀ y, L (retProj k (m + 1) y) ((G y * Q y) • omPair ψ ζ a i y) =
      N⁻¹ * ∑ j, G y * h j y := fun y => by
    simp only [omPair, map_smul, map_sum, smul_eq_mul, hh, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [integral_congr_ae (ae_of_all _ e1), integral_const_mul,
    integral_finsetSum _ fun j _ => integrable_G_mul hG (hhc j) (hhb j)]
  rw [sum_integral_omSwap hsym (hhc 0).measurable ⟨_, hhb 0⟩ fun j y => by
    simp only [hh, markProd_relabel_omSwap, retProj_relabel_omSwap, Q]
    simp [omSwap_natAdd, omSwap_castAdd]]
  -- the level `k + 1`
  have hg2 : Integrable fun y => (G y * ∏ j : Fin m, w (omProj k (m + 1) j.succ y)) •
      ((fun Z z => w z • kLoc ψ ζ a ((Z i).1 - z.1)) (retProj k (m + 1) y) (omProj k (m + 1) 0 y)) := by
    refine (hG.mul_bdd (c := B ^ m) (continuous_finsetProd _ fun (j : Fin m) _ =>
      hwc.comp (omProj k (m + 1) j.succ).continuous).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)).smul_bdd (B * Kb) ?_ (ae_of_all _ fun y => ?_)
    · rw [Real.norm_eq_abs]
      have := abs_prod_le_pow_of_le hB fun (j : Fin m) => hwB (omProj k (m + 1) j.succ y)
      simp only [Fintype.card_fin] at this
      exact this
    · exact ((hwc.comp (omProj _ _ 0).continuous).smul (hK.comp (by fun_prop))).aestronglyMeasurable
    · simp only
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hwB _) (hKb _) (norm_nonneg _) (zero_le_one.trans hB)
  have e2 : ∫ y, G y * h 0 y = ∫ y, L (retProj k (m + 1) y)
      ((G y * ∏ j : Fin m, w (omProj k (m + 1) j.succ y)) •
        ((fun Z z => w z • kLoc ψ ζ a ((Z i).1 - z.1)) (retProj k (m + 1) y)
          (omProj k (m + 1) 0 y))) := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hh, Q, map_smul, smul_eq_mul, Fin.prod_univ_succ]
    simp only [retProj_apply, omProj_apply]
    ring
  rw [e2, integral_clm_markedMarginal1 (Φ := fun Z z => w z • kLoc ψ ζ a ((Z i).1 - z.1)) hg2 hL hLc]
  simp only [fluxJ, map_smul, smul_eq_mul]
  rw [integral_const_mul]
  simp only [N]
  push_cast
  field_simp

/-- Summing a relabelling-symmetric family. -/
theorem sum_integral_perm {N : ℕ} {G : PS N → ℝ}
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) {h : PS N → ℝ}, Measurable h →
      (∃ c, ∀ y, |h y| ≤ c) → ∫ y, G y * h (relabel σ y) = ∫ y, G y * h y)
    {ι : Type*} [Fintype ι] {h : ι → PS N → ℝ} (j₀ : ι) (hm : Measurable (h j₀))
    (hb : ∃ c, ∀ y, |h j₀ y| ≤ c) (σ : ι → Equiv.Perm (Fin N))
    (hj : ∀ j y, h j y = h j₀ (relabel (σ j) y)) :
    ∑ j, ∫ y, G y * h j y = (Fintype.card ι : ℝ) * ∫ y, G y * h j₀ y := by
  calc ∑ j, ∫ y, G y * h j y = ∑ _j : ι, ∫ y, G y * h j₀ y :=
        Finset.sum_congr rfl fun j _ => by
          rw [show (fun y => G y * h j y) = fun y => G y * h j₀ (relabel (σ j) y) from
            funext fun y => by rw [hj]]
          exact hsym _ hm hb
    _ = _ := by simp

theorem prod_erase_zero {M : Type*} [CommMonoid M] (f : Fin (m + 1) → M) :
    ∏ l ∈ Finset.univ.erase 0, f l = ∏ j : Fin m, f j.succ := by
  rw [Fin.univ_succ, Finset.erase_cons, Finset.prod_map]
  rfl

theorem sum_erase_zero {M : Type*} [AddCommMonoid M] (f : Fin (m + 1) → M) :
    ∑ l ∈ Finset.univ.erase 0, f l = ∑ j : Fin m, f j.succ := by
  rw [Fin.univ_succ, Finset.erase_cons, Finset.sum_map]
  rfl

theorem prod_mk_zero_smul_sum {ι : Type*} (S : Finset ι) (c : ℝ) (v : ι → Space) :
    ((0 : Space), c • ∑ i ∈ S, v i) = c • ∑ i ∈ S, ((0 : Space), v i) := by
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

/-- Static form of `omSum_cont_bound`. -/
theorem omSum_cont_bound' {w : Phase1 → ℝ} (hwc : Continuous w) (hDwc : Continuous (fderiv ℝ w))
    {B : ℝ} (hB : 1 ≤ B) (hwB : ∀ z, |w z| ≤ B) (hDwB : ∀ z, ‖fderiv ℝ w z‖ ≤ B)
    {X : Fin m → PS (k + m) → Space} (hX : ∀ j, Continuous (X j)) {cX : ℝ}
    (hXc : ∀ j y, ‖X j y‖ ≤ cX) (j : Fin m) :
    Continuous (fun y : PS (k + m) => fderiv ℝ w (omProj k m j y) ((0 : Space), X j y) *
        ∏ l ∈ Finset.univ.erase j, w (omProj k m l y)) ∧
      ∀ y, |fderiv ℝ w (omProj k m j y) ((0 : Space), X j y) *
        ∏ l ∈ Finset.univ.erase j, w (omProj k m l y)| ≤ B * cX * B ^ m := by
  refine ⟨Continuous.mul ?_ (continuous_finsetProd _ fun l _ => hwc.comp (omProj k m l).continuous),
    fun y => ?_⟩
  · exact isBoundedBilinearMap_apply.continuous.comp
      ((hDwc.comp (omProj k m j).continuous).prodMk (continuous_const.prodMk (hX j)))
  · rw [abs_mul]
    have hB0 : 0 ≤ B := zero_le_one.trans hB
    refine mul_le_mul ?_ (abs_prod_le_of_card_le _ hB (by simpa using Finset.card_le_univ _)
      fun _ => hwB _) (abs_nonneg _) (by have := (norm_nonneg _).trans (hXc j y); positivity)
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hDwB _) ?_ (norm_nonneg _) hB0)
    rw [Prod.norm_def, norm_zero]
    exact max_le ((norm_nonneg _).trans (hXc j y)) (hXc j y)

/-- **Symmetrization of `S_1`.** -/
theorem integral_srcS1_eq (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ) (ha : 0 < a)
    {G : PS (k + (m + 1)) → ℝ} (hG : Integrable G)
    (hsym : ∀ (σ : Equiv.Perm (Fin (k + (m + 1)))) {h : PS (k + (m + 1)) → ℝ}, Measurable h →
      (∃ c, ∀ y, |h y| ≤ c) → ∫ y, G y * h (relabel σ y) = ∫ y, G y * h y)
    {w : Phase1 → ℝ} (hwc : Continuous w) (hDwc : Continuous (fderiv ℝ w)) {B : ℝ} (hB : 1 ≤ B)
    (hwB : ∀ z, |w z| ≤ B) (hDwB : ∀ z, ‖fderiv ℝ w z‖ ≤ B)
    {φ : (Fin k → Phase1) → ℝ} (hφ : Continuous φ) {c : ℝ} (hφc : ∀ Z, |φ Z| ≤ c) :
    ∫ Z, φ Z * omSource G w (fun j y => markRet ψ ζ a j y) Z =
      ∫ Z, φ Z * srcS1 ψ ζ a k (m + 1) G w Z := by
  obtain ⟨Kb, hKb0, hKb⟩ := exists_bound_kLoc hψ hζ ha
  have hK := continuous_kLoc hψ hζ ha
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hφc 0)
  set N : ℝ := ((k + (m + 1) : ℕ) : ℝ)
  have hMRb : ∀ (j : Fin (m + 1)) (y : PS (k + (m + 1))), ‖markRet (k := k) ψ ζ a j y‖ ≤
      |N⁻¹| * (k * Kb) := fun j y => by
    have := norm_smul_sum_kLoc_le hKb N⁻¹ (Finset.univ : Finset (Fin k))
      (fun i => y.1 (Fin.natAdd k j) - y.1 (Fin.castAdd (m + 1) i))
    unfold markRet
    simp only [Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hr := omSum_cont_bound' (k := k) hwc hDwc hB hwB hDwB
    (fun j => continuous_markRet hψ hζ ha j) hMRb
  set h : Fin (m + 1) → PS (k + (m + 1)) → ℝ := fun j y => φ (retProj k (m + 1) y) *
    (fderiv ℝ w (omProj k (m + 1) j y) ((0 : Space), markRet ψ ζ a j y) *
      ∏ l ∈ Finset.univ.erase j, w (omProj k (m + 1) l y)) with hh
  have hhc : ∀ j, Continuous (h j) := fun j => (hφ.comp (retProj _ _).continuous).mul (hr j).1
  have hhb : ∀ j y, |h j y| ≤ c * (B * (|N⁻¹| * (k * Kb)) * B ^ (m + 1)) := fun j y => by
    simp only [hh]; rw [abs_mul]; exact mul_le_mul (hφc _) ((hr j).2 y) (abs_nonneg _) hc0
  have hRc : Continuous fun y : PS (k + (m + 1)) => ∑ j, fderiv ℝ w (omProj k (m + 1) j y)
      ((0 : Space), markRet ψ ζ a j y) * ∏ l ∈ Finset.univ.erase j, w (omProj k (m + 1) l y) :=
    continuous_finsetSum _ fun j _ => (hr j).1
  have hRb : ∀ y, |∑ j, fderiv ℝ w (omProj k (m + 1) j y)
      ((0 : Space), markRet ψ ζ a j y) * ∏ l ∈ Finset.univ.erase j, w (omProj k (m + 1) l y)| ≤
      ∑ _j : Fin (m + 1), B * (|N⁻¹| * (k * Kb)) * B ^ (m + 1) := fun y =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => (hr j).2 y)
  unfold omSource
  rw [← integral_mul_mul_retProj hG hRc hRb hφ hφc]
  have e1 : ∀ y, G y * (φ (retProj k (m + 1) y) * ∑ j, fderiv ℝ w (omProj k (m + 1) j y)
      ((0 : Space), markRet ψ ζ a j y) * ∏ l ∈ Finset.univ.erase j, w (omProj k (m + 1) l y)) =
      ∑ j, G y * h j y := fun y => by
    simp only [hh, Finset.mul_sum]
  rw [integral_congr_ae (ae_of_all _ e1),
    integral_finsetSum _ fun j _ => integrable_G_mul hG (hhc j) (hhb j)]
  rw [sum_integral_perm hsym 0 (hhc 0).measurable ⟨_, hhb 0⟩ (fun j => omSwap 0 j) fun j y => by
    simp only [hh, retProj_relabel_omSwap, omProj_relabel_omSwap, markRet_relabel,
      Equiv.swap_apply_left]
    rw [prod_erase_perm (Equiv.swap 0 j) 0 (fun l => w (omProj k (m + 1) l y)),
      Equiv.swap_apply_left]]
  -- the level `k + 1`
  set Φ : (Fin k → Phase1) → Phase1 → ℝ := fun Z z =>
    N⁻¹ * ∑ i, fderiv ℝ w z ((0 : Space), kLoc ψ ζ a (z.1 - (Z i).1)) with hΦ
  have hΦb : ∀ Z z, |Φ Z z| ≤ |N⁻¹| * (k * (B * Kb)) := fun Z z => by
    simp only [hΦ]; rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i : Fin k, B * Kb := Finset.sum_le_sum fun i _ => by
          rw [← Real.norm_eq_abs]
          refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hDwB _) ?_ (norm_nonneg _)
            (zero_le_one.trans hB))
          rw [Prod.norm_def, norm_zero]; exact max_le (by positivity) (hKb _)
      _ = k * (B * Kb) := by simp
  have hg2 : Integrable fun y => (G y * ∏ j : Fin m, w (omProj k (m + 1) j.succ y)) •
      Φ (retProj k (m + 1) y) (omProj k (m + 1) 0 y) := by
    refine (hG.mul_bdd (c := B ^ m) (continuous_finsetProd _ fun (j : Fin m) _ =>
      hwc.comp (omProj k (m + 1) j.succ).continuous).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)).smul_bdd (|N⁻¹| * (k * (B * Kb))) ?_ (ae_of_all _ fun y => ?_)
    · rw [Real.norm_eq_abs]
      have := abs_prod_le_pow_of_le hB fun (j : Fin m) => hwB (omProj k (m + 1) j.succ y)
      simp only [Fintype.card_fin] at this
      exact this
    · refine Continuous.aestronglyMeasurable ?_
      simp only [hΦ]
      refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
      exact isBoundedBilinearMap_apply.continuous.comp
        ((hDwc.comp (omProj _ _ 0).continuous).prodMk (continuous_const.prodMk
          (hK.comp (by fun_prop))))
    · rw [Real.norm_eq_abs]; exact hΦb _ _
  have e2 : ∫ y, G y * h 0 y = ∫ y, φ (retProj k (m + 1) y) *
      ((G y * ∏ j : Fin m, w (omProj k (m + 1) j.succ y)) *
        Φ (retProj k (m + 1) y) (omProj k (m + 1) 0 y)) := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hh, hΦ, markRet, prod_mk_zero_smul_sum, map_smul, map_sum, smul_eq_mul,
      prod_erase_zero]
    simp only [retProj_apply, omProj_apply, N]
    ring
  have hL := integral_clm_markedMarginal1 (F := ℝ) (Φ := Φ) hg2
    (L := fun Z => φ Z • ContinuousLinearMap.id ℝ ℝ) (hφ.smul continuous_const) (c := c)
    fun Z => by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans (hφc Z)
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at hL
  rw [e2, hL, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun Z => ?_)
  have hN : ∀ u v : ℝ, u * (N⁻¹ * v) = N⁻¹ * (u * v) := fun u v => by ring
  simp only [srcS1, hΦ, hN]
  rw [integral_const_mul]
  simp only [N, Fintype.card_fin]
  push_cast
  field_simp

end TerminalFieldCoulomb.Hierarchy

