import Mathlib
import TerminalFieldCoulomb.Cube.CubeLqFamily

/-!
# Fixed-time a.e. bounds of the fluxes and sources by `H_k` (A75 item 3, abstract)

For a nonnegative integrable density `G` and a nonnegative bounded mark `w` with
`|∂_u w (z)·(0,c)| ≤ Λ w(z) ‖c‖`, every flux and source of the level-`k` weak equation is bounded a.e.
by a constant times `H_k = markedMarginal k m G w`:
`abs_obsMarginal_le_ae` (observables dominated by `c ∏ w`), `norm_fluxJ_le_ae_all`,
`abs_srcS1_le_ae`, `abs_srcS2_le_ae`, `abs_cubeDiffSrcSym_le_ae`.  The omitted-mass identity
`ae_markedMarginal_succ_eq`: `H_k(Z_k) = ∫ w(z) H_{k+1}(Z_k, z) dz` for the literal
`markedMarginal1` (it is the `hH` step of `norm_fluxJ_le_ae`).
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence
  TerminalFieldCoulomb.Glassey

variable {k m : ℕ}

/-- **Observables dominated by `c ∏ w` are bounded by `c H_k` a.e.** -/
theorem abs_obsMarginal_le_ae {G : PS (k + m) → ℝ} (hG : Integrable G) (hG0 : ∀ y, 0 ≤ G y)
    {w : Phase1 → ℝ} (hwm : Measurable w) (hw0 : ∀ z, 0 ≤ w z) {B : ℝ} (hwB : ∀ z, |w z| ≤ B)
    {u : (Fin k → Phase1) × (Fin m → Phase1) → ℝ} {c : ℝ}
    (hu : ∀ Z Z', |u (Z, Z')| ≤ c * ∏ j, w (Z' j)) :
    ∀ᵐ Z, |obsMarginal k m G u Z| ≤ c * markedMarginal k m G w Z := by
  have := sigmaFinite_volume_pi k
  have := sigmaFinite_volume_pi m
  set g' : PS (k + m) → ℝ := fun y => G y * ∏ j, w (omProj k m j y) with hg
  have hgm : Measurable fun y : PS (k + m) => ∏ j, w (omProj k m j y) :=
    Finset.measurable_prod _ fun j _ => hwm.comp (omProj k m j).continuous.measurable
  have hgi : Integrable g' := hG.mul_bdd (c := max B 1 ^ m) hgm.aestronglyMeasurable
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]
      exact abs_prod_le_of_card_le _ (le_max_right B 1) (by simp) fun j =>
        (hwB _).trans (le_max_left _ _))
  have hg0 : ∀ y, 0 ≤ ∏ j, w (omProj k m j y) := fun y => Finset.prod_nonneg fun _ _ => hw0 _
  set e := markSplit k m
  have he := measurePreserving_markSplit k m
  have hfib := ((he.symm _).integrable_comp_emb e.symm.measurableEmbedding |>.2 hgi).prod_right_ae
  filter_upwards [hfib] with Z hZ
  have hZ' : Integrable fun Z' : Fin m → Phase1 =>
      G ((markSplit k m).symm (Z, Z')) * ∏ j, w (Z' j) := by
    refine hZ.congr (ae_of_all _ fun Z' => ?_)
    simp only [hg, Function.comp_def, omProj_markSplit_symm]
  unfold obsMarginal markedMarginal
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hZ'.const_mul c) (ae_of_all _ fun Z' => ?_)
  have h0 := hG0 ((markSplit k m).symm (Z, Z'))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
  calc _ ≤ G ((markSplit k m).symm (Z, Z')) * (c * ∏ j, w (Z' j)) :=
        mul_le_mul_of_nonneg_left (hu Z Z') h0
    _ = _ := by ring

variable {ψ : Space → ℝ} {ζ a : ℝ}

/-- **The omitted-mass identity** for the literal `markedMarginal1`: for a.e. `Z_k`,
`z ↦ w z * H_{k+1}(Z_k, z)` is integrable and `H_k(Z_k) = ∫ w(z) H_{k+1}(Z_k, z) dz`. -/
theorem ae_markedMarginal_succ_eq {G : PS (k + (m + 1)) → ℝ} (hG : Integrable G)
    {w : Phase1 → ℝ} (hwm : Measurable w) {B : ℝ} (hwB : ∀ z, |w z| ≤ B) :
    ∀ᵐ Z, Integrable (fun z => w z * markedMarginal1 k m G w Z z) ∧
      markedMarginal k (m + 1) G w Z = ∫ z, w z * markedMarginal1 k m G w Z z := by
  have hg := integrable_first_weight (k := k) (m := m) hG hwm hwB
    (u := fun _ z => w z) (hwm.comp measurable_snd) (cu := B) (fun _ z => hwB z)
  filter_upwards [omInt_first_ae' (w := w) (u := fun _ z => w z) hg] with Z ⟨hZi, hZe⟩
  refine ⟨hZi, ?_⟩
  rw [← hZe, markedMarginal_eq_omInt]
  have : (fun y : PS (k + (m + 1)) => G y * ∏ j, w (omProj k (m + 1) j y)) =
      fun y => G y * (w (omProj k (m + 1) 0 y) *
        ∏ l ∈ Finset.univ.erase 0, w (omProj k (m + 1) l y)) := by
    funext y
    rw [← Finset.mul_prod_erase Finset.univ (fun l => w (omProj k (m + 1) l y))
      (Finset.mem_univ 0)]
  rw [this]

/-- The flux `J` is bounded by `K H_k` a.e., for every `m` (zero for `m = 0`). -/
theorem norm_fluxJ_le_ae_all {G : PS (k + m) → ℝ} (hG : Integrable G) (hG0 : ∀ y, 0 ≤ G y)
    {w : Phase1 → ℝ} (hwm : Measurable w) (hw0 : ∀ z, 0 ≤ w z) {B : ℝ} (hwB : ∀ z, |w z| ≤ B)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, ‖kLoc ψ ζ a x‖ ≤ K) :
    ∀ᵐ Z, ∀ i, ‖fluxJ ψ ζ a k m G w Z i‖ ≤ K * markedMarginal k m G w Z := by
  cases m with
  | zero =>
    refine ae_of_all _ fun Z i => ?_
    simp only [fluxJ, norm_zero]
    exact mul_nonneg hK0 (markedMarginal_nonneg k 0 hG0 hw0 Z)
  | succ m => exact norm_fluxJ_le_ae hG hG0 hwm hw0 hwB hK

/-- `|S₁| ≤ k Λ K H_k` a.e., where `|∂_u w · (0,c)| ≤ Λ w ‖c‖`. -/
theorem abs_srcS1_le_ae (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ) (ha : 0 < a)
    {G : PS (k + m) → ℝ} (hG : Integrable G) (hG0 : ∀ y, 0 ≤ G y) {w : Phase1 → ℝ}
    (hwm : Measurable w) (hDw : Continuous (fderiv ℝ w)) (hw0 : ∀ z, 0 ≤ w z) {B : ℝ}
    (hwB : ∀ z, |w z| ≤ B) (hDwB : ∀ z, ‖fderiv ℝ w z‖ ≤ B) {K Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hK : ∀ x, ‖kLoc ψ ζ a x‖ ≤ K)
    (hΛ : ∀ z (c : Space), |fderiv ℝ w z ((0 : Space), c)| ≤ Λ * w z * ‖c‖) :
    ∀ᵐ Z, |srcS1 ψ ζ a k m G w Z| ≤ k * Λ * K * markedMarginal k m G w Z := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  cases m with
  | zero =>
    refine ae_of_all _ fun Z => ?_
    simp only [srcS1, abs_zero]
    exact mul_nonneg (by positivity) (markedMarginal_nonneg k 0 hG0 hw0 Z)
  | succ m =>
    have hu : ∀ (Z : Fin k → Phase1) (Z' : Fin (m + 1) → Phase1),
        |s1Factor ψ ζ a k m w ((markSplit k (m + 1)).symm (Z, Z'))| ≤
          (k * Λ * K) * ∏ j, w (Z' j) := fun Z Z' => by
      unfold s1Factor
      simp only [omProj_markSplit_symm, retProj_markSplit_symm]
      rw [← Finset.mul_prod_erase Finset.univ (fun l => w (Z' l)) (Finset.mem_univ 0), abs_mul,
        abs_of_nonneg (Finset.prod_nonneg fun _ _ => hw0 _)]
      have hs : |∑ i, fderiv ℝ w (Z' 0) ((0 : Space), kLoc ψ ζ a ((Z' 0).1 - (Z i).1))| ≤
          k * Λ * K * w (Z' 0) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ _i : Fin k, Λ * w (Z' 0) * K := Finset.sum_le_sum fun i _ =>
              (hΛ _ _).trans (mul_le_mul_of_nonneg_left (hK _) (mul_nonneg hΛ0 (hw0 _)))
          _ = _ := by simp; ring
      calc _ ≤ (k * Λ * K * w (Z' 0)) * ∏ l ∈ Finset.univ.erase (0 : Fin (m + 1)), w (Z' l) :=
            mul_le_mul_of_nonneg_right hs (Finset.prod_nonneg fun _ _ => hw0 _)
        _ = _ := by ring
    have hmain := abs_obsMarginal_le_ae (k := k) (m := m + 1) hG hG0 hwm hw0 hwB
      (u := fun q => s1Factor ψ ζ a k m w ((markSplit k (m + 1)).symm q)) (c := k * Λ * K) hu
    filter_upwards [srcS1_eq_obs hψ hζ ha hG hwm hDw hwB hDwB hK, hmain] with Z h1 h2
    rw [h1, abs_mul, abs_of_nonneg (by positivity)]
    have hH := markedMarginal_nonneg k (m + 1) hG0 hw0 Z
    have hc : (((m + 1 : ℕ) : ℝ) / ((k + (m + 1) : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.le_add_left _ _
    have hc0 : 0 ≤ (((m + 1 : ℕ) : ℝ) / ((k + (m + 1) : ℕ) : ℝ)) := by positivity
    calc _ ≤ 1 * (k * Λ * K * markedMarginal k (m + 1) G w Z) :=
          mul_le_mul hc h2 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _

/-- `|S₂| ≤ m Λ K H_k` a.e. (`(m+2)(m+1)/(k+m+2) ≤ m+1 ≤ m+2` at level `m+2`). -/
theorem abs_srcS2_le_ae (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ) (ha : 0 < a)
    {G : PS (k + m) → ℝ} (hG : Integrable G) (hG0 : ∀ y, 0 ≤ G y) {w : Phase1 → ℝ}
    (hwm : Measurable w) (hDw : Continuous (fderiv ℝ w)) (hw0 : ∀ z, 0 ≤ w z) {B : ℝ}
    (hwB : ∀ z, |w z| ≤ B) (hDwB : ∀ z, ‖fderiv ℝ w z‖ ≤ B) {K Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hK : ∀ x, ‖kLoc ψ ζ a x‖ ≤ K)
    (hΛ : ∀ z (c : Space), |fderiv ℝ w z ((0 : Space), c)| ≤ Λ * w z * ‖c‖) :
    ∀ᵐ Z, |srcS2 ψ ζ a k m G w Z| ≤ m * Λ * K * markedMarginal k m G w Z := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  match m, G, hG, hG0 with
  | 0, G, hG, hG0 =>
    refine ae_of_all _ fun Z => ?_
    simp only [srcS2, abs_zero]
    exact mul_nonneg (by positivity) (markedMarginal_nonneg k 0 hG0 hw0 Z)
  | 1, G, hG, hG0 =>
    refine ae_of_all _ fun Z => ?_
    simp only [srcS2, abs_zero]
    exact mul_nonneg (by positivity) (markedMarginal_nonneg k 1 hG0 hw0 Z)
  | m + 2, G, hG, hG0 =>
    have hu : ∀ (Z : Fin k → Phase1) (Z' : Fin (m + 2) → Phase1),
        |(fun q : (Fin k → Phase1) × (Fin (m + 2) → Phase1) =>
          s2Factor ψ ζ a (m := m) w q.2) (Z, Z')| ≤ (Λ * K) * ∏ j, w (Z' j) := fun Z Z' => by
      simp only [s2Factor]
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, abs_mul, abs_mul,
        abs_of_nonneg (hw0 (Z' 1)), abs_of_nonneg (Finset.prod_nonneg fun (_ : Fin m) _ => hw0 _)]
      have h1 : |fderiv ℝ w (Z' 0) ((0 : Space), kLoc ψ ζ a ((Z' 0).1 - (Z' 1).1))| ≤
          Λ * w (Z' 0) * K :=
        (hΛ _ _).trans (mul_le_mul_of_nonneg_left (hK _) (mul_nonneg hΛ0 (hw0 _)))
      have h2 := hw0 (Z' 1)
      have h3 : 0 ≤ ∏ j : Fin m, w (Z' j.succ.succ) := Finset.prod_nonneg fun _ _ => hw0 _
      calc _ ≤ (Λ * w (Z' 0) * K) * w (Z' 1) * ∏ j : Fin m, w (Z' j.succ.succ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 h2) h3
        _ = _ := by simp only [Fin.succ_zero_eq_one]; ring
    have hmain := abs_obsMarginal_le_ae (k := k) (m := m + 2) hG hG0 hwm hw0 hwB
      (u := fun q => s2Factor ψ ζ a (m := m) w q.2) (c := Λ * K) hu
    filter_upwards [srcS2_eq_obs hψ hζ ha hG hwm hDw hwB hDwB hK, hmain] with Z h1 h2
    have hH := markedMarginal_nonneg k (m + 2) hG0 hw0 Z
    have hcpos : 0 < (((k + (m + 2) : ℕ) : ℝ)) := by positivity
    have hc : (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / ((k + (m + 2) : ℕ) : ℝ)) ≤
        ((m + 2 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hcpos]
      push_cast
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith [sq_nonneg ((m : ℝ)), mul_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 2) this]
    have hc0 : 0 ≤ (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / ((k + (m + 2) : ℕ) : ℝ)) := by
      positivity
    rw [h1, abs_mul, abs_of_nonneg hc0]
    calc _ ≤ ((m + 2 : ℕ) : ℝ) * (Λ * K * markedMarginal k (m + 2) G w Z) :=
          mul_le_mul hc h2 (abs_nonneg _) (by positivity)
      _ = _ := by push_cast; ring

/-- **The symmetrized diffusion source**: if `|S| ≤ cS w`, then `|cubeDiffSrcSym| ≤ m cS H_k` a.e.
(`(N-k) = m`, and `∫ w H_{k+1} = H_k`). -/
theorem abs_cubeDiffSrcSym_le_ae {G : PS (k + m) → ℝ} (hG : Integrable G) (hG0 : ∀ y, 0 ≤ G y)
    {w : Phase1 → ℝ} (hwm : Measurable w) (hw0 : ∀ z, 0 ≤ w z) {B : ℝ} (hwB : ∀ z, |w z| ≤ B)
    {S : Phase1 → ℝ} {cS : ℝ} (hcS : 0 ≤ cS) (hS : ∀ z, |S z| ≤ cS * w z) :
    ∀ᵐ Z, |cubeDiffSrcSym k m G w S Z| ≤ m * cS * markedMarginal k m G w Z := by
  match m, G, hG, hG0 with
  | 0, G, hG, hG0 =>
    refine ae_of_all _ fun Z => ?_
    simp only [cubeDiffSrcSym, abs_zero]
    exact mul_nonneg (by positivity) (markedMarginal_nonneg k 0 hG0 hw0 Z)
  | m + 1, G, hG, hG0 =>
    filter_upwards [ae_markedMarginal_succ_eq (k := k) (m := m) hG hwm hwB] with Z ⟨hZi, hZe⟩
    simp only [cubeDiffSrcSym]
    have hint : ‖∫ z, markedMarginal1 k m G w Z z * S z‖ ≤
        ∫ z, cS * (w z * markedMarginal1 k m G w Z z) := by
      refine norm_integral_le_of_norm_le (hZi.const_mul cS) (ae_of_all _ fun z => ?_)
      have h1 := markedMarginal1_nonneg hG0 hw0 Z z
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
      calc _ ≤ markedMarginal1 k m G w Z z * (cS * w z) := mul_le_mul_of_nonneg_left (hS z) h1
        _ = _ := by ring
    rw [integral_const_mul, ← hZe] at hint
    rw [abs_mul, abs_of_nonneg (by positivity)]
    push_cast
    calc _ ≤ ((m : ℝ) + 1) * (cS * markedMarginal k (m + 1) G w Z) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = _ := by ring

end TerminalFieldCoulomb.Cube
