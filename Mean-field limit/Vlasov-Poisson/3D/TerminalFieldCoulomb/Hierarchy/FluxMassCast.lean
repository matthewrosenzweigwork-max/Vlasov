import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarginalWeightUnif
import TerminalFieldCoulomb.Hierarchy.LqInstance
import TerminalFieldCoulomb.Hierarchy.MarkedSymm
import TerminalFieldCoulomb.Hierarchy.LqWeightPieces

/-!
# Uniform weighted flux masses at a general level (`hier_smooth_regularity`;
the corresponding source passage, the corresponding source passage; A43(b), A51(c), A52(3))

For one `N`-particle system at a level `k + m = N` (all `m`, including the edge levels `m = 0`,
where `J = S₁ = S₂ = S₃ = 0`, and `m = 1`, where `S₂ = 0`):

* `lintegral_polyWeight_fluxJ_le`, `lintegral_polyWeight_srcS1_le`, `lintegral_polyWeight_srcS2_le`,
  `lintegral_polyWeight_srcS3Bound_le`: the `(1 + ‖Z‖)^p`-weighted mass of `J_i, S₁, S₂` and of the
  `S₃` majorant is at most `c ∫ (1 + ‖y‖)^p |G|`, `c` depending only on `K_L`, `B`, `b`, `m`, `p`.
* `lintegral_polyWeight_fluxC_le` (`|C_i| ≤ 2b H_k`), `lintegral_polyWeight_omSource_clip_le`
  (`|S₃| ≤` its majorant), both almost everywhere.
* `flux_polyWeight_at`: integrable weighted norms with explicit bounds at one time.
* `flux_polyWeight_unif_cast`: the constants `d_J, d_C, d_B` come BEFORE `r`; the bounds hold for
  every `r` (time-clamped data), with the omitted mass from `zetaAux_density_polyWeight_unif`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

section Generic

variable {k : ℕ} {ψ : Space → ℝ} {ζ a : ℝ}

theorem lintegral_polyWeight_fluxJ_le {K : ℝ} (hK : ∀ x, ‖kLoc ψ ζ a x‖ ≤ K) (B : ℝ) (m p : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (G : PS (k + m) → ℝ), Measurable G → ∀ {w : Phase1 → ℝ},
      (∀ z, |w z| ≤ B) → ∀ i,
        ∫⁻ Z, ENNReal.ofReal ((1 + ‖Z‖) ^ p) * ‖fluxJ ψ ζ a k m G w Z i‖ₑ ≤
          ENNReal.ofReal c * ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) * ‖G y‖ₑ := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  cases m with
  | zero => exact ⟨0, le_rfl, fun G _ w _ i => by simp [fluxJ]⟩
  | succ m =>
    refine ⟨|B| * K * |B| ^ m, by positivity, fun G hG w hw i => ?_⟩
    rw [ENNReal.ofReal_mul (by positivity)]
    refine lintegral_polyWeight_of_omitted_bound (F := fun Z => fluxJ ψ ζ a k (m + 1) G w Z i) hG
      (fun Zk => (enorm_fluxJ_le hK G hw Zk i).trans ?_) p
    rw [mul_assoc]
    gcongr
    exact lintegral_enorm_markedMarginal1_le hG hw Zk

theorem lintegral_polyWeight_srcS1_le {K : ℝ} (hK : ∀ x, ‖kLoc ψ ζ a x‖ ≤ K) {B : ℝ} (hB : 0 ≤ B)
    (m p : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (G : PS (k + m) → ℝ), Measurable G → ∀ {w : Phase1 → ℝ},
      (∀ z, |w z| ≤ B) → (∀ z, ‖fderiv ℝ w z‖ ≤ B) →
        ∫⁻ Z, ENNReal.ofReal ((1 + ‖Z‖) ^ p) * ‖srcS1 ψ ζ a k m G w Z‖ₑ ≤
          ENNReal.ofReal c * ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) * ‖G y‖ₑ := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  cases m with
  | zero => exact ⟨0, le_rfl, fun G _ w _ _ => by simp [srcS1]⟩
  | succ m =>
    refine ⟨k * (B * K) * |B| ^ m, by positivity, fun G hG w hw hDw => ?_⟩
    rw [ENNReal.ofReal_mul (by positivity)]
    refine lintegral_polyWeight_of_omitted_bound (F := fun Z => srcS1 ψ ζ a k (m + 1) G w Z) hG
      (fun Zk => (enorm_srcS1_le hK G hDw Zk).trans ?_) p
    rw [mul_assoc]
    gcongr
    exact lintegral_enorm_markedMarginal1_le hG hw Zk

theorem lintegral_polyWeight_srcS2_le {K : ℝ} (hK : ∀ x, ‖kLoc ψ ζ a x‖ ≤ K) {B : ℝ} (hB : 0 ≤ B)
    (m p : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (G : PS (k + m) → ℝ), Measurable G → ∀ {w : Phase1 → ℝ},
      (∀ z, |w z| ≤ B) → (∀ z, ‖fderiv ℝ w z‖ ≤ B) →
        ∫⁻ Z, ENNReal.ofReal ((1 + ‖Z‖) ^ p) * ‖srcS2 ψ ζ a k m G w Z‖ₑ ≤
          ENNReal.ofReal c * ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) * ‖G y‖ₑ := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  match m with
  | 0 => exact ⟨0, le_rfl, fun G _ w _ _ => by simp [srcS2]⟩
  | 1 => exact ⟨0, le_rfl, fun G _ w _ _ => by simp [srcS2]⟩
  | m + 2 =>
    refine ⟨(m + 2) * (B * K * B) * |B| ^ m, by positivity, fun G hG w hw hDw => ?_⟩
    rw [ENNReal.ofReal_mul (by positivity)]
    refine lintegral_polyWeight_of_omitted_bound (F := fun Z => srcS2 ψ ζ a k (m + 2) G w Z) hG
      (fun Zk => (enorm_srcS2_le hK G hw hDw Zk).trans ((mul_le_mul' le_rfl
        (lintegral_enorm_markedMarginal2_le hG hw Zk)).trans (le_of_eq (mul_assoc _ _ _).symm))) p

theorem lintegral_polyWeight_srcS3Bound_le {bB B : ℝ} (hB : 0 ≤ B) (m p : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (G : PS (k + m) → ℝ), Measurable G → ∀ {w : Phase1 → ℝ},
      (∀ z, |w z| ≤ B) → (∀ z, ‖fderiv ℝ w z‖ ≤ B) → ∀ {bs : ℝ}, |bs| ≤ bB →
        ∫⁻ Z, ENNReal.ofReal ((1 + ‖Z‖) ^ p) * ‖srcS3Bound k bs m G w Z‖ₑ ≤
          ENNReal.ofReal c * ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) * ‖G y‖ₑ := by
  cases m with
  | zero => exact ⟨0, le_rfl, fun G _ w _ _ bs _ => by simp [srcS3Bound]⟩
  | succ m =>
    refine ⟨2 * (m + 1) * max bB 0 * B * |B| ^ m, by positivity, fun G hG w hw hDw bs hbs => ?_⟩
    rw [ENNReal.ofReal_mul (by positivity)]
    refine lintegral_polyWeight_of_omitted_bound (F := fun Z => srcS3Bound k bs (m + 1) G w Z) hG
      (fun Zk => (enorm_srcS3Bound_le bs G hDw Zk).trans ((mul_le_mul'
        (ENNReal.ofReal_le_ofReal (by gcongr; exact hbs.trans (le_max_left _ _)))
        (lintegral_enorm_markedMarginal1_le hG hw Zk)).trans (le_of_eq (mul_assoc _ _ _).symm))) p

end Generic

section GenericAe

variable {k : ℕ} {ψ : Space → ℝ} {ξ : ℝ → ℝ} {a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}

theorem lintegral_polyWeight_fluxC_le (hξ : IsClipProfile ξ) {m : ℕ} {G : PS (k + m) → ℝ}
    (hGm : Measurable G) (hG : Integrable G) (hG0 : ∀ y, 0 ≤ G y) {w : Phase1 → ℝ}
    (hwm : Measurable w) (hw0 : ∀ z, 0 ≤ w z) {B : ℝ} (hwB : ∀ z, |w z| ≤ B) {s bB : ℝ}
    (hbs : 0 < b s) (hbB : b s ≤ bB) (p : ℕ) (i : Fin k) :
    ∫⁻ Z, ENNReal.ofReal ((1 + ‖Z‖) ^ p) * ‖fluxC ψ ξ a b E s G w Z i‖ₑ ≤
      ENNReal.ofReal (2 * bB * |B| ^ m) * ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) * ‖G y‖ₑ := by
  have hbB0 : 0 ≤ bB := hbs.le.trans hbB
  calc _ ≤ ∫⁻ Z, ENNReal.ofReal (2 * bB) *
        (ENNReal.ofReal ((1 + ‖Z‖) ^ p) * ‖markedMarginal k m G w Z‖ₑ) := by
        refine lintegral_mono_ae ?_
        filter_upwards [norm_fluxC_le_ae (ψ := ψ) (a := a) (E := E) hξ hG hG0 hwm hw0 hwB hbs i]
          with Z hZ
        rw [mul_left_comm]
        gcongr
        have hH := markedMarginal_nonneg k m hG0 hw0 Z
        rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg hH,
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hZ.trans (mul_le_mul_of_nonneg_right
          (by linarith) hH))
    _ = ENNReal.ofReal (2 * bB) * ∫⁻ Z, ENNReal.ofReal ((1 + ‖Z‖) ^ p) *
        ‖markedMarginal k m G w Z‖ₑ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := (mul_le_mul' le_rfl (lintegral_polyWeight_markedMarginal_le hGm hwB p)).trans
        (le_of_eq (by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]))

theorem lintegral_polyWeight_omSource_clip_le (hξ : IsClipProfile ξ) {m : ℕ}
    {G : PS (k + m) → ℝ} (hG : Integrable G) (hG0 : ∀ y, 0 ≤ G y)
    (hsym : ∀ (σ : Equiv.Perm (Fin (k + m))) {h : PS (k + m) → ℝ}, Measurable h →
      (∃ c, ∀ y, |h y| ≤ c) → ∫ y, G y * h (relabel σ y) = ∫ y, G y * h y)
    {w : Phase1 → ℝ} (hwm : Measurable w) (hw0 : ∀ z, 0 ≤ w z) {B : ℝ}
    (hwB : ∀ z, |w z| ≤ B) (hDwB : ∀ z, ‖fderiv ℝ w z‖ ≤ B) {s : ℝ} (hbs : 0 < b s) (p : ℕ) :
    ∫⁻ Z, ENNReal.ofReal ((1 + ‖Z‖) ^ p) *
        ‖omSource G w (fun j y => clipTerm ψ ξ a b E (k + m) s y.1 (Fin.natAdd k j)) Z‖ₑ ≤
      ∫⁻ Z, ENNReal.ofReal ((1 + ‖Z‖) ^ p) * ‖srcS3Bound k (b s) m G w Z‖ₑ := by
  refine lintegral_mono_ae ?_
  filter_upwards [abs_omSource_clip_le_ae (ψ := ψ) (a := a) (E := E) hξ hG hG0 hsym hwm hw0 hwB
    hDwB hbs] with Z hZ
  gcongr
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hZ.trans (le_abs_self _))

end GenericAe


/-- Conversion helper: `∫⁻ (1 + ‖Z‖)^p ‖f‖ₑ ≤ c · X` with `X ≤ C_G` gives integrability of the
weighted norm and `∫ (1 + ‖Z‖)^p ‖f‖ ≤ c · max C_G 0`. -/
theorem polyWeight_bound_of_lintegral_mul {k : ℕ} {V : Type*} [NormedAddCommGroup V]
    {f : (Fin k → Phase1) → V} (hf : AEStronglyMeasurable f) {p : ℕ} {c CG : ℝ} (hc : 0 ≤ c)
    {X : ℝ≥0∞} (hX : X ≤ ENNReal.ofReal CG)
    (h : ∫⁻ Z, ENNReal.ofReal ((1 + ‖Z‖) ^ p) * ‖f Z‖ₑ ≤ ENNReal.ofReal c * X) :
    Integrable (fun Z => (1 + ‖Z‖) ^ p * ‖f Z‖) ∧
      ∫ Z, (1 + ‖Z‖) ^ p * ‖f Z‖ ≤ c * max CG 0 := by
  refine integrable_polyWeight_of_lintegral_le hf (by positivity) (h.trans ?_)
  rw [ENNReal.ofReal_mul hc]
  gcongr
  exact hX.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))

section AtTime

variable {k m : ℕ} {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}

/-- **Weighted flux masses at one time** for an abstract density `G` on `PS (k + m)` and mark `w`,
from the generic omitted-mass constants `c_J, c₁, c₂, c₃` and a weighted mass bound `C_G` of `G`. -/
theorem flux_polyWeight_at (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ)
    (ha : 0 < a) (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hE : Continuous (uncurry E))
    {G : PS (k + m) → ℝ} (hGm : Measurable G) (hGi : Integrable G) (hG0 : ∀ y, 0 ≤ G y)
    (hsym : ∀ (σ : Equiv.Perm (Fin (k + m))) {h : PS (k + m) → ℝ}, Measurable h →
      (∃ c, ∀ y, |h y| ≤ c) → ∫ y, G y * h (relabel σ y) = ∫ y, G y * h y)
    {w : Phase1 → ℝ} (hwc : Continuous w) (hDwc : Continuous (fderiv ℝ w)) (hw0 : ∀ z, 0 ≤ w z)
    {B : ℝ} (hwB : ∀ z, |w z| ≤ B) (hDwB : ∀ z, ‖fderiv ℝ w z‖ ≤ B) {s bB : ℝ}
    (hbB : b s ≤ bB) {p : ℕ} {CG : ℝ}
    (hGs : ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) * ‖G y‖ₑ ≤ ENNReal.ofReal CG)
    {cJ c1 c2 c3 : ℝ} (hcJ0 : 0 ≤ cJ) (hc10 : 0 ≤ c1) (hc20 : 0 ≤ c2) (hc30 : 0 ≤ c3)
    (hcJ : ∀ i, ∫⁻ Z, ENNReal.ofReal ((1 + ‖Z‖) ^ p) * ‖fluxJ ψ ζ a k m G w Z i‖ₑ ≤
      ENNReal.ofReal cJ * ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) * ‖G y‖ₑ)
    (hc1 : ∫⁻ Z, ENNReal.ofReal ((1 + ‖Z‖) ^ p) * ‖srcS1 ψ ζ a k m G w Z‖ₑ ≤
      ENNReal.ofReal c1 * ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) * ‖G y‖ₑ)
    (hc2 : ∫⁻ Z, ENNReal.ofReal ((1 + ‖Z‖) ^ p) * ‖srcS2 ψ ζ a k m G w Z‖ₑ ≤
      ENNReal.ofReal c2 * ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) * ‖G y‖ₑ)
    (hc3 : ∫⁻ Z, ENNReal.ofReal ((1 + ‖Z‖) ^ p) * ‖srcS3Bound k (b s) m G w Z‖ₑ ≤
      ENNReal.ofReal c3 * ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) * ‖G y‖ₑ) :
    (∀ i, Integrable (fun Z => (1 + ‖Z‖) ^ p * ‖fluxJ ψ ζ a k m G w Z i‖) ∧
        ∫ Z, (1 + ‖Z‖) ^ p * ‖fluxJ ψ ζ a k m G w Z i‖ ≤ cJ * max CG 0) ∧
      (∀ i, Integrable (fun Z => (1 + ‖Z‖) ^ p * ‖fluxC ψ ξ a b E s G w Z i‖) ∧
        ∫ Z, (1 + ‖Z‖) ^ p * ‖fluxC ψ ξ a b E s G w Z i‖ ≤ 2 * bB * |B| ^ m * max CG 0) ∧
      (Integrable (fun Z => (1 + ‖Z‖) ^ p * ‖srcS1 ψ ζ a k m G w Z + srcS2 ψ ζ a k m G w Z +
          omSource G w (fun j y => clipTerm ψ ξ a b E (k + m) s y.1 (Fin.natAdd k j)) Z‖) ∧
        ∫ Z, (1 + ‖Z‖) ^ p * ‖srcS1 ψ ζ a k m G w Z + srcS2 ψ ζ a k m G w Z +
          omSource G w (fun j y => clipTerm ψ ξ a b E (k + m) s y.1 (Fin.natAdd k j)) Z‖ ≤
            (c1 + c2 + c3) * max CG 0) := by
  have hbB0 : 0 ≤ bB := (hbpos s).le.trans hbB
  have hGm' : Measurable fun q : ℝ × PS (k + m) => (fun _ : ℝ => G) q.1 q.2 :=
    hGm.comp measurable_snd
  have hwm' : Measurable fun q : ℝ × Phase1 => (fun _ : ℝ => w) q.1 q.2 :=
    hwc.measurable.comp measurable_snd
  have hDw' : Continuous fun q : ℝ × Phase1 => fderiv ℝ ((fun _ : ℝ => w) q.1) q.2 :=
    hDwc.comp continuous_snd
  have hsl : Measurable fun Z : Fin k → Phase1 => ((0 : ℝ), Z) :=
    measurable_const.prodMk measurable_id
  have hJm : ∀ i, Measurable fun Z => fluxJ ψ ζ a k m G w Z i := fun i => by
    have h2 := (meas_fluxJ_gen (Gc := fun _ => G) (wc := fun _ => w) hψ hζ ha m hGm' hwm' i).comp hsl
    simpa only [Function.comp_def] using h2
  have hCm : ∀ i, Measurable fun Z => fluxC ψ ξ a b E s G w Z i := fun i => by
    have h2 := (measurable_fluxC_joint (sc := fun _ => s) (Gc := fun _ => G) (wc := fun _ => w) hξ hψ
      ha hb hbpos hE continuous_const hGm' hwm' i).comp hsl
    simpa only [Function.comp_def] using h2
  have hS1m : Measurable fun Z => srcS1 ψ ζ a k m G w Z := by
    have h2 := (meas_srcS1_gen (Gc := fun _ => G) (wc := fun _ => w) hψ hζ ha m hGm' hwm' hDw').comp hsl
    simpa only [Function.comp_def] using h2
  have hS2m : Measurable fun Z => srcS2 ψ ζ a k m G w Z := by
    have h2 := (meas_srcS2_gen (Gc := fun _ => G) (wc := fun _ => w) hψ hζ ha m hGm' hwm' hDw').comp hsl
    simpa only [Function.comp_def] using h2
  have hS3m : Measurable fun Z => omSource G w
      (fun j y => clipTerm ψ ξ a b E (k + m) s y.1 (Fin.natAdd k j)) Z := by
    have h2 := (measurable_omSource_joint (sc := fun _ => s) (Gc := fun _ => G) (wc := fun _ => w) hξ
      hψ ha hb hbpos hE continuous_const hGm' hwm' hDw').comp hsl
    simpa only [Function.comp_def] using h2
  have hwt : Measurable fun Z : Fin k → Phase1 => ENNReal.ofReal ((1 + ‖Z‖) ^ p) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.add measurable_norm).pow_const p)
  refine ⟨fun i => polyWeight_bound_of_lintegral_mul (hJm i).aestronglyMeasurable hcJ0 hGs (hcJ i),
    fun i => polyWeight_bound_of_lintegral_mul (hCm i).aestronglyMeasurable (by positivity) hGs
      (lintegral_polyWeight_fluxC_le hξ hGm hGi hG0 hwc.measurable hw0 hwB (hbpos s) hbB p i),
    polyWeight_bound_of_lintegral_mul ((hS1m.add hS2m).add hS3m).aestronglyMeasurable
      (by positivity) hGs ?_⟩
  have e3 := (lintegral_polyWeight_omSource_clip_le (ψ := ψ) (a := a) (E := E) hξ hGi hG0 hsym
    hwc.measurable hw0 hwB hDwB (hbpos s) p).trans hc3
  calc _ ≤ ∫⁻ Z, (ENNReal.ofReal ((1 + ‖Z‖) ^ p) * ‖srcS1 ψ ζ a k m G w Z‖ₑ +
        ENNReal.ofReal ((1 + ‖Z‖) ^ p) * ‖srcS2 ψ ζ a k m G w Z‖ₑ) +
        ENNReal.ofReal ((1 + ‖Z‖) ^ p) * ‖omSource G w
          (fun j y => clipTerm ψ ξ a b E (k + m) s y.1 (Fin.natAdd k j)) Z‖ₑ := by
        refine lintegral_mono fun Z => ?_
        simp only [Pi.add_apply]
        rw [← mul_add, ← mul_add]
        gcongr
        exact (enorm_add_le _ _).trans (add_le_add (enorm_add_le _ _) le_rfl)
    _ = (∫⁻ Z, ENNReal.ofReal ((1 + ‖Z‖) ^ p) * ‖srcS1 ψ ζ a k m G w Z‖ₑ) +
        (∫⁻ Z, ENNReal.ofReal ((1 + ‖Z‖) ^ p) * ‖srcS2 ψ ζ a k m G w Z‖ₑ) +
        ∫⁻ Z, ENNReal.ofReal ((1 + ‖Z‖) ^ p) * ‖omSource G w
          (fun j y => clipTerm ψ ξ a b E (k + m) s y.1 (Fin.natAdd k j)) Z‖ₑ := by
        have m1 : Measurable fun Z : Fin k → Phase1 =>
            ENNReal.ofReal ((1 + ‖Z‖) ^ p) * ‖srcS1 ψ ζ a k m G w Z‖ₑ := hwt.mul hS1m.enorm
        have m12 : Measurable fun Z : Fin k → Phase1 =>
            ENNReal.ofReal ((1 + ‖Z‖) ^ p) * ‖srcS1 ψ ζ a k m G w Z‖ₑ +
              ENNReal.ofReal ((1 + ‖Z‖) ^ p) * ‖srcS2 ψ ζ a k m G w Z‖ₑ :=
          m1.add (hwt.mul hS2m.enorm)
        rw [lintegral_add_left m12, lintegral_add_left m1]
    _ ≤ ENNReal.ofReal c1 * (∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) * ‖G y‖ₑ) +
          ENNReal.ofReal c2 * (∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) * ‖G y‖ₑ) +
          ENNReal.ofReal c3 * (∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) * ‖G y‖ₑ) :=
        add_le_add (add_le_add hc1 hc2) e3
    _ = _ := by
        rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add hc10 hc20,
          ← ENNReal.ofReal_add (by positivity) hc30]

end AtTime

section Concrete

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}

/-- **Uniform weighted flux masses at a general level `k + m = N`** (`hier_smooth_regularity`, the corresponding source passage, the corresponding source passage). For the time-clamped level-cast data of one
`N`-particle system there are constants `d_J, d_C, d_B` (depending on `p`, `B`, `T` and the data,
NOT on `r`) such that for EVERY `r` the `(1 + ‖Z‖)^p`-weighted masses of `‖J_i‖`, `‖C_i‖` and
`|S₁ + S₂ + S₃|` are finite and bounded by them. The edge levels `m = 0` (`J = S₁ = S₂ = S₃ = 0`)
and `m = 1` (`S₂ = 0`) are included. -/
theorem flux_polyWeight_unif_cast [IsProbabilityMeasure P] {N : ℕ} (k m : ℕ) (hkm : k + m = N)
    {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) (hζ : 0 < ζ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
    (hE : IsC1SpaceField E DE) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (ν : ℝ)
    {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N)
      (noiseVec N ν) Y₀ (fun _ => ⊤) Y)
    {G₀ : PS N → ℝ} (hG₀ : ContDiff ℝ 2 G₀) (hG₀s : HasCompactSupport G₀)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (G₀ y))
    (hG₀σ : ∀ (σ : Equiv.Perm (Fin N)) y, G₀ (relabel σ y) = G₀ y) {T : ℝ} (hT : 0 ≤ T)
    (Ψ : ℝ → Ω → PS N ≃ₜ PS N)
    (hΨ : ∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
        (noiseVec N ν) (fun s => W' s ω) y t) = y)
    (hjm : ∀ t, 0 ≤ t → Measurable fun p : Ω × PS N => Ψ t p.1 p.2)
    (h0 : ∀ s z, 0 ≤ auxDens P G₀ Ψ s z)
    (hmass : ∀ s, 0 ≤ s → Measurable (auxDens P G₀ Ψ s) ∧ Integrable (auxDens P G₀ Ψ s) ∧
        ∫ z, auxDens P G₀ Ψ s z = 1)
    (hdens : ∀ s, 0 ≤ s → ∀ h : PS N → ℝ, Measurable h → (∃ c, ∀ y, |h y| ≤ c) →
        ∫ ω, h (Y s ω) ∂P = ∫ z, auxDens P G₀ Ψ s z * h z)
    {w : ℝ → Phase1 → ℝ} (hw : HRS.IsC12On T univ w)
    (hw0 : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ w s z) {B : ℝ} (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B)
    (hDwB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ B) (p : ℕ) :
    ∃ dJ dC dB : ℝ, ∀ r : ℝ,
      (∀ i, Integrable (fun Z => (1 + ‖Z‖) ^ p *
          ‖fluxJ ψ ζ a k m (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z))
            (w (tclamp T r)) Z i‖) ∧
        ∫ Z, (1 + ‖Z‖) ^ p * ‖fluxJ ψ ζ a k m (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z))
            (w (tclamp T r)) Z i‖ ≤ dJ) ∧
      (∀ i, Integrable (fun Z => (1 + ‖Z‖) ^ p *
          ‖fluxC ψ ξ a b E (tclamp T r) (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z))
            (w (tclamp T r)) Z i‖) ∧
        ∫ Z, (1 + ‖Z‖) ^ p * ‖fluxC ψ ξ a b E (tclamp T r)
            (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r)) Z i‖ ≤ dC) ∧
      (Integrable (fun Z => (1 + ‖Z‖) ^ p *
          ‖srcS1 ψ ζ a k m (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r)) Z +
            srcS2 ψ ζ a k m (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z))
              (w (tclamp T r)) Z +
            omSource (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r))
              (fun j y => clipTerm ψ ξ a b E (k + m) (tclamp T r) y.1 (Fin.natAdd k j)) Z‖) ∧
        ∫ Z, (1 + ‖Z‖) ^ p *
          ‖srcS1 ψ ζ a k m (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r)) Z +
            srcS2 ψ ζ a k m (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z))
              (w (tclamp T r)) Z +
            omSource (fun z => auxDens P G₀ Ψ (tclamp T r) (castPS hkm z)) (w (tclamp T r))
              (fun j y => clipTerm ψ ξ a b E (k + m) (tclamp T r) y.1 (Fin.natAdd k j)) Z‖ ≤ dB) := by
  subst hkm
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hwB 0 h0T 0)
  obtain ⟨K, -, hK⟩ := exists_norm_kLoc_le hψ hζ ha
  obtain ⟨bB, hbB'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).image_of_continuousOn
    hb.continuousOn |>.bddAbove
  have hbB : ∀ s ∈ Icc 0 T, b s ≤ bB := fun s hs => hbB' ⟨s, hs, rfl⟩
  obtain ⟨M₀, hM₀⟩ := hG₀.continuous.bounded_above_of_compact_support hG₀s
  obtain ⟨R, hR0, hRsupp⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ y, G₀ y ≠ 0 → ‖y‖ ≤ R := by
    obtain ⟨R, hR⟩ := hG₀s.isCompact.isBounded.exists_norm_le
    exact ⟨max R 0, le_max_right _ _, fun y hy =>
      (hR y (subset_tsupport _ hy)).trans (le_max_left _ _)⟩
  obtain ⟨CG, hCG⟩ := zetaAux_density_polyWeight_unif (P := P) hW' hψ hξ hζ ha hb hbpos
    hE.toIsLipSpaceField hEM ν hG₀.continuous.measurable (M₀ := M₀)
    (fun y => by simpa [Real.norm_eq_abs] using hM₀ y) hR0 hRsupp hT p
  obtain ⟨cJ, hcJ0, hcJ⟩ := lintegral_polyWeight_fluxJ_le (ψ := ψ) (ζ := ζ) (a := a) (k := k) hK B m p
  obtain ⟨c1, hc10, hc1⟩ := lintegral_polyWeight_srcS1_le (ψ := ψ) (ζ := ζ) (a := a) (k := k) hK hB0 m p
  obtain ⟨c2, hc20, hc2⟩ := lintegral_polyWeight_srcS2_le (ψ := ψ) (ζ := ζ) (a := a) (k := k) hK hB0 m p
  obtain ⟨c3, hc30, hc3⟩ := lintegral_polyWeight_srcS3Bound_le (k := k) (bB := bB) hB0 m p
  refine ⟨cJ * max CG 0, 2 * bB * |B| ^ m * max CG 0, (c1 + c2 + c3) * max CG 0, fun r => ?_⟩
  have hs : tclamp T r ∈ Icc 0 T := tclamp_mem hT r
  have hGm := (hmass _ hs.1).1
  have hbs : |b (tclamp T r)| ≤ bB := by rw [abs_of_pos (hbpos _)]; exact hbB _ hs
  exact flux_polyWeight_at hψ hξ hζ ha hb hbpos hE.continuous hGm (hmass _ hs.1).2.1 (h0 _)
    (fun σ {h} hh ⟨c, hc⟩ => zetaAux_density_relabel hW' hae hψ hξ hζ ha hb hbpos
      hE.toIsLipSpaceField (hY₀ 0) hY hG₀.continuous.measurable hlaw hG₀σ hs.1
      (hdens _ hs.1) σ hh hc)
    (isC12On_continuous_slice hw hs) (isC12On_continuous_fderiv_slice hw hs) (hw0 _ hs)
    (hwB _ hs) (hDwB _ hs) (hbB _ hs) (hCG hs (Ψ _) (hΨ _ hs.1) (hjm _ hs.1)) hcJ0 hc10 hc20 hc30
    (hcJ _ hGm (hwB _ hs)) (hc1 _ hGm (hwB _ hs) (hDwB _ hs)) (hc2 _ hGm (hwB _ hs) (hDwB _ hs))
    (hc3 _ hGm (hwB _ hs) (hDwB _ hs) hbs)

end Concrete

end TerminalFieldCoulomb.Hierarchy
