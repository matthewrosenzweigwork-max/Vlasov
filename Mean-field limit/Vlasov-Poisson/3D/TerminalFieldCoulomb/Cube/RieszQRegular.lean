import Mathlib
import TerminalFieldCoulomb.Cube.RieszIdentity
import TerminalFieldCoulomb.Cube.RieszQBound

/-!
# Regularity of `Q^j_{s,t}` and the `L^p` form of `(cube:Riesz)` (manuscript the corresponding source passage, the corresponding source passage)

`Q^j ∈ C¹(ℝ³)` with `Q^j`, `∂_jQ^j` bounded and integrable (`rieszQ_apply_regular`), hence
`Q^j ∈ L^p` (`memLp_rieszQ_apply`).  With `cube_riesz_C1_bridge` and `cube_riesz_identity` this gives
`(T_{s,t}c)^ℓ = -∑_j T_j(Q^j)` almost everywhere, `T_j` the bounded `L^p` extension of
`(∂_jK^ℓ) ∗ ·` (`cube_riesz_ae`).  The statement `cube_riesz_repr` combines this with
`cube_riesz_Q_bound` and `cube_multiplier`: for each component `ℓ`,
`‖(T_{s,t}c)^ℓ‖_p ≤ 3Cp · C_Tτ A^{1-1/p} (N⁻¹ ∑ᵢ |cᵢ|^p)^{1/p}`, under the single occupation
hypothesis `N⁻¹ ∑ᵢ wᵢ ≤ A` (sup form of `A_{s,t} ≤ 2C₁`).  Also exported:
`integrable_Kc_mul_fderiv_rieszQ` (A2) and `aestronglyMeasurable_rieszT` (A4).
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed
  TerminalFieldCoulomb.Glassey

section Expectation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem abs_expect_shift_le {g : Ω → ℝ} {A : ℝ} (hgb : ∀ ω, |g ω| ≤ A)
    {Y : Ω → Space} {θ : Space → ℝ} {M : ℝ}
    (hθb : ∀ z, |θ z| ≤ M) (z : Space) : |∫ ω, g ω * θ (z - Y ω) ∂P| ≤ A * M := by
  have h := norm_integral_le_of_norm_le_const (μ := P) (C := A * M)
    (f := fun ω => g ω * θ (z - Y ω)) (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hgb ω) (hθb _) (abs_nonneg _) ((abs_nonneg _).trans (hgb ω)))
  simpa [Real.norm_eq_abs] using h

theorem integrable_expect_shift {g : Ω → ℝ} (hg : Measurable g) {A : ℝ}
    (hgb : ∀ ω, |g ω| ≤ A) {Y : Ω → Space} (hY : Measurable Y) {θ : Space → ℝ}
    (hθc : Continuous θ) (hθi : Integrable θ) :
    Integrable (fun z => ∫ ω, g ω * θ (z - Y ω) ∂P) := by
  set F : Space × Ω → ℝ := fun p => g p.2 * θ (p.1 - Y p.2) with hF
  have hFm : Measurable F := (hg.comp measurable_snd).mul
    (hθc.measurable.comp (measurable_fst.sub (hY.comp measurable_snd)))
  have hFi : Integrable F ((volume : Measure Space).prod P) := by
    rw [integrable_prod_iff' hFm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun ω => (hθi.comp_sub_right (Y ω)).const_mul (g ω), ?_⟩
    refine Integrable.mono' (integrable_const (A * ∫ z, |θ z|))
      hFm.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [hF, norm_mul, Real.norm_eq_abs]
    rw [integral_const_mul, integral_sub_right_eq_self (fun z => |θ z|) (Y ω)]
    exact mul_le_mul_of_nonneg_right (hgb ω) (integral_nonneg fun _ => abs_nonneg _)
  exact hFi.integral_prod_left

theorem fderiv_expect_shift_apply {g : Ω → ℝ} (hg : Measurable g) {A : ℝ}
    (hgb : ∀ ω, |g ω| ≤ A) {Y : Ω → Space} (hY : Measurable Y) {θ : Space → ℝ}
    (hθ : ContDiff ℝ 1 θ) {M M₁ : ℝ} (hθb : ∀ z, |θ z| ≤ M) (hθ1 : ∀ z, ‖fderiv ℝ θ z‖ ≤ M₁)
    (z v : Space) :
    fderiv ℝ (fun z => ∫ ω, g ω * θ (z - Y ω) ∂P) z v = ∫ ω, g ω * fderiv ℝ θ (z - Y ω) v ∂P := by
  have hθd : Continuous (fderiv ℝ θ) := hθ.continuous_fderiv (by simp)
  rw [(hasFDerivAt_expect_shift hg hgb hY hθ hθb hθ1 z).fderiv]
  have hI : Integrable (fun ω => g ω • fderiv ℝ θ (z - Y ω)) P :=
    Integrable.mono' (integrable_const (A * M₁))
      (hg.smul (hθd.measurable.comp (measurable_const.sub hY))).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hgb ω) (hθ1 _) (norm_nonneg _) ((abs_nonneg _).trans (hgb ω)))
  rw [ContinuousLinearMap.integral_apply hI]
  rfl

theorem contDiff_expect_shift {g : Ω → ℝ} (hg : Measurable g) {A : ℝ}
    (hgb : ∀ ω, |g ω| ≤ A) {Y : Ω → Space} (hY : Measurable Y) {θ : Space → ℝ}
    (hθ : ContDiff ℝ 1 θ) {M M₁ : ℝ} (hθb : ∀ z, |θ z| ≤ M) (hθ1 : ∀ z, ‖fderiv ℝ θ z‖ ≤ M₁) :
    ContDiff ℝ 1 (fun z => ∫ ω, g ω * θ (z - Y ω) ∂P) := by
  have hθd : Continuous (fderiv ℝ θ) := hθ.continuous_fderiv (by simp)
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun z => (hasFDerivAt_expect_shift hg hgb hY hθ hθb hθ1 z).differentiableAt, ?_⟩
  have e : fderiv ℝ (fun z => ∫ ω, g ω * θ (z - Y ω) ∂P) =
      fun z => ∫ ω, g ω • fderiv ℝ θ (z - Y ω) ∂P :=
    funext fun z => (hasFDerivAt_expect_shift hg hgb hY hθ hθb hθ1 z).fderiv
  rw [e]
  refine continuous_of_dominated (bound := fun _ => A * M₁)
    (fun z => (hg.smul (hθd.measurable.comp (measurable_const.sub hY))).aestronglyMeasurable)
    (fun z => Eventually.of_forall fun ω => ?_) (integrable_const _)
    (Eventually.of_forall fun ω =>
      (hθd.comp (continuous_sub_right (Y ω))).const_smul (g ω))
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hgb ω) (hθ1 _) (norm_nonneg _) ((abs_nonneg _).trans (hgb ω))

/-- **Regularity of a finite average of shifted expectations** `G(z) = N⁻¹ ∑ᵢ 𝔼[gᵢ φ_a(z - Yᵢ)]`:
`C¹`, with `G` and `∂_jG` bounded and integrable. -/
theorem avg_expect_shift_regular {φ : Space → ℝ} (hφ : IsRadialMollifier φ) {a : ℝ}
    (ha : 0 < a) {N : ℕ} {g : Fin N → Ω → ℝ} (hg : ∀ i, Measurable (g i)) {A : Fin N → ℝ}
    (hgb : ∀ i ω, |g i ω| ≤ A i) {Y : Fin N → Ω → Space} (hY : ∀ i, Measurable (Y i))
    (j : Fin 3) :
    let G := fun z => (N : ℝ)⁻¹ * ∑ i, ∫ ω, g i ω * mollScale φ a (z - Y i ω) ∂P
    ContDiff ℝ 1 G ∧ Integrable G ∧
      Integrable (fun z => fderiv ℝ G z (EuclideanSpace.single j 1)) ∧
      ∃ M, ∀ z, |G z| ≤ M ∧ |fderiv ℝ G z (EuclideanSpace.single j 1)| ≤ M := by
  intro G
  obtain ⟨M, hM⟩ := hφ.exists_bound_mollScale ha
  obtain ⟨M₁, hM₁⟩ := exists_bound_fderiv_mollScale hφ ha
  have hθ : ContDiff ℝ 1 (mollScale φ a) := (hφ.contDiff_mollScale a).of_le (by simp)
  have hθc := hφ.continuous_mollScale a
  obtain ⟨hdc, hdi, Md, hMd⟩ := dmoll_facts hφ ha j
  have hGi : ∀ i, ContDiff ℝ 1 (fun z => ∫ ω, g i ω * mollScale φ a (z - Y i ω) ∂P) :=
    fun i => contDiff_expect_shift (hg i) (hgb i) (hY i) hθ hM hM₁
  have hC : ContDiff ℝ 1 G := contDiff_const.mul (ContDiff.sum fun i _ => hGi i)
  have hval : ∀ z, fderiv ℝ G z (EuclideanSpace.single j 1) = (N : ℝ)⁻¹ * ∑ i, ∫ ω, g i ω *
      fderiv ℝ (mollScale φ a) (z - Y i ω) (EuclideanSpace.single j 1) ∂P := fun z => by
    have hD : HasFDerivAt G ((N : ℝ)⁻¹ • ∑ i, fderiv ℝ
        (fun z => ∫ ω, g i ω * mollScale φ a (z - Y i ω) ∂P) z) z :=
      (HasFDerivAt.fun_sum fun i _ =>
        ((hGi i).differentiable (by simp) z).hasFDerivAt).const_mul _
    rw [hD.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ =>
      fderiv_expect_shift_apply (hg i) (hgb i) (hY i) hθ hM hM₁ z _
  refine ⟨hC, (integrable_finsetSum _ fun i _ =>
    integrable_expect_shift (hg i) (hgb i) (hY i) hθc (hφ.integrable_mollScale ha)).const_mul _,
    ?_, ?_⟩
  · simp only [hval]
    exact (integrable_finsetSum _ fun i _ =>
      integrable_expect_shift (hg i) (hgb i) (hY i) hdc hdi).const_mul _
  · refine ⟨max ((N : ℝ)⁻¹ * ∑ i, A i * M) ((N : ℝ)⁻¹ * ∑ i, A i * Md), fun z => ⟨?_, ?_⟩⟩
    · refine le_trans ?_ (le_max_left _ _)
      simp only [G]
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => abs_expect_shift_le (hgb i) hM z))
        (by positivity)
    · refine le_trans ?_ (le_max_right _ _)
      rw [hval, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => abs_expect_shift_le (hgb i) hMd z))
        (by positivity)

end Expectation

section Flow

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Bm : ℝ≥0 → Ω → Space} {ν : ℝ} {E : ℝ → Space → Space}
  {DE : ℝ → Space → Space →L[ℝ] Space} {φ : Space → ℝ}

/-- **Regularity of `Q^j`** (the hypotheses of `cube_riesz_C1_bridge`): `Q^j ∈ C¹`, `Q^j` and
`∂_jQ^j` integrable, and both bounded by one constant. -/
theorem rieszQ_apply_regular (hE : IsC1SpaceField E DE) {B : ℝ} (hB : 0 ≤ B)
    (hDE : ∀ r x, ‖DE r x‖ ≤ B) (hBm : ∀ r, Measurable (Bm r))
    (hBc : ∀ᵐ ω ∂P, Continuous fun r => Bm r ω) (hφ : IsRadialMollifier φ) {a : ℝ}
    (ha : 0 < a) {s t : ℝ} (hst : s ≤ t) (N : ℕ) (Z : Fin N → Phase) (c : Fin N → Space)
    (j : Fin 3) :
    ContDiff ℝ 1 (fun z => rieszQ P Bm ν E φ a s t N Z c z j) ∧
      Integrable (fun z => rieszQ P Bm ν E φ a s t N Z c z j) ∧
      Integrable (fun z => fderiv ℝ (fun z => rieszQ P Bm ν E φ a s t N Z c z j) z
        (EuclideanSpace.single j 1)) ∧
      ∃ M, ∀ z, |rieszQ P Bm ν E φ a s t N Z c z j| ≤ M ∧
        |fderiv ℝ (fun z => rieszQ P Bm ν E φ a s t N Z c z j) z (EuclideanSpace.single j 1)|
          ≤ M := by
  obtain ⟨gp, hgp, hgpe⟩ := exists_measurable_path (P := P) hBm hBc ν
  have hg : ∀ i, Measurable fun ω =>
      posL (fderiv ℝ (fun z => presFlow E (gp ω) s z t) (Z i) (velIn (c i))) j := fun i =>
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.measurable.comp
      (measurable_flowVelDeriv hgp hE s t (Z i) (c i))
  have hgb : ∀ i ω, |posL (fderiv ℝ (fun z => presFlow E (gp ω) s z t) (Z i) (velIn (c i))) j|
      ≤ (t - s) * Real.exp ((1 + B) * (t - s)) * ‖c i‖ := fun i ω => by
    have h := PiLp.norm_apply_le
      (posL (fderiv ℝ (fun z => presFlow E (gp ω) s z t) (Z i) (velIn (c i)))) j
    rw [Real.norm_eq_abs] at h
    exact h.trans (norm_flowVelDeriv_le hE (gp ω).continuous hB hDE hst (Z i) (c i))
  have hQ := funext fun z => rieszQ_apply_eq_gp (P := P) (Bm := Bm) (ν := ν) hE hB hDE hgp
    hgpe hφ ha hst N Z c z j
  obtain ⟨h1, h2, h3, M, hM⟩ := avg_expect_shift_regular (P := P) hφ ha hg hgb
    (fun i => measurable_flowPos hgp hE.toIsLipSpaceField s t (Z i)) j
  refine ⟨by rw [hQ]; exact h1, by rw [hQ]; exact h2, by rw [hQ]; exact h3, M, fun z => ?_⟩
  have hz : rieszQ P Bm ν E φ a s t N Z c z j = _ := congrFun hQ z
  rw [hz, hQ]
  exact hM z

/-- `Q^j ∈ L^p` for `p ≥ 1` (`L¹ ∩ L^∞ ⊆ L^p`). -/
theorem memLp_rieszQ_apply (hE : IsC1SpaceField E DE) {B : ℝ} (hB : 0 ≤ B)
    (hDE : ∀ r x, ‖DE r x‖ ≤ B) (hBm : ∀ r, Measurable (Bm r))
    (hBc : ∀ᵐ ω ∂P, Continuous fun r => Bm r ω) (hφ : IsRadialMollifier φ) {a : ℝ}
    (ha : 0 < a) {s t : ℝ} (hst : s ≤ t) (N : ℕ) (Z : Fin N → Phase) (c : Fin N → Space)
    (j : Fin 3) {p : ℝ} (hp : 1 ≤ p) :
    MemLp (fun z => rieszQ P Bm ν E φ a s t N Z c z j) (ENNReal.ofReal p) volume := by
  obtain ⟨-, hi, -, M, hM⟩ := rieszQ_apply_regular hE hB hDE hBm hBc hφ ha hst N Z c j
  exact memLp_of_integrable_of_bound hi (fun z => (hM z).1) hp

/-- **`(cube:Riesz)` in `L^p`**: `(T_{s,t}c)^ℓ = -∑_j T_j(Q^j)` almost everywhere, where `T_j` is
any bounded operator on `L^p` agreeing a.e. with `(∂_jK^ℓ) ∗ g` on `C¹_c` (the extension of
`cube_multiplier`). -/
theorem cube_riesz_ae (hE : IsC1SpaceField E DE) {B : ℝ} (hB : 0 ≤ B)
    (hDE : ∀ r x, ‖DE r x‖ ≤ B) (hBm : ∀ r, Measurable (Bm r))
    (hBc : ∀ᵐ ω ∂P, Continuous fun r => Bm r ω) (hφ : IsRadialMollifier φ) {a : ℝ}
    (ha : 0 < a) {s t : ℝ} (hst : s ≤ t) (N : ℕ) (Z : Fin N → Phase) (c : Fin N → Space)
    (ℓ : Fin 3) {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (T : Fin 3 → Lp ℝ (ENNReal.ofReal p) (volume : Measure Space) →L[ℝ]
      Lp ℝ (ENNReal.ofReal p) (volume : Measure Space))
    (hT : ∀ j, ∀ g : Space → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      ∀ hg : MemLp g (ENNReal.ofReal p) volume, ⇑(T j (hg.toLp g)) =ᵐ[volume] dKconv j ℓ g) :
    (fun x => rieszT P Bm ν E φ a s t N Z c x ℓ) =ᵐ[volume] fun x =>
      -∑ j, (T j ((memLp_rieszQ_apply (P := P) (Bm := Bm) (ν := ν) hE hB hDE hBm hBc hφ ha hst N Z c j
        (by linarith : (1 : ℝ) ≤ p)).toLp _)) x := by
  have h : ∀ j, ⇑(T j ((memLp_rieszQ_apply (P := P) (Bm := Bm) (ν := ν) hE hB hDE hBm hBc hφ ha hst N Z c j
      (by linarith : (1 : ℝ) ≤ p)).toLp _)) =ᵐ[volume]
      dKconv j ℓ (fun z => rieszQ P Bm ν E φ a s t N Z c z j) := fun j => by
    obtain ⟨hC, hi, hdi, M, hM⟩ := rieszQ_apply_regular hE hB hDE hBm hBc hφ ha hst N Z c j
    exact cube_riesz_C1_bridge j ℓ hp (T j) (hT j) hC (fun z => (hM z).1) hi (fun z => (hM z).2)
      hdi _
  filter_upwards [ae_all_iff.2 h] with x hx
  rw [cube_riesz_identity hE hB hDE hBm hBc hφ ha hst N Z c x ℓ]
  simp only [hx]

/-- **A2**: `y ↦ K^ℓ(y) ∂_jQ^j(x - y)` is integrable (the integrand of `dKconv j ℓ Q^j`). -/
theorem integrable_Kc_mul_fderiv_rieszQ (hE : IsC1SpaceField E DE) {B : ℝ} (hB : 0 ≤ B)
    (hDE : ∀ r x, ‖DE r x‖ ≤ B) (hBm : ∀ r, Measurable (Bm r))
    (hBc : ∀ᵐ ω ∂P, Continuous fun r => Bm r ω) (hφ : IsRadialMollifier φ) {a : ℝ}
    (ha : 0 < a) {s t : ℝ} (hst : s ≤ t) (N : ℕ) (Z : Fin N → Phase) (c : Fin N → Space)
    (x : Space) (j ℓ : Fin 3) :
    Integrable (fun y => Kc (EuclideanSpace.single ℓ 1) y *
      fderiv ℝ (fun z => rieszQ P Bm ν E φ a s t N Z c z j) (x - y)
        (EuclideanSpace.single j 1)) := by
  obtain ⟨-, -, hdi, M, hM⟩ := rieszQ_apply_regular hE hB hDE hBm hBc hφ ha hst N Z c j
  exact integrable_Kc_mul_shift _ x hdi (fun z => (hM z).2)

/-- `AEStronglyMeasurable` of `x ↦ (T_{s,t}c)^ℓ(x)` (A4). -/
theorem aestronglyMeasurable_rieszT (hE : IsC1SpaceField E DE) {B : ℝ} (hB : 0 ≤ B)
    (hDE : ∀ r x, ‖DE r x‖ ≤ B) (hBm : ∀ r, Measurable (Bm r))
    (hBc : ∀ᵐ ω ∂P, Continuous fun r => Bm r ω) (hφ : IsRadialMollifier φ) {a : ℝ}
    (ha : 0 < a) {s t : ℝ} (hst : s ≤ t) (N : ℕ) (Z : Fin N → Phase) (c : Fin N → Space)
    (ℓ : Fin 3) {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (T : Fin 3 → Lp ℝ (ENNReal.ofReal p) (volume : Measure Space) →L[ℝ]
      Lp ℝ (ENNReal.ofReal p) (volume : Measure Space))
    (hT : ∀ j, ∀ g : Space → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      ∀ hg : MemLp g (ENNReal.ofReal p) volume, ⇑(T j (hg.toLp g)) =ᵐ[volume] dKconv j ℓ g) :
    AEStronglyMeasurable (fun x => rieszT P Bm ν E φ a s t N Z c x ℓ) volume :=
  ((Finset.aestronglyMeasurable_fun_sum _ fun _ _ => (Lp.aestronglyMeasurable _)).neg).congr
    (cube_riesz_ae hE hB hDE hBm hBc hφ ha hst N Z c ℓ hp T hT).symm

/-- **`cube_riesz_repr`** (the corresponding source passage with the multiplier bound of the corresponding source passage): an absolute constant
`C` (that of `cube_multiplier`) such that, whenever the occupation average is bounded,
`N⁻¹ ∑ᵢ wᵢ(x) ≤ A` for all `x` (`A = 2C₁`, i.e. `A_{s,t} ≤ 2C₁` in sup form), every component of
the signed response satisfies
`‖(T_{s,t}c)^ℓ‖_p ≤ 3Cp · C_Tτ A^{1-1/p} (N⁻¹ ∑ᵢ |cᵢ|^p)^{1/p}`, `C_Tτ = (t-s)e^{(1+B)(t-s)}`. -/
theorem cube_riesz_repr : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space) (ν : ℝ) (E : ℝ → Space → Space)
      (DE : ℝ → Space → Space →L[ℝ] Space), IsC1SpaceField E DE → ∀ B : ℝ, 0 ≤ B →
      (∀ r x, ‖DE r x‖ ≤ B) → (∀ r, Measurable (Bm r)) →
      (∀ᵐ ω ∂P, Continuous fun r => Bm r ω) → ∀ φ : Space → ℝ, IsRadialMollifier φ →
      ∀ a : ℝ, 0 < a → ∀ s t : ℝ, s ≤ t → ∀ (N : ℕ) (Z : Fin N → Phase) (c : Fin N → Space)
      (A : ℝ), (∀ x, (N : ℝ)⁻¹ * ∑ i, rieszWeight P Bm ν E φ a s t (Z i) x ≤ A) →
      ∀ p : ℝ, 2 ≤ p → ∀ [Fact (1 ≤ ENNReal.ofReal p)], ∀ ℓ : Fin 3,
        eLpNorm (fun x => rieszT P Bm ν E φ a s t N Z c x ℓ) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (3 * (C * p) * ((t - s) * Real.exp ((1 + B) * (t - s)) *
            A ^ (1 - 1 / p) * ((N : ℝ)⁻¹ * ∑ i, ‖c i‖ ^ p) ^ (1 / p))) := by
  obtain ⟨C, hC0, hC⟩ := cube_multiplier
  refine ⟨C, hC0, ?_⟩
  intro Ω _ P _ Bm ν E DE hE B hB hDE hBm hBc φ hφ a ha s t hst N Z c A hA p hp _ ℓ
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  set K0 : ℝ := (t - s) * Real.exp ((1 + B) * (t - s)) with hK0
  have hK : 0 ≤ K0 := mul_nonneg (by linarith) (Real.exp_pos _).le
  have hw0 : ∀ i x, 0 ≤ rieszWeight P Bm ν E φ a s t (Z i) x := fun i x =>
    rieszWeight_nonneg hφ ha s t (Z i) x
  have hA0 : 0 ≤ A := (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => hw0 i 0)).trans (hA 0)
  set R : ℝ := K0 * A ^ (1 - 1 / p) * ((N : ℝ)⁻¹ * ∑ i, ‖c i‖ ^ p) ^ (1 / p) with hR
  have hR0 : 0 ≤ R := mul_nonneg (mul_nonneg hK (Real.rpow_nonneg hA0 _))
    (Real.rpow_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _)) _)
  -- `‖Q‖_p ≤ R`
  have hQ : eLpNorm (rieszQ P Bm ν E φ a s t N Z c) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal R := by
    rw [eLpNorm_eq_eLpNorm' (by simpa using hp0) ENNReal.ofReal_ne_top
      (continuous_rieszQ hE hB hDE hBm hBc hφ ha hst N Z c).aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le]
    exact cube_riesz_Q_bound (fun i => rieszWeight P Bm ν E φ a s t (Z i)) hw0
      (fun i => (continuous_rieszWeight hE.toIsLipSpaceField hBm hBc hφ ha s t (Z i)
        ).measurable.aemeasurable)
      (fun i => le_of_eq (lintegral_rieszWeight hE.toIsLipSpaceField hBm hBc hφ ha s t (Z i)))
      hA c hK (fun x => norm_rieszQ_le hE hB hDE hBm hBc hφ ha hst N Z c x) hp1
  choose T hT hTn _ using fun j => (hC j ℓ p hp).2
  have hj : ∀ j, eLpNorm (⇑(T j ((memLp_rieszQ_apply (P := P) (Bm := Bm) (ν := ν) hE hB hDE
      hBm hBc hφ ha hst N Z c j hp1).toLp _))) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C * p * R) := by
    intro j
    set f := (memLp_rieszQ_apply (P := P) (Bm := Bm) (ν := ν) hE hB hDE hBm hBc hφ ha hst N Z
      c j hp1).toLp _
    have hf : ‖f‖ ≤ R := by
      rw [Lp.norm_toLp]
      refine ENNReal.toReal_le_of_le_ofReal hR0 (le_trans (eLpNorm_mono
        (memLp_rieszQ_apply (P := P) (Bm := Bm) (ν := ν) hE hB hDE hBm hBc hφ ha hst N Z c j
          hp1).aestronglyMeasurable fun z => ?_) hQ)
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (rieszQ P Bm ν E φ a s t N Z c z) j
    have h1 : eLpNorm (⇑(T j f)) (ENNReal.ofReal p) volume = ENNReal.ofReal ‖T j f‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    rw [h1]
    refine ENNReal.ofReal_le_ofReal ((T j).le_opNorm f |>.trans ?_)
    exact mul_le_mul (hTn j) hf (norm_nonneg _) (mul_nonneg hC0 hp0.le)
  rw [eLpNorm_congr_ae (cube_riesz_ae hE hB hDE hBm hBc hφ ha hst N Z c ℓ hp T hT)]
  refine (eLpNorm_mono ((Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
    (Lp.aestronglyMeasurable _)).neg) (g := ∑ j, ⇑(T j ((memLp_rieszQ_apply (P := P) (Bm := Bm)
      (ν := ν) hE hB hDE hBm hBc hφ ha hst N Z c j hp1).toLp _))) fun x => by
        rw [Pi.neg_apply, norm_neg, Finset.sum_apply]).trans ?_
  refine (eLpNorm_sum_le (by simpa using hp1)).trans ?_
  refine (Finset.sum_le_sum fun j _ => hj j).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  push_cast
  ring

end Flow

end TerminalFieldCoulomb.Cube
