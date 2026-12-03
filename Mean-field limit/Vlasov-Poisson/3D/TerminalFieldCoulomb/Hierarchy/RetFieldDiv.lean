import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarkedTimeCont
import TerminalFieldCoulomb.Hierarchy.MarkedGenSplit

/-!
# The retained transport `𝓛_k` is divergence free

Source the corresponding source passage: "Denote by `𝓛_k` the divergence-free retained transport with velocities `vᵢ` and
accelerations `Eᵢ + N⁻¹ ∑_{j≠i, j≤k} K_L(xᵢ − xⱼ)`". The IBP form used by the L^q identity:
for `g ∈ C¹_c(Fin k → Phase1)`, `∫ Dg(Z)(retField s Z) dZ = 0`
(`integral_fderiv_retField_eq_zero`). Proof: expand the field in the coordinate directions
`e_{x_{ic}}`, `e_{v_{ic}}` (`coord_decomp`); the coefficient `v_{ic}` of `∂_{x_{ic}}` is constant
along `e_{x_{ic}}` and the coefficient `A_{ic}(x)` of `∂_{v_{ic}}` is constant along `e_{v_{ic}}`;
each term vanishes by the line-derivative IBP of Mathlib (`integral_mul_fderiv_eq_zero_of_const_line`).
No differentiability of `E` or `K_L` is needed, only continuity of `retField s`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set MeasureTheory
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

/-- **Integral of a derivative along a direction in which the coefficient is constant.** On a
finite-dimensional space with an additive Haar measure, if `f` is `C¹` with compact support and
`c` is continuous and constant along the lines `x + t v`, then `∫ c(x) Df(x) v = 0`. -/
theorem integral_mul_fderiv_eq_zero_of_const_line {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {f c : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hfs : HasCompactSupport f) (hc : Continuous c) {v : E}
    (hcv : ∀ x (t : ℝ), c (x + t • v) = c x) :
    ∫ x, c x * fderiv ℝ f x v ∂μ = 0 := by
  have hdf : Continuous fun x => fderiv ℝ f x v :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdfs : HasCompactSupport fun x => fderiv ℝ f x v :=
    (hfs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E →L[ℝ] ℝ => L v) (by simp)
  have h1 : Integrable (fun x => c x * fderiv ℝ f x v) μ :=
    (hc.mul hdf).integrable_of_hasCompactSupport hdfs.mul_left
  have h2 : Integrable (fun x => c x * f x) μ :=
    (hc.mul hf.continuous).integrable_of_hasCompactSupport hfs.mul_left
  have hline : ∀ x, HasLineDerivAt ℝ c 0 x v := fun x => by
    have : (fun t : ℝ => c (x + t • v)) = fun _ => c x := funext fun t => hcv x t
    unfold HasLineDerivAt
    rw [this]
    exact hasDerivAt_const _ _
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := μ) (B := ContinuousLinearMap.mul ℝ ℝ) (f := c) (f' := fun _ => (0 : ℝ)) (g := f)
    (g' := fun x => fderiv ℝ f x v) (v := v) (by simp) (by simpa using h1) (by simpa using h2)
    (fun x _ => hline x)
    (fun x _ => ((hf.differentiable one_ne_zero) x).hasFDerivAt.hasLineDerivAt v)
  simpa using key


variable {k : ℕ}

/-- The unit position direction `e_{x_{ic}}` in `Fin k → Phase1`. -/
noncomputable def posDir (i : Fin k) (c : Fin 3) : Fin k → Phase1 :=
  Pi.single i ((EuclideanSpace.single c (1 : ℝ), 0) : Phase1)

/-- The unit velocity direction `e_{v_{ic}}` in `Fin k → Phase1`. -/
noncomputable def velDir (i : Fin k) (c : Fin 3) : Fin k → Phase1 :=
  Pi.single i (velUnit1 c)

theorem coord_decomp (u : Fin k → Phase1) :
    u = ∑ i, ∑ c, ((u i).1 c • posDir i c + (u i).2 c • velDir i c) := by
  have hE : ∀ x : Space, x = ∑ c, x c • EuclideanSpace.single c (1 : ℝ) := fun x => by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x]
    simp
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j (fun i _ hij => by
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun c _ => by
      simp [posDir, velDir, hij.symm]) (by simp)]
  rw [Finset.sum_apply]
  simp only [Pi.add_apply, Pi.smul_apply, posDir, velDir, velUnit1, Pi.single_eq_same]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sum, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
    exact hE _
  · simp only [Prod.snd_sum, Prod.snd_add, Prod.smul_snd, smul_zero, zero_add]
    exact hE _

theorem fst_add_smul_velDir (Z : Fin k → Phase1) (t : ℝ) (i : Fin k) (c : Fin 3) (j : Fin k) :
    ((Z + t • velDir i c) j).1 = (Z j).1 := by
  by_cases h : j = i
  · subst h; simp [velDir, velUnit1]
  · simp [velDir, h]

theorem snd_add_smul_posDir (Z : Fin k → Phase1) (t : ℝ) (i : Fin k) (c : Fin 3) (j : Fin k) :
    ((Z + t • posDir i c) j).2 = (Z j).2 := by
  by_cases h : j = i
  · subst h; simp [posDir]
  · simp [posDir, h]

/-- **Divergence-free retained transport (the IBP identity for `𝓛_k`).** For `g ∈ C¹_c` on
`Fin k → Phase1` and every `s`, `∫ Dg(Z)(retField s Z) dZ = 0`: the velocity transport `vᵢ · ∇_{xᵢ}`
has coefficient independent of `xᵢ`, and the acceleration `E(s, xᵢ) + N⁻¹ ∑ K_L(xᵢ − xⱼ)` does not
depend on `vᵢ` (the corresponding source passage). The continuity hypothesis on `retField` is discharged by
`continuous_retField` (`FluxForm`). -/
theorem integral_fderiv_retField_eq_zero {ψ : Space → ℝ} {ζ a : ℝ} {N : ℕ}
    {E : ℝ → Space → Space} {s : ℝ} {g : (Fin k → Phase1) → ℝ} (hg : ContDiff ℝ 1 g)
    (hgs : HasCompactSupport g)
    (hrf : Continuous (retField ψ ζ a N E s : (Fin k → Phase1) → Fin k → Phase1)) :
    ∫ Z, fderiv ℝ g Z (retField ψ ζ a N E s Z) = 0 := by
  have := isAddHaar_volume_markCarrier k
  set R := retField ψ ζ a N E s with hR
  have hc1 : ∀ i (c : Fin 3), Continuous fun Z => (R Z i).1 c := fun i c =>
    (EuclideanSpace.proj c).continuous.comp (continuous_fst.comp ((continuous_apply i).comp hrf))
  have hc2 : ∀ i (c : Fin 3), Continuous fun Z => (R Z i).2 c := fun i c =>
    (EuclideanSpace.proj c).continuous.comp (continuous_snd.comp ((continuous_apply i).comp hrf))
  have hdf : ∀ v, Continuous fun Z => fderiv ℝ g Z v := fun v =>
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdfs : ∀ v, HasCompactSupport fun Z => fderiv ℝ g Z v := fun v =>
    (hgs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : (Fin k → Phase1) →L[ℝ] ℝ => L v) (by simp)
  have hint : ∀ (c' : (Fin k → Phase1) → ℝ), Continuous c' → ∀ v,
      Integrable (fun Z => c' Z * fderiv ℝ g Z v) := fun c' hc' v =>
    (hc'.mul (hdf v)).integrable_of_hasCompactSupport (hdfs v).mul_left
  have hexp : ∀ Z, fderiv ℝ g Z (R Z) = ∑ i, ∑ c,
      ((R Z i).1 c * fderiv ℝ g Z (posDir i c) + (R Z i).2 c * fderiv ℝ g Z (velDir i c)) := by
    intro Z
    conv_lhs => rw [coord_decomp (R Z)]
    simp [map_sum, map_add, map_smul, smul_eq_mul]
  rw [integral_congr_ae (Filter.Eventually.of_forall hexp)]
  have hI : ∀ i (c : Fin 3), Integrable (fun Z => (R Z i).1 c * fderiv ℝ g Z (posDir i c) +
      (R Z i).2 c * fderiv ℝ g Z (velDir i c)) := fun i c =>
    (hint _ (hc1 i c) _).add (hint _ (hc2 i c) _)
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun c _ => hI i c]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ fun c _ => hI i c]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [integral_add (hint _ (hc1 i c) _) (hint _ (hc2 i c) _)]
  have e1 : ∫ Z, (R Z i).1 c * fderiv ℝ g Z (posDir i c) = 0 := by
    refine integral_mul_fderiv_eq_zero_of_const_line hg hgs (hc1 i c) fun Z t => ?_
    simp only [hR, retField]
    rw [snd_add_smul_posDir]
  have e2 : ∫ Z, (R Z i).2 c * fderiv ℝ g Z (velDir i c) = 0 := by
    refine integral_mul_fderiv_eq_zero_of_const_line hg hgs (hc2 i c) fun Z t => ?_
    simp only [hR, retField, fst_add_smul_velDir]
  rw [e1, e2, add_zero]

end TerminalFieldCoulomb.Hierarchy
