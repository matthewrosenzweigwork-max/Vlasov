module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import KineticRiesz.Impl.LaneA.ForceC1
public import KineticRiesz.Impl.LaneA.CharFlow
public import KineticRiesz.Impl.LaneA.KernelGradBound
public import KineticRiesz.LaneE.FlowC1
public import KineticRiesz.Frozen.Shared.IsLengthAdmissible
public import KineticRiesz.Frozen.Shared.IsWeightedCharSol
public import KineticRiesz.Frozen.Shared.IsVlasovTwoTimeFlowOn
public import KineticRiesz.Frozen.Shared.vlasovTStar
public import KineticRiesz.Frozen.Shared.KernelBounds
public import KineticRiesz.Frozen.Shared.EqRange
public import KineticRiesz.Frozen.Shared.IsAdmissibleWeight
public import KineticRiesz.Frozen.Shared.shearWeight
public import KineticRiesz.Frozen.LaneC.Sec2.VelScore
public import KineticRiesz.Frozen.LaneC.Sec2.IsScoreCutoff
public import KineticRiesz.Frozen.LaneC.Sec2.AAt
public import KineticRiesz.Frozen.LaneC.Sec2.DensAt

/-!
# sec:vacuum, nodes thm:main#transport-length (eq:glaeser, l.900-931) and thm:main#score-truncation
(eq:regscore, eq:scorebounds, eq:scoretail, l.932-948): proofs by lane D (reviewer: lane B)

Statements: `Workers/D/candidates_vacuum_v2.lean.txt` (6b603196…), B PASS (EXCESS 0).
Route (l.903-905): `f_t = f₀ ∘ Z_{0,t}` (A's transport identity and ODE uniqueness), `a_t = a₀ ∘ Z_{0,t}`;
eq:length is transported by a measure-preserving `C^{1,1}` homeomorphism close to the free shear
(`Glaeser.length_transport`, which contains the SOURCE_GAP step
`thm:main#transport-length/second-variation`); eq:glaeser follows pointwise from eq:length.
The flow input (`C¹`, bounded and Lipschitz `D_z Z_{0,t}`) is E's `linBackward_flowC1` (node
linBackward#flowC1), consumed as the premise `hflow` of `glaeser_of_flowC1` until it lands.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Metric Filter Topology
open KineticRiesz.LaneC.Sec2 (velScore IsScoreCutoff aAt densAt)
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneB.Vacuum

variable {d : ℕ}

/-! ### Definitions (candidate v2, verbatim) -/

/-- The witness block of eq:length (l.211-218) for a given `a₀, C`: a byte-copy of the inner block of
the frozen `IsLengthAdmissible`, so that `IsLengthAdmissible w f₀ ↔ IsProbDensity f₀ ∧ C¹ ∧ C^{1,1}_loc ∧
∃ a₀ C, IsLengthWitness w f₀ a₀ C` holds by `Iff.rfl`. -/
@[expose] def IsLengthWitness (w f₀ a₀ : Phase d → ℝ) (C : ℝ) : Prop :=
  (∃ L : ℝ≥0, LipschitzWith L a₀) ∧
    (∀ z, a₀ z ∈ Icc (0 : ℝ) 1) ∧ (∀ z, 0 < a₀ z ↔ 0 < f₀ z) ∧
    (∀ z, 0 < f₀ z → f₀ z ≤ C * w z * a₀ z ^ 2) ∧
    (∀ᵐ z, 0 < f₀ z →
      a₀ z * ‖fderiv ℝ f₀ z‖ + a₀ z ^ 2 * ‖fderiv ℝ (fderiv ℝ f₀) z‖ ≤ C * f₀ z) ∧
    IntegrableOn (fun z => f₀ z * a₀ z ^ (-(5 / 2 : ℝ))) {z | 0 < f₀ z}

/-- `σ = 1/a` on `{f > 0}`, `0` elsewhere (l.927-929). -/
@[expose] noncomputable def sigmaOf (a f : Phase d → ℝ) (z : Phase d) : ℝ :=
  if 0 < f z then (a z)⁻¹ else 0

/-- eq:regscore: `ℓ[b] = ℓ ψ(a/b)` (the same expression as inside the frozen `pairG`). -/
@[expose] noncomputable def regScore (ψ : ℝ → ℝ) (b : ℝ) (a f : Phase d → ℝ) (z : Phase d) : Pos d :=
  ψ (a z / b) • velScore f z

/-- eq:regscore: `σ[b] = (a + b)⁻¹`. -/
@[expose] noncomputable def regSigma (b : ℝ) (a : Phase d → ℝ) (z : Phase d) : ℝ := (a z + b)⁻¹

theorem isLengthAdmissible_iff {w f₀ : Phase d → ℝ} :
    IsLengthAdmissible w f₀ ↔ IsProbDensity f₀ ∧ ContDiff ℝ 1 f₀ ∧ LocallyLipschitz (fderiv ℝ f₀) ∧
      ∃ a₀ : Phase d → ℝ, ∃ C : ℝ, IsLengthWitness w f₀ a₀ C := Iff.rfl

namespace Glaeser

/-! ### 1. Second variation of a composition -/

section Calc
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem fderiv_comp_eq' {g : F → ℝ} {Z : E → F} (hg : Differentiable ℝ g)
    (hZ : Differentiable ℝ Z) :
    fderiv ℝ (fun z => g (Z z)) = fun z => (fderiv ℝ g (Z z)).comp (fderiv ℝ Z z) := by
  funext z
  exact fderiv_comp z (hg (Z z)) (hZ z)

theorem norm_fderiv_comp_fderiv_le {g : F → ℝ} {Z : E → F} {z : E}
    (hZ : DifferentiableAt ℝ Z z) (h1 : DifferentiableAt ℝ (fderiv ℝ g) (Z z))
    (h2 : DifferentiableAt ℝ (fderiv ℝ Z) z) :
    HasFDerivAt (fun y => (fderiv ℝ g (Z y)).comp (fderiv ℝ Z y))
      ((ContinuousLinearMap.compL ℝ E F ℝ (fderiv ℝ g (Z z))).comp (fderiv ℝ (fderiv ℝ Z) z) +
        ((ContinuousLinearMap.compL ℝ E F ℝ).flip (fderiv ℝ Z z)).comp
          ((fderiv ℝ (fderiv ℝ g) (Z z)).comp (fderiv ℝ Z z))) z ∧
    ‖fderiv ℝ (fun y => (fderiv ℝ g (Z y)).comp (fderiv ℝ Z y)) z‖ ≤
      ‖fderiv ℝ (fderiv ℝ g) (Z z)‖ * ‖fderiv ℝ Z z‖ ^ 2 +
        ‖fderiv ℝ g (Z z)‖ * ‖fderiv ℝ (fderiv ℝ Z) z‖ := by
  have hc : HasFDerivAt (fun y => fderiv ℝ g (Z y))
      ((fderiv ℝ (fderiv ℝ g) (Z z)).comp (fderiv ℝ Z z)) z :=
    h1.hasFDerivAt.comp z hZ.hasFDerivAt
  have H := hc.clm_comp h2.hasFDerivAt
  refine ⟨H, ?_⟩
  rw [H.fderiv]
  have e1 := ContinuousLinearMap.opNorm_comp_le (ContinuousLinearMap.compL ℝ E F ℝ (fderiv ℝ g (Z z)))
    (fderiv ℝ (fderiv ℝ Z) z)
  have e2 := ContinuousLinearMap.opNorm_comp_le ((ContinuousLinearMap.compL ℝ E F ℝ).flip (fderiv ℝ Z z))
    ((fderiv ℝ (fderiv ℝ g) (Z z)).comp (fderiv ℝ Z z))
  have e3 : ‖ContinuousLinearMap.compL ℝ E F ℝ (fderiv ℝ g (Z z))‖ ≤ ‖fderiv ℝ g (Z z)‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
      ContinuousLinearMap.opNorm_comp_le _ _
  have e4 : ‖(ContinuousLinearMap.compL ℝ E F ℝ).flip (fderiv ℝ Z z)‖ ≤ ‖fderiv ℝ Z z‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => by
      rw [mul_comm]; exact ContinuousLinearMap.opNorm_comp_le _ _
  have e5 := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ (fderiv ℝ g) (Z z)) (fderiv ℝ Z z)
  have n1 := norm_nonneg (fderiv ℝ (fderiv ℝ Z) z)
  have n2 := norm_nonneg (fderiv ℝ Z z)
  have n3 := norm_nonneg ((fderiv ℝ (fderiv ℝ g) (Z z)).comp (fderiv ℝ Z z))
  refine le_trans (norm_add_le
    ((ContinuousLinearMap.compL ℝ E F ℝ (fderiv ℝ g (Z z))).comp (fderiv ℝ (fderiv ℝ Z) z))
    (((ContinuousLinearMap.compL ℝ E F ℝ).flip (fderiv ℝ Z z)).comp
          ((fderiv ℝ (fderiv ℝ g) (Z z)).comp (fderiv ℝ Z z)))) ?_
  calc _ ≤ ‖fderiv ℝ g (Z z)‖ * ‖fderiv ℝ (fderiv ℝ Z) z‖ +
        ‖fderiv ℝ Z z‖ * (‖fderiv ℝ (fderiv ℝ g) (Z z)‖ * ‖fderiv ℝ Z z‖) := by
        gcongr
        · exact e1.trans (mul_le_mul_of_nonneg_right e3 n1)
        · exact e2.trans (mul_le_mul e4 e5 n3 n2)
    _ = _ := by ring


end Calc


/-! ### 2. Transport of eq:length -/

/-- Transport of eq:length by a measure-preserving `C^{1,1}` homeomorphism close to the free shear
(l.903-905, "by transport, the weight comparison and the bounds on the first two variations").
SOURCE_GAP step `thm:main#transport-length/second-variation`: the second-variation clause uses
`D²(f₀ ∘ e) = D²f₀(e)[De, De] + Df₀(e) D²e` a.e., with `‖De‖ ≤ C₁` and `De` `C₁`-Lipschitz. -/
theorem length_transport {w f₀ a₀ : Phase d → ℝ} {C₀ : ℝ} (hwpos : ∀ z, 0 < w z)
    (hf₀ : ContDiff ℝ 1 f₀)
    (hf₀L : LocallyLipschitz (fderiv ℝ f₀)) (ha₀ : IsLengthWitness w f₀ a₀ C₀)
    {Cw : ℝ} (hCw : 0 ≤ Cw) (hH : ∀ z h : Phase d, w (z + h) ≤ Real.exp (Cw * ‖h‖) * w z)
    (e : Phase d ≃ₜ Phase d) (hmp : MeasurePreserving e volume volume)
    (he1 : ContDiff ℝ 1 e) {C₁ : ℝ≥0} (hD : ∀ z, ‖fderiv ℝ e z‖ ≤ C₁)
    (hDL : LipschitzWith C₁ (fderiv ℝ e)) {t D : ℝ}
    (hdisp : ∀ z, ‖e z - (z.1 - t • z.2, z.2)‖ ≤ D) {ft : Phase d → ℝ}
    (hft : ∀ z, ft z = f₀ (e z)) :
    IsLengthWitness (shearWeight w t) ft (fun z => a₀ (e z))
      (max C₀ 0 * (Real.exp (Cw * D) + 2 * C₁ + C₁ ^ 2)) := by
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  obtain ⟨⟨L, hL⟩, hI, hpos, hle, hae, hint⟩ := ha₀
  have hft' : ft = fun z => f₀ (e z) := funext hft
  subst hft'
  set C := max C₀ 0 with hC
  have hC0 : 0 ≤ C := le_max_right _ _
  have hCC : C₀ ≤ C := le_max_left _ _
  have hC1 : (0 : ℝ) ≤ C₁ := C₁.2
  have hexp := Real.exp_pos (Cw * D)
  have he1d : Differentiable ℝ e := he1.differentiable (by norm_num)
  have hf₀d : Differentiable ℝ f₀ := hf₀.differentiable (by norm_num)
  have heL : LipschitzWith C₁ e :=
    lipschitzWith_of_nnnorm_fderiv_le he1d fun z => by
      rw [← NNReal.coe_le_coe, coe_nnnorm]; exact hD z
  refine ⟨⟨L * C₁, hL.comp heL⟩, fun z => hI _, fun z => hpos _, fun z hz => ?_, ?_, ?_⟩
  · -- weight comparison along the characteristic
    have h1 := hle _ hz
    set s : Phase d := (z.1 - t • z.2, z.2) with hs
    have hw' : w (e z) ≤ Real.exp (Cw * D) * shearWeight w t z := by
      have := hH s (e z - s)
      rw [add_sub_cancel] at this
      exact this.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left (hdisp z) hCw)) (hwpos _).le)
    have ha2 : 0 ≤ a₀ (e z) ^ 2 := sq_nonneg _
    have hwt : 0 ≤ shearWeight w t z := (hwpos _).le
    calc f₀ (e z) ≤ C₀ * w (e z) * a₀ (e z) ^ 2 := h1
      _ ≤ C * w (e z) * a₀ (e z) ^ 2 := by
          gcongr; exact (hwpos _).le
      _ ≤ C * (Real.exp (Cw * D) * shearWeight w t z) * a₀ (e z) ^ 2 := by gcongr
      _ ≤ C * ((Real.exp (Cw * D) + 2 * C₁ + C₁ ^ 2) * shearWeight w t z) * a₀ (e z) ^ 2 := by
          gcongr; nlinarith
      _ = _ := by ring
  · -- first and second variations
    filter_upwards [hDL.ae_differentiableAt (μ := volume),
      hmp.quasiMeasurePreserving.ae (KineticRiesz.Impl.LaneA.ForceC1.ae_differentiableAt_of_locallyLipschitz volume hf₀L),
      hmp.quasiMeasurePreserving.ae hae] with z hz1 hz2 hz3 hzpos
    have hfd : fderiv ℝ (fun z => f₀ (e z)) =
        fun z => (fderiv ℝ f₀ (e z)).comp (fderiv ℝ e z) := fderiv_comp_eq' hf₀d he1d
    obtain ⟨-, h2⟩ := norm_fderiv_comp_fderiv_le (he1d z) hz2 hz1
    have hD2 : ‖fderiv ℝ (fderiv ℝ e) z‖ ≤ C₁ := norm_fderiv_le_of_lipschitz ℝ hDL
    have hw3 := hz3 hzpos
    set A := a₀ (e z)
    set P := ‖fderiv ℝ f₀ (e z)‖
    set Q := ‖fderiv ℝ (fderiv ℝ f₀) (e z)‖
    set G := ‖fderiv ℝ e z‖
    have hA0 : 0 ≤ A := (hI _).1
    have hA1 : A ≤ 1 := (hI _).2
    have hP0 : 0 ≤ P := norm_nonneg _
    have hQ0 : 0 ≤ Q := norm_nonneg (fderiv ℝ (fderiv ℝ f₀) (e z))
    have hG0 : 0 ≤ G := norm_nonneg _
    have hG : G ≤ C₁ := hD z
    have hfirst : ‖fderiv ℝ (fun z => f₀ (e z)) z‖ ≤ P * C₁ := by
      rw [hfd]; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left hG hP0)
    have hsecond : ‖fderiv ℝ (fderiv ℝ (fun z => f₀ (e z))) z‖ ≤ Q * C₁ ^ 2 + P * C₁ := by
      rw [hfd]
      refine h2.trans ?_
      gcongr
    have key : A * P + A ^ 2 * Q ≤ C * f₀ (e z) :=
      hw3.trans (mul_le_mul_of_nonneg_right hCC hzpos.le)
    have hAA : A ^ 2 ≤ A := by nlinarith
    calc A * ‖fderiv ℝ (fun z => f₀ (e z)) z‖ + A ^ 2 * ‖fderiv ℝ (fderiv ℝ (fun z => f₀ (e z))) z‖
        ≤ A * (P * C₁) + A ^ 2 * (Q * C₁ ^ 2 + P * C₁) := by gcongr
      _ ≤ (2 * C₁ + C₁ ^ 2) * (A * P + A ^ 2 * Q) := by
          have : A ^ 2 * (P * C₁) ≤ A * (P * C₁) :=
            mul_le_mul_of_nonneg_right hAA (mul_nonneg hP0 hC1)
          have h1 : 0 ≤ (C₁ : ℝ) ^ 2 * (A * P) := mul_nonneg (sq_nonneg _) (mul_nonneg hA0 hP0)
          have h2 : 0 ≤ (C₁ : ℝ) * (A ^ 2 * Q) := mul_nonneg hC1 (mul_nonneg (sq_nonneg _) hQ0)
          nlinarith
      _ ≤ (2 * C₁ + C₁ ^ 2) * (C * f₀ (e z)) := by gcongr
      _ ≤ C * (Real.exp (Cw * D) + 2 * C₁ + C₁ ^ 2) * f₀ (e z) := by
          nlinarith [mul_nonneg hC0 hzpos.le, mul_nonneg (mul_nonneg hC0 hzpos.le) hexp.le]
  · -- integrability by measure preservation
    have := (hmp.integrableOn_comp_preimage e.measurableEmbedding).2 hint
    exact this


/-! ### 3. Flow identification -/

/-- ODE uniqueness on `[0,T]` through any time `s ∈ [0,T]`, for a Lipschitz phase field. -/
theorem ode_eqOn {T : ℝ} {V : ℝ → Phase d → Phase d} {K : ℝ≥0}
    (hV : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith K (V t)) {f g : ℝ → Phase d}
    (hf : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt f (V t (f t)) (Icc 0 T) t)
    (hg : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt g (V t (g t)) (Icc 0 T) t)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (hfg : f s = g s) : EqOn f g (Icc 0 T) := by
  have hfc : ContinuousOn f (Icc 0 T) := fun t ht => (hf t ht).continuousWithinAt
  have hgc : ContinuousOn g (Icc 0 T) := fun t ht => (hg t ht).continuousWithinAt
  rw [← Icc_union_Icc_eq_Icc hs.1 hs.2]
  refine EqOn.union ?_ ?_
  · have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
    have hnh : ∀ t ∈ Ioc 0 s, Icc 0 T ∈ 𝓝[≤] t := fun t ht =>
      mem_of_superset (Icc_mem_nhdsLE ht.1) (Icc_subset_Icc_right (ht.2.trans hs.2))
    refine ODE_solution_unique_of_mem_Icc_left (s := fun _ => univ) (K := K)
      (fun t ht => (hV t (hsub (Ioc_subset_Icc_self ht))).lipschitzOnWith)
      (hfc.mono hsub) (fun t ht => (hf t (hsub (Ioc_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (hnh t ht)) (fun _ _ => mem_univ _)
      (hgc.mono hsub) (fun t ht => (hg t (hsub (Ioc_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (hnh t ht)) (fun _ _ => mem_univ _) hfg
  · have hsub : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left hs.1
    have hnh : ∀ t ∈ Ico s T, Icc 0 T ∈ 𝓝[≥] t := fun t ht =>
      mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left (hs.1.trans ht.1))
    refine ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ) (K := K)
      (fun t ht => (hV t (hsub (Ico_subset_Icc_self ht))).lipschitzOnWith)
      (hfc.mono hsub) (fun t ht => (hf t (hsub (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (hnh t ht)) (fun _ _ => mem_univ _)
      (hgc.mono hsub) (fun t ht => (hg t (hsub (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (hnh t ht)) (fun _ _ => mem_univ _) hfg

/-- The two-time flow from `t` to `0` inverts the characteristic flow from `0` to `t`. -/
theorem twoTime_inverse {T : ℝ≥0} {F : ℝ → Pos d → Pos d} {L : ℝ≥0}
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    {Φ : ℝ → Phase d → Phase d} (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, F t (Φ t z).1) (Icc 0 T) t)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : ∀ t : Icc (0 : ℝ) T, ∀ z : Phase d, Z t t z = z ∧
      ∀ u : Icc (0 : ℝ) T, HasDerivWithinAt (fun r : ℝ => Z (projIcc 0 (T : ℝ) T.2 r) t z)
        ((Z u t z).2, F u (Z u t z).1) (Icc 0 (T : ℝ)) u)
    (t : Icc (0 : ℝ) T) (z : Phase d) :
    Z ⟨0, left_mem_Icc.2 T.2⟩ t (Φ t z) = z ∧ Φ t (Z ⟨0, left_mem_Icc.2 T.2⟩ t z) = z := by
  set V : ℝ → Phase d → Phase d := fun u p => (p.2, F u p.1) with hV
  have hVL : ∀ u ∈ Icc (0 : ℝ) T, LipschitzWith (max 1 L) (V u) := fun u hu =>
    KineticRiesz.LaneA.phaseField_lipschitz (hLip u hu)
  have hZpath : ∀ y, ∀ r ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun r : ℝ => Z (projIcc 0 (T : ℝ) T.2 r) t y)
        (V r ((fun r : ℝ => Z (projIcc 0 (T : ℝ) T.2 r) t y) r)) (Icc 0 T) r := by
    intro y r hr
    have := (hZ t y).2 ⟨r, hr⟩
    have hp : projIcc 0 (T : ℝ) T.2 r = ⟨r, hr⟩ := projIcc_of_mem T.2 hr
    simp only [hV, hp]
    exact this
  have hΦpath : ∀ y, ∀ r ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Φ u y) (V r ((fun u => Φ u y) r)) (Icc 0 T) r :=
    fun y r hr => hΦ y r hr
  have h0 : projIcc 0 (T : ℝ) T.2 0 = ⟨0, left_mem_Icc.2 T.2⟩ := projIcc_left T.2
  have ht : projIcc 0 (T : ℝ) T.2 t = t := projIcc_val T.2 t
  constructor
  · have := ode_eqOn hVL (hZpath (Φ t z)) (hΦpath z) t.2 (by simp only [ht, (hZ t _).1])
      (left_mem_Icc.2 T.2)
    simpa [h0, hΦ0] using this
  · have := ode_eqOn hVL (hZpath z) (hΦpath (Z ⟨0, left_mem_Icc.2 T.2⟩ t z))
      (left_mem_Icc.2 T.2) (by simp only [h0, hΦ0]) t.2
    simpa [ht, (hZ t z).1] using this.symm


/-! ### 4. eq:glaeser from eq:length -/

/-- At a zero of a nonnegative differentiable function the derivative vanishes. -/
theorem fderiv_eq_zero_of_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hnn : ∀ z, 0 ≤ f z) {z : E} (hz : f z = 0) : fderiv ℝ f z = 0 :=
  IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun y => hz ▸ hnn y)

/-- l.930, first identity of eq:glaeser: `f ℓ = ∇_v f`. -/
theorem smul_velScore {f : Phase d → ℝ} (hnn : ∀ z, 0 ≤ f z) (z : Phase d) :
    f z • velScore f z = gradient (fun v : Pos d => f (z.1, v)) z.2 := by
  unfold velScore
  split_ifs with h
  · rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]
  · have h0 : f z = 0 := le_antisymm (not_lt.1 h) (hnn z)
    rw [smul_zero, gradient, fderiv_eq_zero_of_nonneg (fun v => hnn (z.1, v)) (by simpa using h0),
      map_zero]

/-- A continuous inequality holding a.e. on an open set holds everywhere on it. -/
theorem le_of_ae_le_on_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsOpenPosMeasure]
    {S : Set E} (hS : IsOpen S) {g h : E → ℝ} (hg : Continuous g) (hh : Continuous h)
    (hae : ∀ᵐ z ∂μ, z ∈ S → g z ≤ h z) : ∀ z ∈ S, g z ≤ h z := by
  intro z hz
  by_contra hc
  push Not at hc
  set U := S ∩ {y | h y < g y}
  have hU : IsOpen U := hS.inter (isOpen_lt hh hg)
  have hpos : 0 < μ U := hU.measure_pos μ ⟨z, hz, hc⟩
  have hnull : μ U = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae] with y hy hyU
    exact absurd (hy hyU.1) (not_le.2 hyU.2)
  exact hpos.ne' hnull

variable {w f a : Phase d → ℝ} {C : ℝ}

/-- `a |∇f| ≤ C f` everywhere on `{f > 0}` (continuity), from the a.e. clause of eq:length. -/
theorem first_variation_le (hf : ContDiff ℝ 1 f) (ha : IsLengthWitness w f a C) :
    ∀ z, 0 < f z → a z * ‖fderiv ℝ f z‖ ≤ C * f z := by
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  obtain ⟨⟨L, hL⟩, hI, -, -, hae, -⟩ := ha
  refine le_of_ae_le_on_open (μ := volume) (isOpen_lt continuous_const hf.continuous)
    (hL.continuous.mul (hf.continuous_fderiv (by norm_num)).norm)
    (continuous_const.mul hf.continuous) ?_
  filter_upwards [hae] with z hz hzS
  have := hz hzS
  have h2 : 0 ≤ a z ^ 2 * ‖fderiv ℝ (fderiv ℝ f) z‖ :=
    mul_nonneg (sq_nonneg _) (norm_nonneg (fderiv ℝ (fderiv ℝ f) z))
  linarith

/-- eq:glaeser, second clause: `|∇f| ≤ C' ω √f` with `ω² = w`. -/
theorem norm_fderiv_le_sqrt (hf : ContDiff ℝ 1 f) (hnn : ∀ z, 0 ≤ f z) (hw : ∀ z, 0 < w z)
    (ha : IsLengthWitness w f a C) (z : Phase d) :
    ‖fderiv ℝ f z‖ ≤ max C 0 * Real.sqrt (max C 0) * Real.sqrt (w z) * Real.sqrt (f z) := by
  set C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  rcases (hnn z).eq_or_lt with h0 | hpos
  · rw [fderiv_eq_zero_of_nonneg hnn h0.symm, norm_zero]
    positivity
  · have h1 := first_variation_le hf ha z hpos
    have hapos : 0 < a z := (ha.2.2.1 z).2 hpos
    have h2 := ha.2.2.2.1 z hpos
    -- ‖Df‖ ≤ C' f / a and (f / a)² ≤ C' w f
    have hD : ‖fderiv ℝ f z‖ ≤ C' * (f z / a z) := by
      rw [mul_div_assoc', le_div_iff₀ hapos]
      nlinarith [le_max_left C 0, norm_nonneg (fderiv ℝ f z)]
    have hq : (f z / a z) ^ 2 ≤ C' * w z * f z := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      have : f z ≤ C' * w z * a z ^ 2 :=
        h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (hw z).le) (sq_nonneg _))
      nlinarith
    have hs : f z / a z ≤ Real.sqrt C' * Real.sqrt (w z) * Real.sqrt (f z) := by
      rw [← Real.sqrt_mul hC', ← Real.sqrt_mul (mul_nonneg hC' (hw z).le)]
      exact Real.le_sqrt_of_sq_le hq
    calc ‖fderiv ℝ f z‖ ≤ C' * (f z / a z) := hD
      _ ≤ C' * (Real.sqrt C' * Real.sqrt (w z) * Real.sqrt (f z)) :=
          mul_le_mul_of_nonneg_left hs hC'
      _ = _ := by ring

/-- eq:glaeser, third clause: `f σ² ≤ C ω²`. -/
theorem mul_sigma_sq_le (hw : ∀ z, 0 < w z) (ha : IsLengthWitness w f a C) (z : Phase d) :
    f z * sigmaOf a f z ^ 2 ≤ max C 0 * w z := by
  unfold sigmaOf
  split_ifs with h
  · have hapos : 0 < a z := (ha.2.2.1 z).2 h
    have h2 := ha.2.2.2.1 z h
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (hw z).le) (sq_nonneg _))
  · rw [zero_pow two_ne_zero, mul_zero]
    exact mul_nonneg (le_max_right _ _) (hw z).le

/-- `f σ^{5/2}` is the extension by zero of `f a^{-5/2}` from `{f > 0}`. -/
theorem mul_sigma_rpow_eq (ha : IsLengthWitness w f a C) :
    (fun z => f z * sigmaOf a f z ^ (5 / 2 : ℝ)) =
      {z | 0 < f z}.indicator (fun z => f z * a z ^ (-(5 / 2 : ℝ))) := by
  funext z
  unfold sigmaOf
  by_cases h : 0 < f z
  · simp only [h, ↓reduceIte]
    rw [indicator_of_mem (show z ∈ {z | 0 < f z} from h),
      Real.inv_rpow ((ha.2.1 z).1), Real.rpow_neg ((ha.2.1 z).1)]
  · simp only [h, ↓reduceIte]
    rw [indicator_of_notMem (show z ∉ {z | 0 < f z} from h),
      Real.zero_rpow (by norm_num), mul_zero]

/-- eq:glaeser, fourth clause: integrability of `f σ^{5/2}`. -/
theorem integrable_mul_sigma_rpow (hf : Continuous f) (ha : IsLengthWitness w f a C) :
    Integrable (fun z => f z * sigmaOf a f z ^ (5 / 2 : ℝ)) := by
  rw [mul_sigma_rpow_eq ha, integrable_indicator_iff (measurableSet_lt measurable_const
    hf.measurable)]
  exact ha.2.2.2.2.2

theorem integral_mul_sigma_rpow (ha : IsLengthWitness w f a C) (hf : Continuous f) :
    ∫ z, f z * sigmaOf a f z ^ (5 / 2 : ℝ) =
      ∫ z in {z | 0 < f z}, f z * a z ^ (-(5 / 2 : ℝ)) := by
  rw [mul_sigma_rpow_eq ha, integral_indicator (measurableSet_lt measurable_const hf.measurable)]


/-! ### 5. Assembly helpers -/

/-- Monotonicity of the eq:length witness in its constant. -/
theorem witness_mono {w f a : Phase d → ℝ} {C C' : ℝ} (hw : ∀ z, 0 < w z) (hCC : C ≤ C')
    (h : IsLengthWitness w f a C) : IsLengthWitness w f a C' := by
  obtain ⟨hL, hI, hpos, hle, hae, hint⟩ := h
  refine ⟨hL, hI, hpos, fun z hz => (hle z hz).trans ?_, ?_, hint⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC (hw z).le) (sq_nonneg _)
  · filter_upwards [hae] with z hz hzpos
    exact (hz hzpos).trans (mul_le_mul_of_nonneg_right hCC hzpos.le)

/-- `f_0 = f₀` for a class solution (pushforward at time zero, continuity). -/
theorem f_zero_eq {K : Pos d → Pos d} {w f₀ : Phase d → ℝ} {T : ℝ} {f : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (hT : 0 ≤ T) : f 0 = f₀ := by
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hp := hsol.pushforward 0 h0
  rw [show Φ 0 = id from funext hsol.flow_zero, Measure.map_id] at hp
  have hc0 : Continuous f₀ := hf.2.1.continuous
  have hc1 : Continuous (f 0) := (hsol.regular 0 h0).1.continuous
  have hae := (withDensity_eq_iff_of_sigmaFinite
    (ENNReal.measurable_ofReal.comp hc0.measurable).aemeasurable
    (ENNReal.measurable_ofReal.comp hc1.measurable).aemeasurable).1 hp
  have heq := (Continuous.ae_eq_iff_eq volume (ENNReal.continuous_ofReal.comp hc0)
    (ENNReal.continuous_ofReal.comp hc1)).1 hae
  funext z
  have := congrFun heq z
  simp only [Function.comp] at this
  exact ((ENNReal.ofReal_eq_ofReal_iff (hf.1.1 z) (hsol.nonneg 0 h0 z)).1 this).symm

/-- A characteristic of bounded acceleration started at `y` stays close to the free shear:
`‖y - ((Φ_t y).1 - t (Φ_t y).2, (Φ_t y).2)‖ ≤ BT + 2BT²`. -/
theorem disp_le {T : ℝ} {F : ℝ → Pos d → Pos d} {B : ℝ≥0}
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B) {Φ : ℝ → Phase d → Phase d}
    (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, F t (Φ t z).1) (Icc 0 T) t)
    (y : Phase d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖y - ((Φ t y).1 - t • (Φ t y).2, (Φ t y).2)‖ ≤ B * T + 2 * (B * T * T) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hB0 : (0 : ℝ) ≤ B := B.2
  have hvel : ∀ u ∈ Icc (0 : ℝ) T, ‖(Φ u y).2 - y.2‖ ≤ B * T := fun u hu => by
    have := KineticRiesz.LaneA.charFlow_vel_sub hB hΦ y le_rfl hu.1 hu.2
    rw [hΦ0, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left hu.2 hB0)
  have hx : ‖(Φ t y).1 - y.1 - t • y.2‖ ≤ B * T * T := by
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have key := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun u => (Φ u y).1 - y.1 - u • y.2) (f' := fun u => (Φ u y).2 - y.2) (C := B * T)
      (fun u hu => by
        have h1 := ((KineticRiesz.LaneA.charFlow_hasDeriv_fst hΦ y (hsub hu)).mono hsub).sub_const y.1
        have h2 := ((hasDerivAt_id u).smul_const y.2).hasDerivWithinAt (s := Icc 0 t)
        have h3 := h1.sub h2
        rw [one_smul] at h3
        exact h3)
      (fun u hu => hvel u (hsub (Ico_subset_Icc_self hu))) t ⟨ht.1, le_rfl⟩
    simp only [hΦ0, zero_smul, sub_self, sub_zero] at key
    exact key.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  have hv := hvel t ht
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · have e1 : (y - ((Φ t y).1 - t • (Φ t y).2, (Φ t y).2)).1 =
        -((Φ t y).1 - y.1 - t • y.2) + t • ((Φ t y).2 - y.2) := by
      simp only [Prod.fst_sub, smul_sub]; abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
    have : t * ‖(Φ t y).2 - y.2‖ ≤ T * (B * T) :=
      mul_le_mul ht.2 hv (norm_nonneg _) hT
    have hBT : 0 ≤ (B : ℝ) * T := mul_nonneg hB0 hT
    nlinarith
  · have e2 : (y - ((Φ t y).1 - t • (Φ t y).2, (Φ t y).2)).2 = -((Φ t y).2 - y.2) := by
      simp only [Prod.snd_sub, neg_sub]
    rw [e2, norm_neg]
    have hBTT : 0 ≤ (B : ℝ) * T * T := mul_nonneg (mul_nonneg hB0 hT) hT
    linarith

end Glaeser

/-! ### 6. eq:glaeser (conditional on the flow node linBackward#flowC1) -/

open Glaeser in
/-- eq:glaeser with the conclusions of E's `linBackward_flowC1` (approved statement 7e968069…) as the
premise `hflow`. Once `linBackward_flowC1` lands, `glaeser` is this theorem applied to it. -/
theorem glaeser_of_flowC1 (hd : 2 ≤ d) {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ}
    (hKb : KernelBounds s CK K) (hr : EqRange d s) {w f₀ : Phase d → ℝ}
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : IsLengthWitness w f₀ a₀ C₀) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hflow : ∃ C : ℝ, ∀ a b : Icc (0 : ℝ) T,
      ContDiff ℝ 1 (Z b a) ∧
      (∀ z, ‖fderiv ℝ (Z b a) z‖ ≤ C) ∧
      (∀ z z', ‖fderiv ℝ (Z b a) z - fderiv ℝ (Z b a) z'‖ ≤ C * ‖z - z'‖) ∧
      ∀ z, ‖Z b a z‖ ≤ C * (1 + ‖z‖)) :
    ∃ C : ℝ, ∃ L : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T,
      LipschitzWith L (aAt a₀ Z t) ∧
      IsLengthWitness (shearWeight w t) (f t) (aAt a₀ Z t) C ∧
      (∀ z, f t z • velScore (f t) z = gradient (fun v : Pos d => f t (z.1, v)) z.2) ∧
      (∀ z, ‖fderiv ℝ (f t) z‖ ≤ C * Real.sqrt (shearWeight w t z) * Real.sqrt (f t z)) ∧
      (∀ z, f t z * sigmaOf (aAt a₀ Z t) (f t) z ^ 2 ≤
        C * shearWeight w t z) ∧
      Integrable (fun z => f t z *
        sigmaOf (aAt a₀ Z t) (f t) z ^ (5 / 2 : ℝ)) ∧
      ∫ z, f t z * sigmaOf (aAt a₀ Z t) (f t) z ^ (5 / 2 : ℝ) ≤ C := by
  obtain ⟨Cf, hCf⟩ := hflow
  set C₁ : ℝ≥0 := ⟨max Cf 0, le_max_right _ _⟩ with hC₁
  have hCf1 : Cf ≤ (C₁ : ℝ) := le_max_left _ _
  have hsd : s < (d : ℝ) - 1 := by
    have := KineticRiesz.Impl.LaneA.ForceC1.one_add_lt_of_eqRange hr; linarith
  obtain ⟨L, B, hL, hB⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb hsd hw hsol
  have hKm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  have hmeas := KineticRiesz.LaneA.weightedCharSol_force_meas hKm hsol hL
  obtain ⟨Cw, hCw0, hH⟩ := KineticRiesz.Impl.LaneA.ForceC1.weight_harnack hw
  set D : ℝ := B * T + 2 * (B * T * T) with hD
  set Cl : ℝ := max C₀ 0 * (Real.exp (Cw * D) + 2 * C₁ + C₁ ^ 2) with hCl
  obtain ⟨L₀, hL₀⟩ := ha₀.1
  set I₀ : ℝ := ∫ z in {z | 0 < f₀ z}, f₀ z * a₀ z ^ (-(5 / 2 : ℝ)) with hI₀
  set Cg : ℝ := max Cl 0 * Real.sqrt (max Cl 0) with hCg
  have hCg0 : 0 ≤ Cg := mul_nonneg (le_max_right _ _) (Real.sqrt_nonneg _)
  set Cfin : ℝ := max (max (max Cl 0) Cg) I₀ with hCfin
  have hClfin : max Cl 0 ≤ Cfin := (le_max_left _ _).trans (le_max_left _ _)
  have hCgfin : Cg ≤ Cfin := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨Cfin, L₀ * C₁, fun t ht => ?_⟩
  set t' : Icc (0 : ℝ) T := ⟨t, ht⟩ with ht'
  set z0 : Icc (0 : ℝ) T := ⟨0, left_mem_Icc.2 T.2⟩ with hz0
  have haAt : aAt a₀ Z t = fun z => a₀ (Z z0 t' z) := by
    funext z
    unfold aAt
    congr 2
    apply Subtype.ext
    exact congrArg Subtype.val (projIcc_of_mem T.2 ht)
  have hinv : ∀ z, Z z0 t' (Φ t z) = z ∧ Φ t (Z z0 t' z) = z := fun z =>
    twoTime_inverse (F := fun r => vlasovForce K (f r)) hL hsol.flow_zero hsol.flow_ode hZ t' z
  let e : Phase d ≃ₜ Phase d :=
    { toFun := Z z0 t'
      invFun := Φ t
      left_inv := fun z => (hinv z).2
      right_inv := fun z => (hinv z).1
      continuous_toFun := (hCf t' z0).1.continuous
      continuous_invFun := hsol.flow_continuous t ht }
  have hΦmp : MeasurePreserving (Φ t) volume volume :=
    (KineticRiesz.LaneA.charFlow_measurePreserving hL hB hmeas hsol.flow_zero hsol.flow_ode
      t ht).2.2
  have hmp : MeasurePreserving e volume volume := by
    have h1 : MeasurePreserving e.symm.toMeasurableEquiv volume volume := hΦmp
    exact h1.symm
  have hT0 : (0 : ℝ) ≤ T := T.2
  have hf0 := f_zero_eq hf hsol hT0
  have hft : ∀ z, f t z = f₀ (e z) := by
    intro z
    have h1 := KineticRiesz.LaneA.charFlow_transport_eq hL hB hmeas hsol.flow_zero hsol.flow_ode
      (fun t ht => (hsol.regular t ht).1.continuous) hsol.nonneg hsol.pushforward t ht (Z z0 t' z)
    rw [(hinv z).2, hf0] at h1
    exact h1
  have hdisp : ∀ z, ‖e z - (z.1 - t • z.2, z.2)‖ ≤ D := by
    intro z
    have := disp_le hB hsol.flow_zero hsol.flow_ode (Z z0 t' z) ht
    rw [(hinv z).2] at this
    exact this
  have hDe : ∀ z, ‖fderiv ℝ e z‖ ≤ C₁ := fun z => ((hCf t' z0).2.1 z).trans hCf1
  have hDL : LipschitzWith C₁ (fderiv ℝ e) := LipschitzWith.of_dist_le_mul fun z z' => by
    rw [dist_eq_norm, dist_eq_norm]
    exact ((hCf t' z0).2.2.1 z z').trans (mul_le_mul_of_nonneg_right hCf1 (norm_nonneg _))
  have hwit : IsLengthWitness (shearWeight w t) (f t) (fun z => a₀ (e z)) Cl :=
    length_transport hw.1 hf.2.1 hf.2.2.1 ha₀ hCw0 hH e hmp (hCf t' z0).1 hDe hDL hdisp hft
  have hwt : ∀ z, 0 < shearWeight w t z := fun z => hw.1 _
  have heL : LipschitzWith C₁ e :=
    lipschitzWith_of_nnnorm_fderiv_le ((hCf t' z0).1.differentiable (by norm_num)) fun z => by
      rw [← NNReal.coe_le_coe, coe_nnnorm]; exact hDe z
  have hfc : ContDiff ℝ 1 (f t) := (hsol.regular t ht).1
  rw [haAt]
  change IsLengthWitness (shearWeight w t) (f t) (fun z => a₀ (e z)) Cl at hwit
  change LipschitzWith (L₀ * C₁) (fun z => a₀ (e z)) ∧
    IsLengthWitness (shearWeight w t) (f t) (fun z => a₀ (e z)) Cfin ∧ _
  refine ⟨hL₀.comp heL, witness_mono hwt ((le_max_left _ _).trans hClfin) hwit,
    smul_velScore (hsol.nonneg t ht), fun z => ?_, fun z => ?_,
    integrable_mul_sigma_rpow hfc.continuous hwit, ?_⟩
  · refine (norm_fderiv_le_sqrt hfc (hsol.nonneg t ht) hwt hwit z).trans ?_
    gcongr
  · exact (mul_sigma_sq_le hwt hwit z).trans
      (mul_le_mul_of_nonneg_right hClfin (hwt z).le)
  · show ∫ z, f t z * sigmaOf (fun z => a₀ (e z)) (f t) z ^ (5 / 2 : ℝ) ≤ Cfin
    rw [integral_mul_sigma_rpow hwit hfc.continuous]
    have hset : {z | 0 < f t z} = e ⁻¹' {z | 0 < f₀ z} := by
      ext z; simp [hft z]
    have hfun : (fun z => f t z * a₀ (e z) ^ (-(5 / 2 : ℝ))) =
        fun z => (fun y => f₀ y * a₀ y ^ (-(5 / 2 : ℝ))) (e z) := by
      funext z; rw [hft z]
    rw [hset, hfun]
    have h1 := hmp.setIntegral_preimage_emb e.measurableEmbedding
      (fun y => f₀ y * a₀ y ^ (-(5 / 2 : ℝ))) {z | 0 < f₀ z}
    calc _ = I₀ := h1
      _ ≤ Cfin := le_max_right _ _

/-! ### 7. eq:glaeser -/

/-- Transport of eq:length and eq:glaeser (l.920-934). For a fixed eq:length witness `(a₀, C₀)` and
`a_t = a₀ ∘ Z_{0,t}`, uniformly in `t ∈ [0,T]` with `T < T_*`: `a_t` is uniformly Lipschitz,
eq:length holds for `(f_t, a_t, w_t)`, and eq:glaeser holds with `ω² = w_t`, `σ_t = 1/a_t`. -/
theorem glaeser (hd : 2 ≤ d) {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ}
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s) {w f₀ : Phase d → ℝ}
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : IsLengthWitness w f₀ a₀ C₀) {T : ℝ≥0} (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) :
    ∃ C : ℝ, ∃ L : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T,
      LipschitzWith L (aAt a₀ Z t) ∧
      IsLengthWitness (shearWeight w t) (f t) (aAt a₀ Z t) C ∧
      (∀ z, f t z • velScore (f t) z = gradient (fun v : Pos d => f t (z.1, v)) z.2) ∧
      (∀ z, ‖fderiv ℝ (f t) z‖ ≤ C * Real.sqrt (shearWeight w t z) * Real.sqrt (f t z)) ∧
      (∀ z, f t z * sigmaOf (aAt a₀ Z t) (f t) z ^ 2 ≤
        C * shearWeight w t z) ∧
      Integrable (fun z => f t z *
        sigmaOf (aAt a₀ Z t) (f t) z ^ (5 / 2 : ℝ)) ∧
      ∫ z, f t z * sigmaOf (aAt a₀ Z t) (f t) z ^ (5 / 2 : ℝ) ≤ C := by
  exact glaeser_of_flowC1 hd hK2 hKb hr hw hf ha₀ hsol hZ
    (KineticRiesz.LaneE.linBackward_flowC1 hd hK2 hs hKb hr hw hf
      (by rwa [ENNReal.ofReal_coe_nnreal] at hT) hsol hZ)

end KineticRiesz.Impl.LaneB.Vacuum
