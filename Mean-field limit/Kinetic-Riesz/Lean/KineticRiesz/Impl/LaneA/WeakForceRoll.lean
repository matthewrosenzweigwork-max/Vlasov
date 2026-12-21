module
public import KineticRiesz.Impl.LaneA.WeakRoll
public import KineticRiesz.Impl.LaneA.LemEstPicFlow
public import KineticRiesz.LaneE.FlowC1
public import KineticRiesz.Impl.LaneA.LemEstPicClass
public import KineticRiesz.Impl.LaneA.LemEstPicFix
public import KineticRiesz.Impl.LaneA.CharFlow
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import KineticRiesz.Impl.LaneA.KernelGradBound
public import KineticRiesz.Impl.LaneA.WeightedConsequencesTypes
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ENNReal ContDiff
namespace KineticRiesz.Impl.LaneA.WeakEnvelope
open KineticRiesz.Impl.LaneA.Attractive
variable {d : ℕ} {T : ℝ}

variable {μ ν : ℝ → ProbabilityMeasure (Z d)} {G F : ℝ → E d → E d}
variable {t L : ℝ}

open KineticRiesz.LaneA
open scoped NNReal

variable {s CK : ℝ} {K : E d → E d} {w f₀ : Z d → ℝ}
variable {f : ℝ → Z d → ℝ} {Φ : ℝ → Z d → Z d}

variable {R : ℝ} {e : Z d → Z d}

variable {S : ℝ} {b a₁ : ℝ → ℝ}


open LemEstPicClass
variable {B M : ℝ}


open KineticRiesz.LaneE
variable {Y Y' : ℝ → ℝ → Z d → Z d}

variable {C D J : ℝ} {g : Z d → ℝ}
open KineticRiesz.Impl.LaneA.ForceC1

variable {H : ℝ}

/-- Weighted convolution operator, uniformly for the shifted absolute time.
This adapts the pinned ForceC1 proof but separates the first-order budget C
from the bound D on the oscillation of the derivative. -/
def Budget (M : ℝ) (w : Z d → ℝ) (K : E d → E d) :=
  ∀ u : ℝ, ∀ x : E d, Integrable (fun q : Phase d => shearWeight w u (x - q.1, q.2) * ‖K q.1‖) ∧
  ∫ q : Phase d, shearWeight w u (x - q.1, q.2) * ‖K q.1‖ ≤ M

theorem force_roll (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hw : IsAdmissibleWeight w) (hM0 : 0 ≤ M) (hMint : Budget M w K)
    (hC : 0 ≤ C) (hD : 0 ≤ D) {u : ℝ} (hg : Roll u C D w g) :
    (∀ x, Integrable (fun p : Phase d => g p • K (x - p.1))) ∧
    ContDiff ℝ 1 (vlasovForce K g) ∧
    (∀ x, ‖vlasovForce K g x‖ ≤ C * M) ∧ (∀ x, ‖fderiv ℝ (vlasovForce K g) x‖ ≤ C * M) ∧
    ∀ x y, ‖fderiv ℝ (vlasovForce K g) x - fderiv ℝ (vlasovForce K g) y‖ ≤
      (D * M + 2*C*M) * ‖x-y‖ := by
  obtain ⟨Cw, hCw0, hH⟩ := weight_harnack hw
  set E : ℝ := Real.exp Cw with hEdef
  have hE : 0 < E := Real.exp_pos _
  set Cfin : ℝ := D * M + 2 * C * M with hCfin
  have hCM : 0 ≤ C * M := mul_nonneg hC hM0
  have hDM : 0 ≤ D * M := mul_nonneg hD hM0
  have hCfin0 : 0 ≤ Cfin := by positivity
  have hKm := kernel_aestronglyMeasurable hd hK2
  have hgC1 := hg.reg
  set W : Phase d → ℝ := shearWeight w u with hWdef
  have hb0' : ∀ z, ‖g z‖ ≤ C * W z := fun z => by
    rw [Real.norm_of_nonneg (hg.nn z)];exact hg.size z
  have hb1' := hg.grad
  have hWH : ∀ (z : Phase d) (h : Pos d), ‖h‖ ≤ 1 → W (z + (h, 0)) ≤ E * W z := by
    intro z h hh
    have h1 := hH (z.1 - u • z.2, z.2) (h, 0)
    rw [norm_mk_zero] at h1
    have h2 : Real.exp (Cw * ‖h‖) ≤ E := Real.exp_le_exp.2 (by nlinarith [norm_nonneg h])
    calc W (z + (h, 0)) = w ((z.1 - u • z.2, z.2) + (h, 0)) := shear_add_mk_zero w u z h
      _ ≤ Real.exp (Cw * ‖h‖) * w (z.1 - u • z.2, z.2) := h1
      _ ≤ E * W z := mul_le_mul_of_nonneg_right h2 (hw.1 _).le
  have hshift : ∀ (x x' : Pos d) (q : Phase d),
      ((x' - q.1, q.2) : Phase d) = (x - q.1, q.2) + (x' - x, 0) := fun x x' q => by
    simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq, and_true]; abel
  -- change of variables `p = (x - y, v)`
  have hmp : ∀ x : Pos d, MeasurePreserving (fun q : Phase d => ((x - q.1, q.2) : Phase d))
      volume volume := fun x => by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_sub_left volume x).prod (MeasurePreserving.id volume)
  have hemb : ∀ x : Pos d, MeasurableEmbedding (fun q : Phase d => ((x - q.1, q.2) : Phase d)) :=
    fun x => by
      have e : (fun q : Phase d => ((x - q.1, q.2) : Phase d)) =
          ⇑((Homeomorph.subLeft x).prodCongr (Homeomorph.refl (Pos d))) := by funext q; rfl
      rw [e]; exact Homeomorph.measurableEmbedding _
  set Fi : Pos d → Phase d → Pos d := fun x q => g (x - q.1, q.2) • K q.1 with hFi
  set Fd : Pos d → Phase d → (Pos d →L[ℝ] Pos d) := fun x q =>
    ((fderiv ℝ g (x - q.1, q.2)).comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))).smulRight
      (K q.1) with hFd
  have hF : vlasovForce K g = fun x => ∫ q : Phase d, Fi x q := by
    funext x
    rw [vlasovForce, ← (hmp x).integral_comp (hemb x)]
    simp only [hFi, sub_sub_cancel]
  have hgc : Continuous g := hgC1.continuous
  have hDgc : Continuous (fderiv ℝ g) := hgC1.continuous_fderiv (by norm_num)
  have hFim : ∀ x, AEStronglyMeasurable (Fi x) volume := fun x =>
    (hgc.comp (by fun_prop)).aestronglyMeasurable.smul hKm
  have hFdm : ∀ x, AEStronglyMeasurable (Fd x) volume := fun x =>
    (ContinuousLinearMap.smulRightL ℝ (Pos d) (Pos d)).continuous₂.comp_aestronglyMeasurable₂
      ((hDgc.comp (by fun_prop : Continuous fun q : Phase d => ((x - q.1, q.2) : Phase d))).clm_comp
        continuous_const).aestronglyMeasurable hKm
  have hnFi : ∀ x q, ‖Fi x q‖ ≤ C * (W (x - q.1, q.2) * ‖K q.1‖) := fun x q => by
    simp only [hFi, norm_smul]
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hb0' _) (norm_nonneg _)
  have hnFd : ∀ x q, ‖Fd x q‖ ≤ C * (W (x - q.1, q.2) * ‖K q.1‖) := fun x q => by
    simp only [hFd, ContinuousLinearMap.norm_smulRight_apply]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((norm_comp_inl_le _).trans (hb1' _)) (norm_nonneg _)
  have hFiint : ∀ x, Integrable (Fi x) := fun x =>
    ((hMint u x).1.const_mul C).mono' (hFim x) (Filter.Eventually.of_forall (hnFi x))
  have hFdint : ∀ x, Integrable (Fd x) := fun x =>
    ((hMint u x).1.const_mul C).mono' (hFdm x) (Filter.Eventually.of_forall (hnFd x))
  have hdiff : ∀ (q : Phase d) (x' : Pos d), HasFDerivAt (fun x => Fi x q) (Fd x' q) x' := by
    intro q x'
    have h1 : HasFDerivAt (fun x : Pos d => ((x - q.1, q.2) : Phase d))
        (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)) x' :=
      ((hasFDerivAt_id x').sub_const q.1).prodMk (hasFDerivAt_const q.2 x')
    exact (((hgC1.differentiable (by norm_num)) _).hasFDerivAt.comp x' h1).smul_const (K q.1)
  have hDer : ∀ x, HasFDerivAt (vlasovForce K g) (∫ q : Phase d, Fd x q) x := by
    intro x
    rw [hF]
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x one_pos)
      (Filter.Eventually.of_forall hFim) (hFiint x) (hFdm x) ?_
      ((hMint u x).1.const_mul (C * E)) (Filter.Eventually.of_forall fun q x' _ => hdiff q x')
    filter_upwards with q x' hx'
    have hx1 : ‖x' - x‖ ≤ 1 := by rw [mem_ball, dist_eq_norm] at hx'; exact hx'.le
    calc ‖Fd x' q‖ ≤ C * (W (x' - q.1, q.2) * ‖K q.1‖) := hnFd x' q
      _ ≤ C * (E * W (x - q.1, q.2) * ‖K q.1‖) := by
          rw [hshift x x' q]
          gcongr
          exact hWH _ _ hx1
      _ = C * E * (W (x - q.1, q.2) * ‖K q.1‖) := by ring
  have hfd : fderiv ℝ (vlasovForce K g) = fun x => ∫ q : Phase d, Fd x q :=
    funext fun x => (hDer x).fderiv
  have hint_le : ∀ x, ∫ q : Phase d, C * (W (x - q.1, q.2) * ‖K q.1‖) ≤ C * M := fun x => by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hMint u x).2 hC
  have hFb : ∀ x, ‖vlasovForce K g x‖ ≤ C * M := fun x => by
    rw [hF]
    exact (norm_integral_le_of_norm_le ((hMint u x).1.const_mul C)
      (Filter.Eventually.of_forall (hnFi x))).trans (hint_le x)
  have hDFb : ∀ x, ‖∫ q : Phase d, Fd x q‖ ≤ C * M := fun x =>
    (norm_integral_le_of_norm_le ((hMint u x).1.const_mul C)
      (Filter.Eventually.of_forall (hnFd x))).trans (hint_le x)
  -- Lipschitz bound on `∇F`
  have hLip : ∀ x x' : Pos d, dist (∫ q : Phase d, Fd x' q) (∫ q : Phase d, Fd x q) ≤ Cfin * dist x' x := by
    intro x x'
    rw [dist_eq_norm, ← integral_sub (hFdint x') (hFdint x)]
    by_cases hxx : dist x' x ≤ 1
    · have hx1 : ‖x' - x‖ ≤ 1 := by rwa [dist_eq_norm] at hxx
      set h : Phase d := (x' - x, 0) with hh
      have hbd : ∀ᵐ q ∂(volume : Measure (Phase d)), ‖Fd x' q - Fd x q‖ ≤
          D * dist x' x * (W (x - q.1, q.2) * ‖K q.1‖) := by
        filter_upwards with q
        set z : Phase d := (x - q.1, q.2) with hz
        have hG := hg.lip (z+h) z (by rw [add_sub_cancel_left,hh,norm_mk_zero];exact hx1)
        rw [add_sub_cancel_left] at hG
        have ezh : z + h = (x' - q.1, q.2) := by rw [hz, hh, ← hshift]
        rw [ezh, hh, norm_mk_zero, show ‖x' - x‖ = dist x' x from (dist_eq_norm x' x).symm] at hG
        have e2 : Fd x' q - Fd x q =
            ((fderiv ℝ g (x' - q.1, q.2)).comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))).smulRight
              (K q.1) -
            ((fderiv ℝ g z).comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))).smulRight (K q.1) := rfl
        rw [e2]
        refine (smulRight_sub_norm_le _ _ _).trans ?_
        rw [← ContinuousLinearMap.sub_comp]
        calc ‖(fderiv ℝ g (x' - q.1, q.2) - fderiv ℝ g z).comp
                (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))‖ * ‖K q.1‖
            ≤ ‖fderiv ℝ g (x' - q.1, q.2) - fderiv ℝ g z‖ * ‖K q.1‖ :=
              mul_le_mul_of_nonneg_right (norm_comp_inl_le _) (norm_nonneg _)
          _ ≤ D * W z * dist x' x * ‖K q.1‖ :=
              mul_le_mul_of_nonneg_right hG (norm_nonneg _)
          _ = D * dist x' x * (W z * ‖K q.1‖) := by ring
      calc ‖∫ q : Phase d, (Fd x' q - Fd x q)‖
          ≤ ∫ q : Phase d, D * dist x' x * (W (x - q.1, q.2) * ‖K q.1‖) :=
            norm_integral_le_of_norm_le ((hMint u x).1.const_mul _) hbd
        _ = D * dist x' x * ∫ q : Phase d, W (x - q.1, q.2) * ‖K q.1‖ := integral_const_mul _ _
        _ ≤ D * dist x' x * M :=
            mul_le_mul_of_nonneg_left (hMint u x).2 (by positivity)
        _ ≤ Cfin * dist x' x := by
            have : D * dist x' x * M = (D * M) * dist x' x := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    · have hxx' : 1 < dist x' x := lt_of_not_ge hxx
      calc ‖∫ q : Phase d, (Fd x' q - Fd x q)‖ = ‖(∫ q : Phase d, Fd x' q) - ∫ q : Phase d, Fd x q‖ := by
            rw [integral_sub (hFdint x') (hFdint x)]
        _ ≤ ‖∫ q : Phase d, Fd x' q‖ + ‖∫ q : Phase d, Fd x q‖ := norm_sub_le _ _
        _ ≤ 2 * C * M := by linarith [hDFb x', hDFb x]
        _ ≤ 2 * C * M * dist x' x := le_mul_of_one_le_right (by positivity) hxx'.le
        _ ≤ Cfin * dist x' x := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  have hLipW : LipschitzWith Cfin.toNNReal (fderiv ℝ (vlasovForce K g)) := by
    rw [hfd]
    refine LipschitzWith.of_dist_le_mul fun x x' => ?_
    rw [Real.coe_toNNReal _ hCfin0]
    exact hLip x' x
  have hint (x) : Integrable (fun p : Phase d => g p • K (x - p.1)) := by
    apply ((hmp x).integrable_comp_emb (hemb x)).mp
    simpa only [Function.comp_def, sub_sub_cancel,hFi] using hFiint x
  refine ⟨hint,contDiff_one_iff_fderiv.2 ⟨fun x => (hDer x).differentiableAt,hLipW.continuous⟩,
    hFb,?_,?_⟩
  · rw [hfd];exact hDFb
  · intro x y
    rw [hfd,← dist_eq_norm,← dist_eq_norm]
    exact hLip y x

end KineticRiesz.Impl.LaneA.WeakEnvelope
