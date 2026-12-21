module
public import KineticRiesz.Pro.MainPFamily
public import KineticRiesz.Pro.MainCGLip

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Exponents
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ α r b h t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

namespace Fine

theorem flow_family (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (a : ℝ) : Family (fun u => flowAt Zf u a) := by
  obtain ⟨hD,hc,_,L,hL⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  refine ⟨hc.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)),
    fun _ _ _ _ => ⟨L.toNNReal,fun u _ => ?_⟩⟩
  exact (lipschitzWith_of_nnnorm_fderiv_le (fun x => (hD u a x).differentiableAt) fun x => by
    rw [← NNReal.coe_le_coe,coe_nnnorm]; exact (hL _ _ _).trans (Real.le_coe_toNNReal _)).lipschitzOnWith

theorem jac_family (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) :
    Family fun p : ℝ × ℝ => velJacAt Zf p.1 p.2 := by
  obtain ⟨_,_,hc,_⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨L,hL,hLip⟩ := flowAt_jac_lip hd hK2 hs hKb hr hw hsol hZ
  refine ⟨?_,fun _ _ _ _ => ⟨⟨L,hL⟩,fun p _ => LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_⟩⟩
  · have hc' : Continuous fun p : (ℝ × ℝ) × Phase d =>
        fderiv ℝ (flowAt Zf p.1.1 p.1.2) p.2 :=
      hc.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    exact continuous_const.clm_comp (hc'.clm_comp continuous_const)
  · rw [dist_eq_norm,dist_eq_norm]
    let J := fderiv ℝ (flowAt Zf p.1 p.2)
    have he : velJacAt Zf p.1 p.2 x - velJacAt Zf p.1 p.2 y =
        (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
          ((J x - J y).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) := by
      simp only [velJacAt, J, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    rw [he]
    exact norm_fst_comp_inr_le.trans (hLip _ _ _ _)

def score (ψ : ℝ → ℝ) (b : ℝ) (a₀ : Phase d → ℝ) (f : ℝ → Phase d → ℝ)
    {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (u : ℝ) (x : Phase d) :=
  ψ (aAt a₀ Zf u x / b) • velScore (f (projIcc 0 (T:ℝ) T.2 u)) x

theorem score_family (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hb : b ∈ Ioc (0:ℝ) 1) :
    Family (score ψ b a₀ f Zf) := by
  refine ⟨regScore_joint_continuous hd hs hK2 hKb hr hw hf₀ ha₀ hT hψ hsol hZ hb.1,
    fun U hU S hS => ?_⟩
  obtain ⟨Cs,hSB⟩ := scorebounds hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hψ
  obtain ⟨Cl,hCL⟩ := regScore_local_lip hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hψ
  have hb0 := hb.1
  refine ⟨⟨(|Cl|+2*|Cs|) * (b⁻¹)^2,by positivity⟩,fun u _ =>
    LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_⟩
  let v := projIcc 0 (T:ℝ) T.2 u
  have he : score ψ b a₀ f Zf u = regScore ψ b (aAt a₀ Zf v) (f v) := by
    have hv : projIcc 0 (T:ℝ) T.2 (v : ℝ) = v := projIcc_of_mem T.2 v.2
    exact congrArg (fun w : Icc (0:ℝ) T => fun z : Phase d =>
      ψ (a₀ (Zf ⟨0, left_mem_Icc.2 T.2⟩ w z) / b) • velScore (f v) z) hv.symm
  have ha (x) : 0 < aAt a₀ Zf v x + b := add_pos_of_nonneg_of_pos (ha₀.2.1 _).1 hb0
  have hL (x) : (aAt a₀ Zf v x + b)⁻¹ ≤ b⁻¹ :=
    inv_anti₀ hb0 (le_add_of_nonneg_left (ha₀.2.1 _).1)
  have hs' (x) : ‖regScore ψ b (aAt a₀ Zf v) (f v) x‖ ≤ |Cs| * b⁻¹ :=
    ((hSB b hb v v.2).2.1 x).trans (mul_le_mul (le_abs_self _) (hL x) (inv_nonneg.mpr (ha x).le)
      (abs_nonneg _))
  rw [he,dist_eq_norm,dist_eq_norm]
  change _ ≤ (|Cl|+2*|Cs|) * (b⁻¹)^2 * _
  by_cases hxy : ‖x-y‖ ≤ b
  · exact ((hCL b hb v v.2 y x hxy).1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul
        ((le_abs_self _).trans (le_add_of_nonneg_right (by positivity)))
        (pow_le_pow_left₀ (inv_nonneg.mpr (ha y).le) (hL y) 2) (sq_nonneg _) (by positivity))
        (norm_nonneg _))
  refine (norm_sub_le _ _).trans ((add_le_add (hs' x) (hs' y)).trans ?_)
  rw [← two_mul]
  calc 2 * (|Cs| * b⁻¹) = 2 * |Cs| * b⁻¹ ^ 2 * b := by field_simp
       _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _))
          (sq_nonneg _)) (le_of_not_ge hxy) hb0.le (by positivity)

#print axioms flow_family
#print axioms jac_family
#print axioms score_family
end Fine
end KineticRiesz.Pro.MainC
