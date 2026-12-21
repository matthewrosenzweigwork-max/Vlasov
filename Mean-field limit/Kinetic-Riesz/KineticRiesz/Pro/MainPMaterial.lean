module
public import KineticRiesz.Pro.MainPCombo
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
open KineticRiesz.Impl.LaneE.Criterion

def totalError (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ α r b h : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (t : ℝ) (z : Config d N) : ℝ :=
  ((N:ℝ)-1)⁻¹ * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), residual K χ ψ r₀ M δ α r b h f a₀ Zf t i j z

theorem fine_material (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ) (hr₀ : 0 < r₀) (hM : 0 < M)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (δ α : ℝ) (hh : 0 < h) (hN : 2 ≤ N) :
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), ∀ᵐ z ∂prodLaw (f t) N,
      material K (fine K χ ψ r₀ M δ α r b h f a₀ Zf) t z =
        (fineC K χ ψ r b f (aAt a₀ Zf) t z - Tfine K χ ψ r₀ M δ h α r b h (max (t-h) 0) t f a₀ Zf Finset.univ Finset.univ (fun _ => 1) z) +
          totalError K χ ψ r₀ M δ α r b h f a₀ Zf t z := by
  let B := fineB (N:=N) K χ ψ r₀ M δ α r b h f a₀ Zf
  have hdif : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), ∀ᵐ z,
      ∀ i j : Fin N, DifferentiableAt ℝ (B i j) (t,z) := by
    simp only [ae_all_iff]
    exact fun i j => ae_diff_time (fineB_lip hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM ha₀ hT hψ hrpos hb δ α hh i j)
  have hne (x : ℝ) : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ x := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem measurableSet_Icc,hdif,ae_restrict_of_ae (hne 0),
    ae_restrict_of_ae (hne T)] with t ht hD ht0 htT
  have ht' : t ∈ Ioo (0:ℝ) T := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),lt_of_le_of_ne ht.2 htT⟩
  have hpair := ae_all_iff.mpr fun i : Fin N => ae_all_iff.mpr fun j : Fin N =>
    pair_material hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM ha₀ hT hψ hrpos hb δ α hh ht' hN i j
  have hp := isProbDensity_of_continuous (hsol.regular t ht).1.continuous (hsol.nonneg t ht)
    (isProbabilityMeasure_densMeas_sol hf₀ hsol ht)
  rw [prodLaw_eq_withDensity hp]
  rw [ae_iff]
  apply withDensity_absolutelyContinuous
  rw [← ae_iff]
  filter_upwards [hD,hpair] with z hz hZ'
  have hsum := HasFDerivAt.fun_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) =>
    HasFDerivAt.fun_sum (fun j (_ : j ∈ Finset.univ.filter (fun j => j ≠ i)) =>
      (hz i j).hasFDerivAt))
  have hfd : fderiv ℝ (fine K χ ψ r₀ M δ α r b h f a₀ Zf) (t,z) = ((N:ℝ)-1)⁻¹ • ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), fderiv ℝ (B i j) (t,z) := by
    rw [show fine K χ ψ r₀ M δ α r b h f a₀ Zf (N:=N) = _ from funext (fine_eq (K:=K) (χ:=χ) (ψ:=ψ) (r₀:=r₀) (M:=M) (δ:=δ) (α:=α) (r:=r) (b:=b) (f:=f) (a₀:=a₀) (Zf:=Zf) hh)]
    exact (hsum.const_smul (((N:ℝ)-1)⁻¹)).fderiv
  unfold material
  rw [hfd]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.sum_apply,
    fineC,Tfine,totalError,one_mul,← mul_add,← mul_sub,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine congrArg (((N:ℝ)-1)⁻¹ * ·) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  exact hZ' i j (hz i j)

#print axioms fine_material
end Fine
end KineticRiesz.Pro.MainC
