module
public import KineticRiesz.Pro.MainCMidPrincipal
public import KineticRiesz.Pro.MainCMidJac

/-! Deterministic globally bounded matrix tests for the position and
velocity blocks, with the exact scaling in the gradient proposition. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneC.LemPairAux Fine
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneE.Criterion
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {r₀ M δ H α t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

variable {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ} {r b h : ℝ}
namespace Mid

open KineticRiesz.Impl.LaneC.PropGradientAux

def block (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (B : Bool) (u t : ℝ) (z : Phase d) : Pos d →L[ℝ] Pos d :=
  if B then velJacAt Zf u t z else posJac Zf u t z

def factor (C h : ℝ) (B : Bool) : ℝ := if B then C*h else C

def testMatrix (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (C h t : ℝ) (B : Bool) (u : ℝ) (z : Phase d) : Pos d →L[ℝ] Pos d :=
  (factor C h B)⁻¹ • block Zf B (min t (max (max (t-h) 0) u)) t z

variable {C : ℝ}

theorem testMatrix_cont (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) (C h t : ℝ) (B : Bool) :
    Continuous (Function.uncurry (testMatrix Zf C h t B)) := by
  have hF := (flowAt_regular hd hK2 hs hKb hr hw hsol hZ).2.2.1
  have hj : Continuous fun p : ℝ × Phase d =>
      fderiv ℝ (flowAt Zf (min t (max (max (t-h) 0) p.1)) t) p.2 :=
    hF.comp ((continuous_const.min (continuous_const.max continuous_fst)).prodMk
      (continuous_const.prodMk continuous_snd))
  cases B
  · exact (continuous_const (y:=(factor C h false)⁻¹)).smul
      ((continuous_const (y:=ContinuousLinearMap.fst ℝ (Pos d) (Pos d))).clm_comp
        (hj.clm_comp (continuous_const (y:=ContinuousLinearMap.inl ℝ (Pos d) (Pos d)))))
  · exact (continuous_const (y:=(factor C h true)⁻¹)).smul
      ((continuous_const (y:=ContinuousLinearMap.fst ℝ (Pos d) (Pos d))).clm_comp
        (hj.clm_comp (continuous_const (y:=ContinuousLinearMap.inr ℝ (Pos d) (Pos d)))))

theorem factor_pos (hc : 0 < C) (hh : 0 < h) (B : Bool) : 0 < factor C h B := by
  cases B <;> simp only [factor,Bool.false_eq_true,↓reduceIte] <;> positivity

theorem testMatrix_le (hj : jacControl Zf C) (ht : t ∈ Icc (0:ℝ) T)
    (hh : 0 < h) (B : Bool) (u : ℝ) (z : Phase d) : ‖testMatrix Zf C h t B u z‖ ≤ 1 := by
  have h₁ : max (t-h) 0 ≤ t := max_le (sub_le_self _ hh.le) ht.1
  have h₂ := hj.2 t ht h hh (min t (max (max (t-h) 0) u))
    ⟨le_min h₁ (le_max_left _ _),min_le_left _ _⟩ z z
  rw [testMatrix,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (factor_pos hj.1 hh B)),
    inv_mul_le_iff₀ (factor_pos hj.1 hh B),mul_one]
  cases B
  · exact h₂.1
  · exact h₂.2.1

theorem testMatrix_on (hj : jacControl Zf C) (hh : 0 < h)
    (hu : u ∈ Icc (max (t-h) 0) t) (B : Bool) (z : Phase d) (v : Pos d) :
    factor C h B • testMatrix Zf C h t B u z v = block Zf B u t z v := by
  rw [testMatrix,max_eq_right hu.1,min_eq_right hu.2,smul_apply,smul_inv_smul₀ (factor_pos hj.1 hh B).ne']

theorem joint_scale (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) (hH : 0 < H) (α : ℝ)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) T) (hh : 0 < h)
    (ζ : ℝ) (I : Finset (Fin N))
    {ξ : ℝ → ℝ} (hξ : Measurable ξ) (hξ1 : ∀ u, |ξ u| ≤ 1)
    (hj : jacControl Zf C) (A B : Bool) (z : Config d N) :
    let l := max (t-h) 0
    let D := fun (i j : Fin N) (u : ℝ) => block Zf B u t (z i) (Afield K χ r₀ M δ H α f Zf I z i j t A)
    let F := joint K χ ψ r₀ M δ H α r b f a₀ Zf I ξ z t ζ D
    let Q := Qgrad K χ ψ r₀ M δ H α r b h l t ζ f a₀ Zf I ξ (testMatrix Zf C h t B) A
    (∀ i j, IntervalIntegrable (F i j) volume l t) ∧
      h * pairAggr I (fun i j => ∫ u in l..t, F i j u) =
        factor C h B * (Q true true z - Q false false z) := by
  intro l D F Q
  let P := testMatrix Zf C h t B
  let D' := fun (i j : Fin N) (u : ℝ) => P u (z i) (Afield K χ r₀ M δ H α f Zf I z i j t A)
  let F' := joint K χ ψ r₀ M δ H α r b f a₀ Zf I ξ z t ζ D'
  have hP := (testMatrix_cont hd hK2 hs hKb hr hw hsol hZ C h t B).stronglyMeasurable
  obtain ⟨hI,he⟩ := joint_eq hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb ht hh ζ I hξ hξ1 hP (testMatrix_le hj ht hh B) A z
  have hl : l ≤ t := max_le (sub_le_self _ hh.le) ht.1
  have hc (i j u) (hu : u ∈ uIcc l t) : F i j u = factor C h B * F' i j u := by
    rw [uIcc_of_le hl] at hu
    have hv (k m) : D k m u = factor C h B • D' k m u :=
      (testMatrix_on hj hh hu B _ _).symm
    simp only [F,F',joint,hv,← smul_sub,map_smul,real_inner_smul_right]
    ring
  refine ⟨?_,?_⟩
  · intro i j
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hl]
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).1 (hI i j)
    refine (Integrable.const_mul hi (factor C h B)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact (hc i j u ((uIcc_of_le hl).symm ▸ Ioc_subset_Icc_self hu)).symm
  · have hint (i j) : (∫ u in l..t, F i j u) = factor C h B * ∫ u in l..t, F' i j u := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr (hc i j)
    rw [← he]
    simp only [hint,pairAggr,← Finset.mul_sum,F',D',P]
    ring


def principal (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H α r b : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ)
    {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (h t ζ : ℝ)
    (I : Finset (Fin N)) (ξ : ℝ → ℝ) (A B : Bool) (z : Config d N) : ℝ :=
  let D := fun (i j : Fin N) (u : ℝ) => block Zf B u t (z i) (Afield K χ r₀ M δ H α f Zf I z i j t A)
  let F := joint K χ ψ r₀ M δ H α r b f a₀ Zf I ξ z t ζ D
  pairAggr I (fun i j => ∫ u in max (t-h) 0..t, F i j u)

theorem principal_bound (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) (hH : 0 < H) (α : ℝ)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) T) (hh : 0 < h)
    (ζ : ℝ) (I : Finset (Fin N))
    {ξ : ℝ → ℝ} (hξ : Measurable ξ) (hξ1 : ∀ u, |ξ u| ≤ 1)
    (hj : jacControl Zf C) (A B : Bool) {R : ℝ≥0∞}
    (hG : ∀ P : ℝ → Phase d → Pos d →L[ℝ] Pos d, StronglyMeasurable (Function.uncurry P) →
      (∀ u z, ‖P u z‖ ≤ 1) → ∀ o : Bool, eLpNorm
        (Qgrad K χ ψ r₀ M δ H α r b h (max (t-h) 0) t ζ f a₀ Zf I ξ P A o o) 2 (densAtN f t N) ≤ R) :
    eLpNorm (principal K χ ψ r₀ M δ H α r b f a₀ Zf h t ζ I ξ A B) 2 (densAtN f t N) ≤
      ENNReal.ofReal (factor C h B / h) * (R + R) := by
  let P := testMatrix Zf C h t B
  let Q := Qgrad K χ ψ r₀ M δ H α r b h (max (t-h) 0) t ζ f a₀ Zf I ξ P A
  have hP := (testMatrix_cont hd hK2 hs hKb hr hw hsol hZ C h t B).stronglyMeasurable
  have hQ := hG P hP (testMatrix_le hj ht hh B)
  have he : principal K χ ψ r₀ M δ H α r b f a₀ Zf h t ζ I ξ A B =
      (factor C h B / h) • (Q true true - Q false false) := by
    funext z
    have hq := (joint_scale hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb ht hh ζ I hξ hξ1 hj A B z).2
    change _ = factor C h B / h * (Q true true z - Q false false z)
    rw [div_mul_eq_mul_div,eq_div_iff hh.ne',mul_comm]
    exact hq
  rw [he,eLpNorm_const_smul,Real.enorm_eq_ofReal (div_pos (factor_pos hj.1 hh B) hh).le]
  exact mul_le_mul_right ((eLpNorm_sub_le (by norm_num)).trans (add_le_add (hQ true) (hQ false))) _

#print axioms joint_scale
#print axioms principal_bound
end Mid
end KineticRiesz.Pro.MainC
