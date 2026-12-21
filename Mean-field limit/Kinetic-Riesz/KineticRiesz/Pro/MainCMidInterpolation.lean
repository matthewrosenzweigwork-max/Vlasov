module
public import KineticRiesz.Pro.MainCMidTest
public import KineticRiesz.Pro.MainCMidError

/-! Principal term and pointwise interpolation error for Mid.W, with
a common deletion set for the endpoints and sources. -/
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

def rawInterp (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H α r b : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ)
    {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (I : Finset (Fin N)) (ξ : ℝ → ℝ)
    (t ζ : ℝ) (z : Config d N) (i j : Fin N) (u : ℝ) : ℝ :=
  let U := fun i j => Ushift K χ r₀ M δ H α f Zf I z i j t
  let X := fun i j u => shiftedX Zf t u (z i) (U i j)
  let V := fun i j u => shiftedV Zf t u (z i) (U i j)
  let S := fun i => midScore ψ b t f a₀ Zf (z i)
  gradTerm (Kr K χ r) ξ S X V ζ u i j

def interpError (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H α r b : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ)
    {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (I : Finset (Fin N)) (ξ : ℝ → ℝ)
    (t ζ : ℝ) (z : Config d N) (i j : Fin N) (u : ℝ) : ℝ :=
  let D := fun (i j : Fin N) (u : ℝ) => velJacAt Zf u t (z i)
    (Afield K χ r₀ M δ H α f Zf I z i j t false)
  rawInterp K χ ψ r₀ M δ H α r b f a₀ Zf I ξ t ζ z i j u +
    H * joint K χ ψ r₀ M δ H α r b f a₀ Zf I ξ z t ζ D i j u

theorem interpError_eval (hH : 0 < H)
    (I : Finset (Fin N)) (ξ : ℝ → ℝ) (t ζ : ℝ)
    (z : Config d N) (i j : Fin N) (u : ℝ) :
    let U := fun i j => Ushift K χ r₀ M δ H α f Zf I z i j t
    let S := midScore ψ b t f a₀ Zf (z i) u
    let Y := hitDiff K χ r₀ M δ H α f Zf I (Sum.inr (Sum.inl ζ)) z i j t u
    let R := fun i j => shiftedV Zf t u (z i) (U i j) ζ - velJacAt Zf u t (z i) (U i j)
    interpError K χ ψ r₀ M δ H α r b f a₀ Zf I ξ t ζ z i j u =
      ξ u * inner ℝ S (fderiv ℝ (Kr K χ r) Y (R j i - R i j)) := by
  intro U S Y R
  simp only [interpError,rawInterp,joint,Afield,Bool.false_eq_true,↓reduceIte]
  rw [mul_left_comm H,← real_inner_smul_right,← map_smul,smul_sub,← map_smul,
    ← map_smul,smul_inv_smul₀ hH.ne',smul_inv_smul₀ hH.ne']
  simp only [S,Y,R,U,gradTerm,midIntegrand,shiftedX,shifted,hitDiff,Xtilde,map_sub,inner_sub_right]
  ring

theorem interpError_le (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (hψ : IsScoreCutoff ψ)
    (hαs : 1 + s ≤ α) {C : ℝ} (hj : jacControl Zf C) :
    ∃ A S : ℝ, 0 ≤ A ∧ 0 ≤ S ∧ ∀ {r₀ M H δ h r b t u ζ : ℝ},
    0 < H → 0 < h → r ∈ Ioc (0:ℝ) (1/2) → b ∈ Ioc (0:ℝ) 1 →
    t ∈ Icc (0:ℝ) T → u ∈ Icc (max (t-h) 0) t → ζ ∈ Icc (0:ℝ) 1 →
    ∀ ξ : ℝ → ℝ, |ξ u| ≤ 1 → ∀ N, ∀ I : Finset (Fin N), ∀ z : Config d N, ∀ i j : Fin N,
    let U := fun i j => Ushift K χ r₀ M δ H α f Zf I z i j t
    let σ := (aAt a₀ Zf t (z i) + b)⁻¹
    let Y := hitDiff K χ r₀ M δ H α f Zf I (Sum.inr (Sum.inl ζ)) z i j t u
    ‖interpError K χ ψ r₀ M δ H α r b f a₀ Zf I ξ t ζ z i j u‖ ≤
      S * σ * (A * r ^ (-(α+1)) * mark r Y * (C * h^2 * (‖U j i‖^2 + ‖U i j‖^2))) := by
  obtain ⟨A,hA,hK⟩ := Kr_quant hd hs hK2 hKb hχ hαs (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨S,hS,hsc⟩ := st_bounds hd hK2 hs hKb hr hw hsol hZ hf₀ ha₀ hT hψ
  refine ⟨A,S,hA,hS,?_⟩
  intro r₀ M H δ h r b t u ζ hH hh hR hb ht hu hζ ξ hξ N I z i j U σ Y
  let R := fun i j => shiftedV Zf t u (z i) (U i j) ζ - velJacAt Zf u t (z i) (U i j)
  have hu' := Icc_subset_Icc (le_max_right _ _) ht.2 hu
  have h₁ : ‖fderiv ℝ (Kr K χ r) Y‖ ≤ A * r ^ (-(α+1)) * mark r Y := by
    unfold mark
    split
    · rw [mul_one]
      exact (hK r hR.1 hR.2 Y).2.1
    · rename_i hv
      rw [(hK r hR.1 hR.2 Y).2.2 (Or.inr (lt_of_not_ge hv)) |>.2,norm_zero,mul_zero]
  have h₂ (k l) : ‖R k l‖ ≤ C * h^2 * ‖U k l‖^2 := shiftedV_le hj ht hh hu _ _ hζ
  have h₃ : ‖midScore ψ b t f a₀ Zf (z i) u‖ ≤ S * σ := by
    have hcl : (projIcc 0 (T:ℝ) T.2 u : ℝ) = u := congrArg Subtype.val (projIcc_of_mem T.2 hu')
    simpa only [st,score,hcl,midScore,σ] using (hsc b hb t ht u hu' N i z 0).1
  rw [interpError_eval hH I ξ t ζ z i j u,norm_mul,Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) hξ).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul h₃ ?_ (norm_nonneg _) ((norm_nonneg _).trans h₃)))
  rw [mul_add (C*h^2)]
  exact ((fderiv ℝ (Kr K χ r) Y).le_opNorm (R j i - R i j)).trans (mul_le_mul h₁
    ((norm_sub_le _ _).trans (add_le_add (h₂ j i) (h₂ i j))) (norm_nonneg _) ((norm_nonneg _).trans h₁))


theorem interpolation (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) (hH : 0 < H) (α : ℝ)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) T)
    (hh : 0 < h) {C : ℝ} (hj : jacControl Zf C) {ξ : ℝ → ℝ}
    (hξ : Measurable ξ) (hξ1 : ∀ u, |ξ u| ≤ 1) (hξc : ContinuousOn ξ (Icc (max (t-h) 0) t))
    (I : Finset (Fin N)) (z : Config d N) :
    let l := max (t-h) 0
    let W := fun a => midW K χ ψ r₀ M δ H α r b h l t a f a₀ Zf I I ξ z
    let P := fun a => principal K χ ψ r₀ M δ H α r b f a₀ Zf h t a I ξ false true z
    let R := fun a => interpError K χ ψ r₀ M δ H α r b f a₀ Zf I ξ t a z
    W 1 - W 0 = ∫ a in (0:ℝ)..1, pairAggr I (fun i j => ∫ u in l..t, R a i j u) - H * P a := by
  intro l W P R
  let U := fun i j => Ushift K χ r₀ M δ H α f Zf I z i j t
  let X := fun i j u => shiftedX Zf t u (z i) (U i j)
  let V := fun i j u => shiftedV Zf t u (z i) (U i j)
  let S := fun i => midScore ψ b t f a₀ Zf (z i)
  have hl : l ≤ t := max_le (sub_le_self _ hh.le) ht.1
  refine (midW_diff hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hrpos hb.1
    (le_max_right _ _) hl ht.2 I I ξ hξc z).trans ?_
  refine intervalIntegral.integral_congr fun a ha => ?_
  let D := fun (i j : Fin N) (u : ℝ) => velJacAt Zf u t (z i)
    (Afield K χ r₀ M δ H α f Zf I z i j t false)
  let G := joint K χ ψ r₀ M δ H α r b f a₀ Zf I ξ z t a D
  let F := rawInterp K χ ψ r₀ M δ H α r b f a₀ Zf I ξ t a z
  have hG (i j) : IntervalIntegrable (G i j) volume l t :=
    (joint_scale hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb ht hh a I hξ hξ1 hj false true z).1 i j
  obtain ⟨_,hF,hJ,_⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hX (i j) : Continuous fun u => X i j u a :=
    (hF.comp (continuous_id.prodMk (continuous_const (y:=(t,shifted (z i) (U i j) a))))).fst
  have hV (i j) : Continuous fun u => V i j u a :=
    ((hJ.comp (continuous_id.prodMk (continuous_const (y:=(t,shifted (z i) (U i j) a))))).clm_apply
      (continuous_const (y:=((0,U i j) : Phase d)))).fst
  have hi (i j) : IntervalIntegrable (F i j) volume l t := by
    have hsc := (st_fam hd hK2 hs hKb hr hw hsol hZ hf₀ ha₀ hT hψ hb i t).left_cont z
    have hS : ContinuousOn (S i) (Icc l t) := by
      refine hsc.continuousOn.congr fun u hu => ?_
      have hu' := Icc_subset_Icc (le_max_right _ _) ht.2 hu
      have hcl : (projIcc 0 (T:ℝ) T.2 u : ℝ) = u := congrArg Subtype.val (projIcc_of_mem T.2 hu')
      simp only [S,midScore,st,score,hcl]
    have hg := ((Kr_contDiff hχ hK2 hrpos).continuous_fderiv (by decide)).comp ((hX i j).sub (hX j i))
    have hc (k m) := hξc.mul (hS.inner (𝕜:=ℝ) (hg.clm_apply (hV k m)).continuousOn)
    exact ((hc j i).sub (hc i j)).intervalIntegrable_of_Icc hl
  have he (i j) : (∫ u in l..t, R a i j u) =
      (∫ u in l..t, F i j u) + H * (∫ u in l..t, G i j u) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_add (hi i j) ((hG i j).const_mul H)
  have hp : P a = pairAggr I (fun i j => ∫ u in l..t, G i j u) := rfl
  change pairAggr I (fun i j => ∫ u in l..t, F i j u) = _
  simp only [he,hp,pairAggr,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

#print axioms interpError_le
#print axioms interpolation
end Mid
end KineticRiesz.Pro.MainC
