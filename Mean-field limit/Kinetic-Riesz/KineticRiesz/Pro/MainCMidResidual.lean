module
public import KineticRiesz.Pro.MainCMidError
public import KineticRiesz.Pro.MainCMidTest

/-! Split off the two centered-gradient terms from the remaining
triangular integral. Both endpoints carry their own field derivative. -/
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

def dirCost (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ)
    (f : ℝ → Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ}
    (C h t u : ℝ) (z : Config d N) (i j : Fin N) : ℝ :=
  let U := fun y => Ushift K χ r₀ M δ H α f Zf Finset.univ y i j t
  let V := Vshift K χ r₀ M δ H α f Zf Finset.univ z i j t
  let B := Bfield K χ r₀ M δ H α f Zf Finset.univ z i j t t
  let v := DeltaK K (f t) z
  let D := ∑ k, vDeriv U z k (v k)
  C * h * ‖U z‖ ^ 2 + C * h ^ 2 * ‖U z‖ * ‖V‖ + C * (t-u) * (‖v i-B‖ + ‖D‖)

def principalPair (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H α r b : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ)
    {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (ξ : ℝ → ℝ) (t ζ : ℝ) (A B : Bool)
    (z : Config d N) (i j : Fin N) (u : ℝ) : ℝ :=
  let D := fun (i j : Fin N) (u : ℝ) => block Zf B u t (z i)
    (Afield K χ r₀ M δ H α f Zf Finset.univ z i j t A)
  joint K χ ψ r₀ M δ H α r b f a₀ Zf Finset.univ ξ z t ζ D i j u

def remPair (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H α r b : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ)
    {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (ξ : ℝ → ℝ) (t : ℝ)
    (z : Config d N) (i j : Fin N) (u : ℝ) : ℝ :=
  let G := fun o => principalPair K χ ψ r₀ M δ H α r b f a₀ Zf ξ t 1 o o z i j u
  ξ u * errorTerm K χ ψ r₀ M δ H α r b f a₀ Zf i j t z u - H * G false - G true

theorem principalPair_eval (hH : 0 < H) (ξ : ℝ → ℝ)
    (t : ℝ) (z : Config d N) (i j : Fin N) (u : ℝ) :
    let G := fun o => principalPair K χ ψ r₀ M δ H α r b f a₀ Zf ξ t 1 o o z i j u
    let U := fun i j => Ushift K χ r₀ M δ H α f Zf Finset.univ z i j t
    let V := fun i j => Vshift K χ r₀ M δ H α f Zf Finset.univ z i j t
    let S := midScore ψ b t f a₀ Zf (z i) u
    let Y := hitDiff K χ r₀ M δ H α f Zf Finset.univ (Sum.inr (Sum.inl 1)) z i j t u
    let D := fun i j => posJac Zf u t (z i) (U i j) + velJacAt Zf u t (z i) (V i j)
    H * G false + G true = ξ u * inner ℝ S (fderiv ℝ (Kr K χ r) Y (D i j - D j i)) := by
  intro G U V S Y D
  simp only [G,principalPair,block,Afield,joint,S,Y,D,U,V,hitDiff,Bool.false_eq_true,↓reduceIte]
  rw [mul_left_comm H,← mul_add,← real_inner_smul_right,← inner_add_right,
    ← map_smul,← map_add,smul_sub,← map_smul,← map_smul,smul_inv_smul₀ hH.ne',smul_inv_smul₀ hH.ne']
  rw [add_sub_add_comm]

theorem remPair_eq (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) (hH : 0 < H) (α : ℝ)
    (ξ : ℝ → ℝ) (ht : t ∈ Icc (0:ℝ) T) (hu : u ∈ Icc (0:ℝ) T)
    (z : Config d N) (i j : Fin N) :
    let U := fun i j => Ushift K χ r₀ M δ H α f Zf Finset.univ z i j t
    let V := fun i j => Vshift K χ r₀ M δ H α f Zf Finset.univ z i j t
    let S := st ψ b a₀ f Zf i t u z
    let S' := fderiv ℝ (st ψ b a₀ f Zf i t u) z (stepV (DeltaK K (f t) z))
    let Y := fun kind => hitDiff K χ r₀ M δ H α f Zf Finset.univ kind z i j t u
    let F := fun i j => flowDir K χ r₀ M δ H α f Zf i j t z u + stateDir K χ r₀ M δ H α f Zf i j t z u -
      (posJac Zf u t (z i) (U i j) + velJacAt Zf u t (z i) (V i j))
    let X := Y (Sum.inr (Sum.inl 1))
    remPair K χ ψ r₀ M δ H α r b f a₀ Zf ξ t z i j u =
      ξ u * (inner ℝ S (fderiv ℝ (Kr K χ r) X (F i j - F j i)) +
        inner ℝ S' (Kr K χ r X - Kr K χ r (Y (Sum.inl ())))) := by
  intro U V S S' Y F X
  have hX : deltaX K χ r₀ M δ H α f Zf i j t z u = X := by
    unfold deltaX
    rw [X_eq hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α t i j u ht z,X_eq hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α t j i u ht z]
    simp only [flowAt_self hZ]
    <;> rfl
  have hs' : midScore ψ b t f a₀ Zf (z i) u = S := by
    have hcl : (projIcc 0 (T:ℝ) T.2 u : ℝ) = u := congrArg Subtype.val (projIcc_of_mem T.2 hu)
    simp only [midScore,S,st,score,hcl]
  unfold remPair
  dsimp only
  rw [← sub_add_eq_sub_sub,principalPair_eval hH ξ t z i j u]
  simp only [errorTerm,hX,hs',S,S',F,U,V,X,Y,hitDiff,map_sub,inner_sub_right]
  ring


theorem remPair_le (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (hψ : IsScoreCutoff ψ)
    (hαs : 1 + s ≤ α) {C : ℝ} (hj : jacControl Zf C) :
    ∃ A S : ℝ, 0 ≤ A ∧ 0 ≤ S ∧ ∀ {r₀ M H δ h r b t u : ℝ},
    0 < r₀ → 0 < M → 0 < H → 0 < h → r ∈ Ioc (0:ℝ) (1/2) → b ∈ Ioc (0:ℝ) 1 →
    t ∈ Icc (0:ℝ) T → u ∈ Icc (max (t-h) 0) t → u < t →
    ∀ ξ : ℝ → ℝ, |ξ u| ≤ 1 → ∀ N, ∀ z : Config d N, ∀ i j : Fin N,
    let U := fun i j => Ushift K χ r₀ M δ H α f Zf Finset.univ z i j t
    let σ := (aAt a₀ Zf t (z i) + b)⁻¹
    let I := fun kind => mark r (hitDiff K χ r₀ M δ H α f Zf Finset.univ kind z i j t u)
    let I₁ := I (Sum.inr (Sum.inl 1))
    let I₀ := I (Sum.inl ())
    let R := dirCost K χ r₀ M δ H α f Zf C h t u z
    ‖remPair K χ ψ r₀ M δ H α r b f a₀ Zf ξ t z i j u‖ ≤
      S * σ * (A * r ^ (-(α+1)) * I₁ * (R i j + R j i)) +
      S * σ ^ 2 * ‖DeltaK K (f t) z i‖ * (A * r ^ (-α) * (2+C) *
        min 1 (h/r*(‖U i j‖ + ‖U j i‖)) * (I₁+I₀)) := by
  obtain ⟨A,hA,hK⟩ := Kr_quant hd hs hK2 hKb hχ hαs (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨S,hS,hsc⟩ := st_bounds hd hK2 hs hKb hr hw hsol hZ hf₀ ha₀ hT hψ
  refine ⟨A,S,hA,hS,?_⟩
  intro r₀ M H δ h r b t u hr₀ hM hH hh hR hb ht hu hut ξ hξ N z i j U σ I I₁ I₀ R
  let F := fun i j => flowDir K χ r₀ M δ H α f Zf i j t z u + stateDir K χ r₀ M δ H α f Zf i j t z u -
    (posJac Zf u t (z i) (U i j) + velJacAt Zf u t (z i)
      (Vshift K χ r₀ M δ H α f Zf Finset.univ z i j t))
  let Y := fun kind => hitDiff K χ r₀ M δ H α f Zf Finset.univ kind z i j t u
  let X := Y (Sum.inr (Sum.inl 1))
  let X₀ := Y (Sum.inl ())
  have hu' := Icc_subset_Icc (le_max_right _ _) ht.2 hu
  have h₁ : ‖fderiv ℝ (Kr K χ r) X‖ ≤ A * r ^ (-(α+1)) * I₁ := by
    change _ ≤ _ * mark r X
    unfold mark
    split
    · rw [mul_one]
      exact (hK r hR.1 hR.2 X).2.1
    · rename_i hv
      rw [(hK r hR.1 hR.2 X).2.2 (Or.inr (lt_of_not_ge hv)) |>.2,norm_zero,mul_zero]
  have h₂ (k l) : ‖F k l‖ ≤ R k l := direction_gap hj ht hh hu hut z k l
  have h₃ : ‖Kr K χ r X - Kr K χ r X₀‖ ≤ A * r ^ (-α) * (2+C) *
      min 1 (h/r*(‖U i j‖ + ‖U j i‖)) * (I₁+I₀) :=
    kr_delta ((Kr_contDiff hχ hK2 hR.1).differentiable (by norm_num)) (hK r hR.1 hR.2)
      hA hj.1.le hR.1 hh (by positivity) X X₀
      (hit_distance (K:=K) (χ:=χ) (r₀:=r₀) (M:=M) (H:=H) (δ:=δ) (α:=α) (f:=f)
        hj ht hh hu ((flowAt_regular hd hK2 hs hKb hr hw hsol hZ).1 u t) Finset.univ z i j)
  obtain ⟨h₄,h₅⟩ := hsc b hb t ht u hu' N i z (DeltaK K (f t) z)
  rw [remPair_eq hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ξ ht hu' z i j]
  rw [norm_mul,Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) hξ).trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
  · refine (norm_inner_le_norm _ _).trans (mul_le_mul h₄ ?_ (norm_nonneg _) ((norm_nonneg _).trans h₄))
    exact ((fderiv ℝ (Kr K χ r) X).le_opNorm (F i j - F j i)).trans (mul_le_mul h₁
      ((norm_sub_le _ _).trans (add_le_add (h₂ i j) (h₂ j i))) (norm_nonneg _) ((norm_nonneg _).trans h₁))
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul h₅ h₃ (norm_nonneg _) ((norm_nonneg _).trans h₅))

#print axioms remPair_eq
#print axioms remPair_le

theorem pair_integrable (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) (hH : 0 < H) (α : ℝ)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (i j : Fin N)
    (ht : t ∈ Ioo (0:ℝ) T) (htH : t ≠ H) (hh : 0 < h) (hN : 2 ≤ N) :
    ∀ᵐ z, DifferentiableAt ℝ (pairY K χ ψ r₀ M δ H α r b f a₀ Zf h i j) (t,z) →

      IntervalIntegrable (fun u => (1-(t-u)/h) * errorTerm K χ ψ r₀ M δ H α r b f a₀ Zf i j t z u)
        volume (max (t-h) 0) t := by
  have ht' := Ioo_subset_Icc_self ht
  filter_upwards [dState_spec hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb i j ht' h] with z hS hB
  have hG := integrand_fam hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb t i j
  have he := fun x (hx : x ∈ Icc (0:ℝ) T) => pull hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ψ a₀ r b h t i j hx
  have hz : integrand K χ ψ r₀ M δ H α r b f a₀ Zf t i j t (t,z) = 0 := by
    simp only [integrand,X,flowAt_self hZ,sub_self,inner_zero_right]
  obtain ⟨hc,hD⟩ := dFlow_spec hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb i j ht htH z
  obtain ⟨hi,_⟩ := split_window hZ ht hh hN hB hG he hz hc hD hS
  have hraw : Continuous (rawTerm K χ ψ r b f a₀ Zf i j t z) := by
    obtain ⟨_,hF,hJ,_⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
    have hx (k : Fin N) : Continuous fun u => (flowAt Zf u t (z k)).1 :=
      (hF.comp (continuous_id.prodMk (continuous_const (y := (t,z k))))).fst
    have hv (k : Fin N) : Continuous fun u => velJacAt Zf u t (z k) (DeltaK K (f t) z k) :=
      ((hJ.comp (continuous_id.prodMk (continuous_const (y := (t,z k))))).clm_apply
        (continuous_const (y := ((0,DeltaK K (f t) z k) : Phase d)))).fst
    have hsc := (st_fam hd hK2 hs hKb hr hw hsol hZ hf₀ ha₀ hT hψ hb i t).left_cont z
    have hk := (Kr_contDiff hχ hK2 hrpos).continuous_fderiv (by norm_num)
    exact hsc.inner (𝕜:=ℝ) ((hk.comp ((hx i).sub (hx j))).clm_apply ((hv i).sub (hv j)))
  have hi' : IntervalIntegrable (fun u => (1-(t-u)/h) * rawTerm K χ ψ r b f a₀ Zf i j t z u) volume (max (t-h) 0) t := ((show Continuous fun u => 1-(t-u)/h by fun_prop).mul hraw).intervalIntegrable
    (max (t-h) 0) t
  have hsum : IntervalIntegrable (fun u => (1-(t-u)/h) *
      (dFlow K χ ψ r₀ M δ H α r b f a₀ Zf i j t z u + dState K χ ψ r₀ M δ H α r b f a₀ Zf i j t z u) +
      (1-(t-u)/h) * rawTerm K χ ψ r b f a₀ Zf i j t z u) volume (max (t-h) 0) t := hi.add hi'
  simpa only [← mul_add,cancel] using hsum

theorem split_gradient (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) (hH : 0 < H) (α : ℝ)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) T)
    (hh : 0 < h) {C : ℝ} (hj : jacControl Zf C) {ξ : ℝ → ℝ}
    (hξ : Measurable ξ) (hξ1 : ∀ u, |ξ u| ≤ 1)
    (hξt : ∀ u ∈ Icc (max (t-h) 0) t, ξ u = 1-(t-u)/h)
    (z : Config d N) (hi : ∀ i j, IntervalIntegrable
      (fun u => (1-(t-u)/h) * errorTerm K χ ψ r₀ M δ H α r b f a₀ Zf i j t z u)
      volume (max (t-h) 0) t) :
    let l := max (t-h) 0
    let P := fun o => principal K χ ψ r₀ M δ H α r b f a₀ Zf h t 1 Finset.univ ξ o o z
    let R := remPair K χ ψ r₀ M δ H α r b f a₀ Zf ξ t z
    (∀ i j, IntervalIntegrable (R i j) volume l t) ∧
    pairAggr Finset.univ (fun i j => window (errorTerm K χ ψ r₀ M δ H α r b f a₀ Zf i j t z) h t) =
      H * P false + P true + pairAggr Finset.univ (fun i j => ∫ u in l..t, R i j u) := by
  intro l P R
  let G := fun o => principalPair K χ ψ r₀ M δ H α r b f a₀ Zf ξ t 1 o o z
  let E := fun i j u => ξ u * errorTerm K χ ψ r₀ M δ H α r b f a₀ Zf i j t z u
  have hG (o i j) : IntervalIntegrable (G o i j) volume l t :=
    (joint_scale hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb ht hh 1 Finset.univ hξ hξ1 hj o o z).1 i j
  have hl : l ≤ t := max_le (sub_le_self _ hh.le) ht.1
  have hE (i j) : IntervalIntegrable (E i j) volume l t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hl]
    have hm := (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).1 (hi i j)
    refine Integrable.congr hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simp only [E,hξt u (Ioc_subset_Icc_self hu)]
  have hI (i j) := (hE i j).sub ((hG false i j).const_mul H)
  have hr (i j) : IntervalIntegrable (R i j) volume l t := (hI i j).sub (hG true i j)
  have he (i j) : (∫ u in l..t, R i j u) =
      window (errorTerm K χ ψ r₀ M δ H α r b f a₀ Zf i j t z) h t -
        H * (∫ u in l..t, G false i j u) - (∫ u in l..t, G true i j u) := by
    have hint : (∫ u in l..t, E i j u) =
        window (errorTerm K χ ψ r₀ M δ H α r b f a₀ Zf i j t z) h t := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le hl] at hu
      simp only [E,hξt u hu]
    rw [← hint,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hE i j) ((hG false i j).const_mul H)]
    exact intervalIntegral.integral_sub (hI i j) (hG true i j)
  have hp (o) : P o = pairAggr Finset.univ (fun i j => ∫ u in l..t, G o i j u) := rfl
  refine ⟨hr,?_⟩
  simp only [he,hp,pairAggr,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

theorem Y_triangular (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) (hH : 0 < H) (α : ℝ)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (hh : 0 < h) (hN : 2 ≤ N)
    {C : ℝ} (hj : jacControl Zf C) (ξ : ℝ → ℝ → ℝ)
    (hξ : ∀ t, Measurable (ξ t)) (hξ1 : ∀ t u, |ξ t u| ≤ 1)
    (hξt : ∀ t, ∀ u ∈ Icc (max (t-h) 0) t, ξ t u = 1-(t-u)/h) :
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), ∀ᵐ z ∂prodLaw (f t) N,
      let W := fun a => midW K χ ψ r₀ M δ H α r b h (max (t-h) 0) t a f a₀ Zf
        Finset.univ Finset.univ (fun _ => 1) z
      let R := remPair K χ ψ r₀ M δ H α r b f a₀ Zf (ξ t) t z
      let P := fun o => principal K χ ψ r₀ M δ H α r b f a₀ Zf h t 1 Finset.univ (ξ t) o o z
      (∀ i j, IntervalIntegrable (R i j) volume (max (t-h) 0) t) ∧
      material K (Y K χ ψ r₀ M δ H α r b f a₀ Zf h) t z + midR K χ ψ r b h f a₀ Zf t z =
        -(h⁻¹ * (W 1 - W 0)) +
        (H * P false + P true + pairAggr Finset.univ (fun i j => ∫ u in max (t-h) 0..t, R i j u)) := by
  let B := pairY (N:=N) K χ ψ r₀ M δ H α r b f a₀ Zf h
  have hdif : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), ∀ᵐ z,
      ∀ i j : Fin N, DifferentiableAt ℝ (B i j) (t,z) := by
    simp only [ae_all_iff]
    exact fun i j => ae_diff_time (pairY_lip hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb h i j)
  have hne (x : ℝ) : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ x := by rw [ae_iff]; simp
  filter_upwards [Y_material hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb hh hN,
    ae_restrict_mem measurableSet_Icc,hdif,ae_restrict_of_ae (hne 0),
    ae_restrict_of_ae (hne T),ae_restrict_of_ae (hne H)] with t htY ht hD ht0 htT htH
  have ht' : t ∈ Ioo (0:ℝ) T := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),lt_of_le_of_ne ht.2 htT⟩
  have hpair := ae_all_iff.mpr fun i : Fin N => ae_all_iff.mpr fun j : Fin N =>
    Mid.pair_integrable hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb i j ht' htH hh hN
  have hp := isProbDensity_of_continuous (hsol.regular t ht).1.continuous (hsol.nonneg t ht)
    (isProbabilityMeasure_densMeas_sol hf₀ hsol ht)
  have htotal : ∀ᵐ z ∂prodLaw (f t) N, ∀ i j, IntervalIntegrable
      (fun u => (1-(t-u)/h) * errorTerm K χ ψ r₀ M δ H α r b f a₀ Zf i j t z u)
      volume (max (t-h) 0) t := by
    rw [prodLaw_eq_withDensity hp,ae_iff]
    apply withDensity_absolutelyContinuous
    rw [← ae_iff]
    filter_upwards [hD,hpair] with z hz hZ'
    intro i j
    exact hZ' i j (hz i j)
  filter_upwards [htY,htotal] with z hzY hz
  obtain ⟨h₁,h₂⟩ := split_gradient hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb ht hh hj (hξ t) (hξ1 t)
    (hξt t) z hz
  exact ⟨h₁,hzY.trans (congrArg (_ + ·) h₂)⟩

#print axioms pair_integrable
#print axioms split_gradient
#print axioms Y_triangular
end Mid
end KineticRiesz.Pro.MainC
