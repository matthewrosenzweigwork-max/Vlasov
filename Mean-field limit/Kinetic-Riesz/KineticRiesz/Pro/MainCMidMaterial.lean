module
public import KineticRiesz.Pro.MainCMidTerms
public import KineticRiesz.Pro.MainCMidSplit

/-! Exact cancellation of the unshifted position term at the level of
one ordered pair. -/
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

def errorTerm (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H α r b : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ)
    {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (i j : Fin N) (t : ℝ) (z : Config d N) (u : ℝ) : ℝ :=
  let D := fun i j => flowDir K χ r₀ M δ H α f Zf i j t z u + stateDir K χ r₀ M δ H α f Zf i j t z u
  let v := DeltaK K (f t) z
  let Y := deltaX K χ r₀ M δ H α f Zf i j t z u
  let Y₀ := (flowAt Zf u t (z i)).1 - (flowAt Zf u t (z j)).1
  inner ℝ (st ψ b a₀ f Zf i t u z) (fderiv ℝ (Kr K χ r) Y (D i j - D j i)) +
    inner ℝ (fderiv ℝ (st ψ b a₀ f Zf i t u) z (stepV v)) (Kr K χ r Y - Kr K χ r Y₀)

def rawTerm (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r b : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ)
    {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (i j : Fin N) (t : ℝ) (z : Config d N) (u : ℝ) : ℝ :=
  let v := DeltaK K (f t) z
  let D := fun i => velJacAt Zf u t (z i) (v i)
  let Y := (flowAt Zf u t (z i)).1 - (flowAt Zf u t (z j)).1
  inner ℝ (st ψ b a₀ f Zf i t u z) (fderiv ℝ (Kr K χ r) Y (D i - D j))

theorem cancel (i j : Fin N) (z : Config d N) :
    dFlow K χ ψ r₀ M δ H α r b f a₀ Zf i j t z u +
      dState K χ ψ r₀ M δ H α r b f a₀ Zf i j t z u +
      rawTerm K χ ψ r b f a₀ Zf i j t z u =
      errorTerm K χ ψ r₀ M δ H α r b f a₀ Zf i j t z u := by
  simp only [dFlow,dState,rawTerm,errorTerm,map_add,map_sub,inner_add_right,inner_sub_right]
  ring


theorem pair_material (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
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
      material K (pairY K χ ψ r₀ M δ H α r b f a₀ Zf h i j) t z +
        window (rawTerm K χ ψ r b f a₀ Zf i j t z) h t =
        -(h⁻¹ * ∫ u in max (t-h) 0..t, integrand K χ ψ r₀ M δ H α r b f a₀ Zf t i j u (t,z)) +
        window (errorTerm K χ ψ r₀ M δ H α r b f a₀ Zf i j t z) h t := by
  have ht' := Ioo_subset_Icc_self ht
  filter_upwards [dState_spec hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb i j ht' h] with z hS hB
  have hG := integrand_fam hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb t i j
  have he := fun x (hx : x ∈ Icc (0:ℝ) T) => pull hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ψ a₀ r b h t i j hx
  have hz : integrand K χ ψ r₀ M δ H α r b f a₀ Zf t i j t (t,z) = 0 := by
    simp only [integrand,X,flowAt_self hZ,sub_self,inner_zero_right]
  obtain ⟨hc,hD⟩ := dFlow_spec hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb i j ht htH z
  obtain ⟨hi,hm⟩ := split_window hZ ht hh hN hB hG he hz hc hD hS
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
  rw [hm,add_assoc]
  unfold window
  refine congrArg (_ + ·) ((intervalIntegral.integral_add hi hi').symm.trans ?_)
  simp only [← mul_add,cancel]

#print axioms pair_material

theorem window_eq (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) (hH : 0 < H) (α : ℝ)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) T) (hh : 0 < h)
    (ξ : ℝ → ℝ) (hξ : Continuous ξ) (z : Config d N) :
    let W := fun a => midW K χ ψ r₀ M δ H α r b h (max (t-h) 0) t a f a₀ Zf Finset.univ Finset.univ ξ z
    W 1 - W 0 = pairAggr Finset.univ (fun i j => ∫ u in max (t-h) 0..t,
      ξ u * integrand K χ ψ r₀ M δ H α r b f a₀ Zf t i j u (t,z)) := by
  intro W
  let l := max (t-h) 0
  have hl : l ≤ t := max_le (sub_le_self _ hh.le) ht.1
  have hsub : Icc l t ⊆ Icc (0:ℝ) T := Icc_subset_Icc (le_max_right _ _) ht.2
  let F := fun (a : ℝ) (i j : Fin N) u =>
    Xtilde K χ r₀ M δ H α f Zf Finset.univ z i j a t u
  let G := fun (a : ℝ) (i j : Fin N) (u : ℝ) => ξ u * inner ℝ (midScore ψ b t f a₀ Zf (z i) u)
    (Kr K χ r (F a i j u - F a j i u))
  have hf (a i j) : Continuous (F a i j) :=
    ((flowAt_regular hd hK2 hs hKb hr hw hsol hZ).2.1.comp
      (continuous_id.prodMk (continuous_const (y:=(t,((z i).1,(z i).2 - a • Ushift K χ r₀ M δ H α f Zf Finset.univ z i j t)))))).fst
  have he (u) (hu : u ∈ Icc l t) (i : Fin N) :
      midScore ψ b t f a₀ Zf (z i) u = st ψ b a₀ f Zf i t u z := by
    have hcl : (projIcc 0 (T:ℝ) T.2 u : ℝ) = u := congrArg Subtype.val (projIcc_of_mem T.2 (hsub hu))
    simp only [midScore,st,score,hcl]
  have hi (a i j) : IntervalIntegrable (G a i j) volume l t := by
    have hS := (st_fam hd hK2 hs hKb hr hw hsol hZ hf₀ ha₀ hT hψ hb i t).left_cont z
    have hc := (Kr_contDiff hχ hK2 hrpos).continuous.comp ((hf a i j).sub (hf a j i))
    exact (hξ.mul (hS.inner (𝕜:=ℝ) hc) |>.continuousOn.congr
      (s := Icc l t) (fun u hu => by simp only [G,he u hu,Function.comp_apply,Pi.mul_apply,Pi.sub_apply])).intervalIntegrable_of_Icc hl
  change pairAggr _ (fun i j => ∫ u in l..t, G 1 i j u) -
    pairAggr _ (fun i j => ∫ u in l..t, G 0 i j u) = _
  rw [← pairAggr_sub]
  congr 1
  funext i j
  rw [← intervalIntegral.integral_sub (hi 1 i j) (hi 0 i j)]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le hl] at hu
  have hx (k l : Fin N) : X K χ r₀ M δ H α f Zf t k l u (t,z) = F 1 k l u := by
    simpa only [flowAt_self hZ] using X_eq hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α t k l u ht z
  simp only [G,integrand,hx,he u hu,inner_sub_right,mul_sub]
  simp only [F,Xtilde,zero_smul,sub_zero] <;> rfl


theorem raw_eq (ht : t ∈ Icc (0:ℝ) T) (hh : 0 < h) (z : Config d N) :
    midR K χ ψ r b h f a₀ Zf t z =
      pairAggr Finset.univ (fun i j => window (rawTerm K χ ψ r b f a₀ Zf i j t z) h t) := by
  unfold midR
  dsimp only
  congr 1
  funext i j
  refine intervalIntegral.integral_congr fun u hu => ?_
  have hl : max (t-h) 0 ∈ Icc (0:ℝ) T :=
    ⟨le_max_right _ _,max_le ((sub_le_self _ hh.le).trans ht.2) T.2⟩
  have hcl : (projIcc 0 (T:ℝ) T.2 u : ℝ) = u :=
    congrArg Subtype.val (projIcc_of_mem T.2 (uIcc_subset_Icc hl ht hu))
  simp only [midIntegrand,midScore,rawTerm,st,score,hcl,map_sub,inner_sub_right,mul_sub]

#print axioms window_eq
#print axioms raw_eq

def Y (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H α r b : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ)
    {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (h : ℝ) (p : ℝ × Config d N) : ℝ :=
  pairAggr Finset.univ (fun i j => pairY K χ ψ r₀ M δ H α r b f a₀ Zf h i j p)

theorem Y_lip (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) (hH : 0 < H) (α : ℝ)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (h : ℝ) (N : ℕ) :
    LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) (Y (N:=N) K χ ψ r₀ M δ H α r b f a₀ Zf h) := by
  let S := Icc (0:ℝ) T ×ˢ (univ : Set (Config d N))
  let P (i j : Fin N) := pairY K χ ψ r₀ M δ H α r b f a₀ Zf h i j
  let B (i j : Fin N) (p : S) := P i j p
  have hB (i j) : LocallyLipschitz (B i j) :=
    (pairY_lip hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb h i j).restrict
  have hsum := sum_local (Finset.univ : Finset (Fin N))
    (fun i => sum_local (Finset.univ.filter (fun j => j ≠ i)) (hB i))
  have hY := (show ContDiff ℝ 1 (fun x : ℝ => ((N:ℝ)-1)⁻¹ * x) by fun_prop).locallyLipschitz.comp hsum
  exact locallyLipschitzOn_iff_restrict.mpr hY

theorem Y_eq (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) (hH : 0 < H) (α : ℝ)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) T) (hh : 0 < h) (z : Config d N) :
    let W := fun a => midW K χ ψ r₀ M δ H α r b h (max (t-h) 0) t a f a₀ Zf
      Finset.univ Finset.univ (fun u => 1-(t-u)/h) z
    Y K χ ψ r₀ M δ H α r b f a₀ Zf h (t,z) = W 1 - W 0 :=
  (window_eq hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb ht hh (fun u => 1-(t-u)/h) (by fun_prop) z).symm


theorem Y_material (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) (hH : 0 < H) (α : ℝ)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (hh : 0 < h) (hN : 2 ≤ N) :
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), ∀ᵐ z ∂prodLaw (f t) N,
      let W := fun a => midW K χ ψ r₀ M δ H α r b h (max (t-h) 0) t a f a₀ Zf
        Finset.univ Finset.univ (fun _ => 1) z
      material K (Y K χ ψ r₀ M δ H α r b f a₀ Zf h) t z + midR K χ ψ r b h f a₀ Zf t z =
        -(h⁻¹ * (W 1 - W 0)) +
        pairAggr Finset.univ (fun i j => window (errorTerm K χ ψ r₀ M δ H α r b f a₀ Zf i j t z) h t) := by
  let B := pairY (N:=N) K χ ψ r₀ M δ H α r b f a₀ Zf h
  have hdif : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), ∀ᵐ z,
      ∀ i j : Fin N, DifferentiableAt ℝ (B i j) (t,z) := by
    simp only [ae_all_iff]
    exact fun i j => ae_diff_time (pairY_lip hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb h i j)
  have hne (x : ℝ) : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ x := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem measurableSet_Icc,hdif,ae_restrict_of_ae (hne 0),
    ae_restrict_of_ae (hne T),ae_restrict_of_ae (hne H)] with t ht hD ht0 htT htH
  have ht' : t ∈ Ioo (0:ℝ) T := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),lt_of_le_of_ne ht.2 htT⟩
  have hpair := ae_all_iff.mpr fun i : Fin N => ae_all_iff.mpr fun j : Fin N =>
    Mid.pair_material hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb i j ht' htH hh hN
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
  have hfd : fderiv ℝ (Y K χ ψ r₀ M δ H α r b f a₀ Zf h) (t,z) =
      ((N:ℝ)-1)⁻¹ • ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), fderiv ℝ (B i j) (t,z) :=
    (hsum.const_smul (((N:ℝ)-1)⁻¹)).fderiv
  dsimp only
  rw [raw_eq ht hh,window_eq hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb ht hh (fun _ => 1) continuous_const z]
  unfold material
  rw [hfd]
  simp only [pairAggr,smul_apply,smul_eq_mul,sum_apply,
    one_mul,mul_left_comm h⁻¹ ((N:ℝ)-1)⁻¹,← mul_neg,← mul_add]
  congr 1
  simp only [Finset.mul_sum,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_neg]
  exact hZ' i j (hz i j)

#print axioms Y_lip
#print axioms Y_eq
#print axioms Y_material
end Mid
end KineticRiesz.Pro.MainC
