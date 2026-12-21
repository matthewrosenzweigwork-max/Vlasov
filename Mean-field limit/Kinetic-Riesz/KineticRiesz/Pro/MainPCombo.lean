module
public import KineticRiesz.Pro.MainPVariation
public import KineticRiesz.Pro.MainPSplit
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

theorem timeTerm_cont (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ) (hr₀ : 0 < r₀) (hM : 0 < M)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (δ α h : ℝ) (i j : Fin N) (t : ℝ) :
    Continuous (fun p : ℝ × Config d N => timeTerm K χ ψ r₀ M δ α r b h f a₀ Zf t i j t p.1 p.2) := by
  have hσ := (st_fam hd hK2 hs hKb hr hw hsol hZ hf₀ ha₀ hT hψ hb i t).cont
  have hX (i j : Fin N) : Continuous fun p : ℝ × Config d N =>
      shifted K χ r₀ M δ α h f Zf t i j p.1 (t,p.2) :=
    (shifted_fam hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ α h t i j).cont.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hV (i j : Fin N) : Continuous fun p : ℝ × Config d N =>
      velocity K χ r₀ M δ α h f Zf t i j p.1 t p.2 :=
    (velocity_fam hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ α h t i j).cont.comp
      ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  have hK := (Kr_contDiff hχ hK2 hrpos).continuous_fderiv (by norm_num)
  exact hσ.inner (𝕜:=ℝ) ((hK.comp ((hX i j).sub (hX j i))).clm_apply
    ((hV i j).neg.sub (hV j i).neg))

def err (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ α r b h : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (i j : Fin N) (t u : ℝ) (z : Config d N) : ℝ :=
  timeTerm K χ ψ r₀ M δ α r b h f a₀ Zf t i j t u z +
  spaceTerm K χ ψ r₀ M δ α r b h f a₀ Zf i j t u z (DeltaK K (f t) z)

def residual (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ α r b h : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (t : ℝ) (i j : Fin N) (z : Config d N) : ℝ :=
  ∫ u in max (t-h) 0..t, (1-(t-u)/h)*err K χ ψ r₀ M δ α r b h f a₀ Zf i j t u z

theorem pair_material (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ) (hr₀ : 0 < r₀) (hM : 0 < M)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (δ α : ℝ)
    (hh : 0 < h) (ht : t ∈ Ioo (0:ℝ) T) (hN : 2 ≤ N) (i j : Fin N) :
    ∀ᵐ z, DifferentiableAt ℝ (fineB K χ ψ r₀ M δ α r b h f a₀ Zf i j) (t,z) →
      material K (fineB K χ ψ r₀ M δ α r b h f a₀ Zf i j) t z =
        (inner ℝ (ψ (aAt a₀ Zf t (z i) / b) • velScore (f t) (z i))
          (Kr K χ r ((z i).1 - (z j).1)) -
        h⁻¹ * ∫ u in max (t-h) 0..t, fineG K χ ψ r₀ M δ α r b h f a₀ Zf i j t u z) +
        residual K χ ψ r₀ M δ α r b h f a₀ Zf t i j z := by
  have ht' := Ioo_subset_Icc_self ht
  filter_upwards [space_line hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM ha₀ hT hψ hrpos hb δ α hh ht' i j] with z hlin hB
  have hp {x : ℝ} (hx : x ∈ Icc (0:ℝ) T) := primitive_eq (t:=x) (N:=N) hd hK2 hs hKb hr hw hsol hZ hf₀ χ ψ r₀ M δ α r b hh a₀ ht' hx
  obtain ⟨hi,hD⟩ := hlin (DeltaK K (f t) z)
  have hsp (y : Config d N) :
      fineB K χ ψ r₀ M δ α r b h f a₀ Zf i j (t,y) = primitive K χ ψ r₀ M δ α r b h f a₀ Zf t i j (t,y) := by
    simpa only [flowAt_self hZ] using hp ht' i j y
  have hdv : HasDerivAt (fun x : ℝ => fineB K χ ψ r₀ M δ α r b h f a₀ Zf i j (t,z+(x-1) • stepV (DeltaK K (f t) z)))
      (∫ u in max (t-h) 0..t, (1-(t-u)/h)*spaceTerm K χ ψ r₀ M δ α r b h f a₀ Zf i j t u z (DeltaK K (f t) z)) 1 :=
    hD.congr_of_eventuallyEq (Eventually.of_forall fun x =>
    hsp (z+(x-1) • stepV (DeltaK K (f t) z)))
  have hdt := (primitive_deriv hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM ha₀ hT hψ hrpos hb δ α t hh ht i j z).mono
    (show Icc 0 t ⊆ Iic t from Icc_subset_Iic_self)
  have hm := material_split hZ ht hN hB
    (hdt.congr (fun x hx => hp ⟨hx.1,hx.2.trans ht'.2⟩ i j z) (hp ht' i j z)) hdv
  have hc := timeTerm_cont (N:=N) hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM ha₀ hT hψ hrpos hb δ α h i j t
  have hct := hc.comp (continuous_id.prodMk (continuous_const (y := z)))
  have htI : IntervalIntegrable (fun u => (1-(t-u)/h)*timeTerm K χ ψ r₀ M δ α r b h f a₀ Zf t i j t u z) volume (max (t-h) 0) t := ((show Continuous fun u => 1-(t-u)/h by fun_prop).mul hct).intervalIntegrable
    (max (t-h) 0) t
  have hI :
      (∫ u in max (t-h) 0..t, source K χ ψ r₀ M δ α r b h f a₀ Zf t i j u (t,z)) =
      ∫ u in max (t-h) 0..t, fineG K χ ψ r₀ M δ α r b h f a₀ Zf i j t u z := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hl : max (t-h) 0 ∈ Icc (0:ℝ) T :=
      ⟨le_max_right _ _,max_le ((sub_le_self _ hh.le).trans ht'.2) T.2⟩
    simpa only [flowAt_self hZ] using
      (source_eq hd hK2 hs hKb hr hw hsol hZ hf₀ χ ψ r₀ M δ α r b h a₀ ht' ht' (uIcc_subset_Icc hl ht' hu) i j z).symm
  have hproj : (projIcc 0 (T:ℝ) T.2 t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem T.2 ht')
  rw [hm,hI,residual]
  simp only [err,mul_add]
  rw [intervalIntegral.integral_add htI hi]
  simp only [source,score,hproj,shifted,intervalIntegral.integral_same,sub_zero,flowAt_self hZ]
  rw [add_comm (∫ u in max (t-h) 0..t, (1-(t-u)/h)*timeTerm K χ ψ r₀ M δ α r b h f a₀ Zf t i j t u z),add_assoc]

#print axioms pair_material
end Fine
end KineticRiesz.Pro.MainC
