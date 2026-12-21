module
public import KineticRiesz.Pro.MainPPull
public import KineticRiesz.Pro.MainPVariable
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

theorem shifted_deriv (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ) (hr₀ : 0 < r₀) (hM : 0 < M) (δ α h a : ℝ)
    (i j : Fin N) (u t : ℝ) (z : Config d N) :
    HasDerivAt (fun v => shifted K χ r₀ M δ α h f Zf a i j u (v,z))
      (-velocity K χ r₀ M δ α h f Zf a i j u t z) t := by
  have hc : Continuous (fun v => velocity K χ r₀ M δ α h f Zf a i j u v z) :=
    (velocity_fam hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ α h a i j).cont.comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable u t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_sub (flowAt Zf u a (z i)).1

def timeTerm (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ α r b h : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (a : ℝ)
    (i j : Fin N) (t u : ℝ) (z : Config d N) : ℝ :=
  inner ℝ (score ψ b a₀ f Zf u (flowAt Zf u a (z i)))
    (fderiv ℝ (Kr K χ r)
      (shifted K χ r₀ M δ α h f Zf a i j u (t,z) -
       shifted K χ r₀ M δ α h f Zf a j i u (t,z))
      (-velocity K χ r₀ M δ α h f Zf a i j u t z -
       -velocity K χ r₀ M δ α h f Zf a j i u t z))

theorem source_deriv (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ) (hr₀ : 0 < r₀) (hM : 0 < M) (ψ : ℝ → ℝ)
    (a₀ : Phase d → ℝ) (hrpos : 0 < r) (b δ α h a : ℝ)
    (i j : Fin N) (u t : ℝ) (z : Config d N) :
    HasDerivAt (fun v => source K χ ψ r₀ M δ α r b h f a₀ Zf a i j u (v,z))
      (timeTerm K χ ψ r₀ M δ α r b h f a₀ Zf a i j t u z) t := by
  have hx (i j : Fin N) := shifted_deriv hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ α h a i j u t z
  have hk := ((Kr_contDiff hχ hK2 hrpos).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
    ((hx i j).sub (hx j i))
  simpa only [source,timeTerm,inner_zero_left,add_zero,Function.comp_def] using!
    (hasDerivAt_const t (score ψ b a₀ f Zf u (flowAt Zf u a (z i)))).inner ℝ hk

theorem Family.left_cont {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {g : ℝ → X → Y} (hg : Family g) (x : X) :
    Continuous fun u => g u x :=
  hg.cont.comp (continuous_id.prodMk (continuous_const (y := x)))

theorem primitive_deriv (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ) (hr₀ : 0 < r₀) (hM : 0 < M)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (δ α a : ℝ)
    (hh : 0 < h) (ht : t ∈ Ioo (0:ℝ) T)
    (i j : Fin N) (z : Config d N) :
    HasDerivWithinAt (fun v => primitive K χ ψ r₀ M δ α r b h f a₀ Zf a i j (v,z))
      ((∫ u in max (t-h) 0..t, (1-(t-u)/h) * timeTerm K χ ψ r₀ M δ α r b h f a₀ Zf a i j t u z) +
       (source K χ ψ r₀ M δ α r b h f a₀ Zf a i j t (t,z) -
         h⁻¹ * ∫ u in max (t-h) 0..t, source K χ ψ r₀ M δ α r b h f a₀ Zf a i j u (t,z)))
      (Iic t) t := by
  let g := fun v u => source K χ ψ r₀ M δ α r b h f a₀ Zf a i j u (v,z)
  have hs' := source_fam hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM ha₀ hT hψ hrpos hb δ α h a i j
  have hc (v) : Continuous (g v) := hs'.left_cont (v,z)
  have hS : IsCompact (Icc (0:ℝ) T ×ˢ ({z} : Set (Config d N))) :=
    isCompact_Icc.prod isCompact_singleton
  obtain ⟨L,hL⟩ := hs'.lip _ (isCompact_Icc (a := (0:ℝ)) (b := (T:ℝ))) _ hS
  have hl (u) (hu : u ∈ Icc (0:ℝ) T) (v) (hv : v ∈ Icc (0:ℝ) T) :
      |g v u - g t u| ≤ (L:ℝ) * |v-t| := by
    have h' := (hL u hu).dist_le_mul (v,z) ⟨hv,rfl⟩ (t,z) ⟨Ioo_subset_Icc_self ht,rfl⟩
    simpa only [Prod.dist_eq,dist_self,max_eq_left (abs_nonneg (v-t)),Real.dist_eq] using h'
  have hd := slope_window (D := fun u => timeTerm K χ ψ r₀ M δ α r b h f a₀ Zf a i j t u z) hc hh hl ht
    (ae_of_all _ fun u => source_deriv hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM ψ a₀ hrpos b δ α h a i j u t z)
  have hw := window_left (hc t) hh t
  exact (hd.hasDerivWithinAt.add hw).congr (fun v _ => (sub_add_cancel _ _).symm)
    (sub_add_cancel _ _).symm

#print axioms primitive_deriv
end Fine
end KineticRiesz.Pro.MainC
