module
public import KineticRiesz.Pro.MainPDirection
public import KineticRiesz.Pro.MainPLine
public import KineticRiesz.Pro.MainPTime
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

def st (ψ : ℝ → ℝ) (b : ℝ) (a₀ : Phase d → ℝ) (f : ℝ → Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (i : Fin N) (t u : ℝ) (z : Config d N) : Pos d :=
  score ψ b a₀ f Zf u (flowAt Zf u t (z i))

theorem st_fam (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hb : b ∈ Ioc (0:ℝ) 1) (i : Fin N) (t : ℝ) :
    Family (st ψ b a₀ f Zf i t) :=
  (score_family hd hK2 hs hKb hr hw hsol hZ hf₀ ha₀ hT hψ hb).comp
    ((flow_family hd hK2 hs hKb hr hw hsol hZ t).comp
      (Family.ofLocal (show ContDiff ℝ 1 (fun z : Config d N => z i) by fun_prop).locallyLipschitz))

def spaceTerm (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ α r b h : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (i j : Fin N) (t u : ℝ) (z : Config d N)
    (v : Fin N → Pos d) : ℝ :=
  let X := shifted K χ r₀ M δ α h f Zf t i j u (t,z) -
    shifted K χ r₀ M δ α h f Zf t j i u (t,z)
  inner ℝ (st ψ b a₀ f Zf i t u z)
    (fderiv ℝ (Kr K χ r) X
      (forceDir K χ r₀ M δ α h f Zf i j t u z v -
       forceDir K χ r₀ M δ α h f Zf j i t u z v)) +
  inner ℝ (fderiv ℝ (st ψ b a₀ f Zf i t u) z (stepV v)) (Kr K χ r X)

theorem space_line (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ) (hr₀ : 0 < r₀) (hM : 0 < M)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (δ α : ℝ) (hh : 0 < h)
    (ht : t ∈ Icc (0:ℝ) T) (i j : Fin N) :
    ∀ᵐ z, ∀ v : Fin N → Pos d,
      IntervalIntegrable (fun u => (1-(t-u)/h)*spaceTerm K χ ψ r₀ M δ α r b h f a₀ Zf i j t u z v)
        volume (max (t-h) 0) t ∧
      HasDerivAt (fun x : ℝ => primitive K χ ψ r₀ M δ α r b h f a₀ Zf t i j (t,z+(x-1) • stepV v))
        (∫ u in max (t-h) 0..t, (1-(t-u)/h)*spaceTerm K χ ψ r₀ M δ α r b h f a₀ Zf i j t u z v) 1 := by
  let g (u) (z : Config d N) := source K χ ψ r₀ M δ α r b h f a₀ Zf t i j u (t,z)
  have hG : Family g := (source_fam hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM ha₀ hT hψ hrpos hb δ α h t i j).comp
    (Family.ofLocal (show ContDiff ℝ 1 (fun z : Config d N => (t,z)) by fun_prop).locallyLipschitz)
  have hσ := state_ae (st_fam hd hK2 hs hKb hr hw hsol hZ hf₀ ha₀ hT hψ hb i t) (max (t-h) 0) t
  have hX := scaled_ae (N:=N) hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ α h ht hh
  filter_upwards [hσ,hX i j,hX j i] with z hs' hi hj v
  refine line_window (z:=z) (v:=stepV v)
    (D:=fun u => spaceTerm K χ ψ r₀ M δ α r b h f a₀ Zf i j t u z v) hG hh ht.1 ?_
  filter_upwards [hs',hi,hj,ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (show ∀ᵐ u ∂volume, u ≠ t by rw [ae_iff]; simp)] with u hst hx hy hu hne
  have huT : u ∈ Icc (0:ℝ) T := ⟨(le_max_right _ _).trans hu.1.le,hu.2.trans ht.2⟩
  have ht' := lt_of_le_of_ne hu.2 hne
  have hxi := shift_direction hd hK2 hs hKb hr hw hsol hZ hf₀ χ r₀ M δ α h ht huT ht' i j hx v
  have hxj := shift_direction hd hK2 hs hKb hr hw hsol hZ hf₀ χ r₀ M δ α h ht huT ht' j i hy v
  have hk := ((Kr_contDiff hχ hK2 hrpos).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt
    (1:ℝ) (hxi.sub hxj)
  simpa only [Function.comp_def,Pi.sub_apply,sub_self,zero_smul,add_zero] using!
    (direction hst (stepV v)).inner ℝ hk

#print axioms space_line
end Fine
end KineticRiesz.Pro.MainC
