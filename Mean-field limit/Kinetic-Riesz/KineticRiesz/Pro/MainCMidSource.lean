module
public import KineticRiesz.Pro.MainCMidFamily
public import KineticRiesz.Pro.MainPVariation

/-! Pull back the difference of the two forces before differentiating.
The endpoint score is shared, so its derivative multiplies a difference. -/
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

def integrand (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H α r b : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ)
    {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (a : ℝ) (i j : Fin N) (u : ℝ) (p : ℝ × Config d N) : ℝ :=
  let Y := X K χ r₀ M δ H α f Zf a i j u p - X K χ r₀ M δ H α f Zf a j i u p
  let Y₀ := (flowAt Zf u a (p.2 i)).1 - (flowAt Zf u a (p.2 j)).1
  inner ℝ (st ψ b a₀ f Zf i a u p.2) (Kr K χ r Y - Kr K χ r Y₀)

def pairY (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H α r b : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ)
    {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (h : ℝ) (i j : Fin N) (p : ℝ × Config d N) : ℝ :=
  window (fun u => integrand K χ ψ r₀ M δ H α r b f a₀ Zf p.1 i j u p) h p.1

theorem integrand_fam (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) (hH : 0 < H) (α : ℝ)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (a : ℝ) (i j : Fin N) :
    Family (integrand K χ ψ r₀ M δ H α r b f a₀ Zf a i j) := by
  have hS := (st_fam hd hK2 hs hKb hr hw hsol hZ hf₀ ha₀ hT hψ hb i a).comp
    (Family.ofLocal (show ContDiff ℝ 1 (Prod.snd : ℝ × Config d N → Config d N) by fun_prop).locallyLipschitz)
  have hF (k : Fin N) := ((flow_family hd hK2 hs hKb hr hw hsol hZ a).comp
    (Family.ofLocal (show ContDiff ℝ 1 (fun p : ℝ × Config d N => p.2 k) by fun_prop).locallyLipschitz)).map
      contDiff_fst
  have hK : ContDiff ℝ 1 (Kr K χ r) := (Kr_contDiff hχ hK2 hrpos).of_le (by norm_num)
  have hX := X_fam (N:=N) hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α a
  exact (hS.prod ((((hX i j).sub (hX j i)).map hK).sub
    (((hF i).sub (hF j)).map hK))).map (contDiff_fst.inner ℝ contDiff_snd)


theorem pull (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) (hH : 0 < H) (α : ℝ)
    (ψ : ℝ → ℝ) (a₀ : Phase d → ℝ) (r b h a : ℝ)
    (i j : Fin N) (ht : t ∈ Icc (0:ℝ) T) (Z : Config d N) :
    pairY K χ ψ r₀ M δ H α r b f a₀ Zf h i j (t,fun k => flowAt Zf t a (Z k)) =
      window (fun u => integrand K χ ψ r₀ M δ H α r b f a₀ Zf a i j u (t,Z)) h t := by
  let z := fun k => flowAt Zf t a (Z k)
  have he (k l : Fin N) (u : ℝ) :
      X K χ r₀ M δ H α f Zf t k l u (t,z) = X K χ r₀ M δ H α f Zf a k l u (t,Z) := by
    rw [X_eq hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α t k l u ht z,
      X_eq hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α a k l u ht Z]
    simp only [flowAt_self hZ,z]
  change window (fun u => integrand K χ ψ r₀ M δ H α r b f a₀ Zf t i j u (t,z)) h t = _
  congr 1
  funext u
  simp only [integrand,he,st]
  simp only [z,flowAt_cocycle hd hK2 hs hKb hr hw hsol hZ hf₀]

theorem pairY_lip (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) (hH : 0 < H) (α : ℝ)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (h : ℝ) (i j : Fin N) :
    LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) (pairY K χ ψ r₀ M δ H α r b f a₀ Zf h i j) := by
  let S := Icc (0:ℝ) T ×ˢ (univ : Set (Config d N))
  let P := fun p : ℝ × Config d N => window
    (fun u => integrand K χ ψ r₀ M δ H α r b f a₀ Zf 0 i j u p) h p.1
  have hP : LocallyLipschitz P := by
    have hp : Family (fun q : Unit × ℝ => fun p : ℝ × Config d N => 1-(p.1-q.2)/h) :=
      ((Family.ofLocal (contDiff_fst (𝕜 := ℝ) (n := 1)).locallyLipschitz).sub
        (Family.const continuous_snd)).map (show ContDiff ℝ 1 (fun x : ℝ => 1-x/h) by fun_prop)
    have hg := (integrand_fam hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ha₀ hT hψ hrpos hb 0 i j).reindex
      (continuous_snd : Continuous (Prod.snd : Unit × ℝ → ℝ))
    have hI := (hp.prod hg).map (contDiff_fst.mul contDiff_snd)
    exact (hI.integral (Family.ofLocal (lower_lip h).locallyLipschitz)
      (Family.ofLocal (contDiff_fst (𝕜 := ℝ) (n := 1)).locallyLipschitz)).loc ()
  let g := fun p : ℝ × Config d N => P (p.1,fun k => flowAt Zf 0 p.1 (p.2 k))
  have hg : LocallyLipschitz g := hP.comp (back_lip hd hK2 hs hKb hr hw hsol hZ N)
  have he (p) (hp : p ∈ S) : pairY K χ ψ r₀ M δ H α r b f a₀ Zf h i j p = g p := by
    simpa only [flowAt_cocycle hd hK2 hs hKb hr hw hsol hZ hf₀,flowAt_self hZ] using
      pull hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α ψ a₀ r b h 0 i j hp.1 (fun k => flowAt Zf 0 p.1 (p.2 k))
  intro p hp
  obtain ⟨L,U,hU,hL⟩ := hg p
  refine ⟨L,U ∩ S,inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin,
    fun x hx y hy => ?_⟩
  rw [he x hx.2,he y hy.2]
  exact hL hx.1 hy.1

#print axioms pairY_lip
end Mid
end KineticRiesz.Pro.MainC
