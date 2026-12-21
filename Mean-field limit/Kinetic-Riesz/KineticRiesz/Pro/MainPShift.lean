module
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import KineticRiesz.Pro.MainPFlow
public import KineticRiesz.Pro.MainPIntegral

/-! Shifted positions in phase coordinates transported from a fixed base time. -/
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

def velocity (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ α h : ℝ)
    (f : ℝ → Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ}
    (a : ℝ) (i j : Fin N) (u v : ℝ) (z : Config d N) : Pos d :=
  velJacAt Zf u v (flowAt Zf v a (z i))
    (Bfield K χ r₀ M δ h α f Zf Finset.univ z i j a (projIcc 0 (T:ℝ) T.2 v))

def shifted (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ α h : ℝ)
    (f : ℝ → Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ}
    (a : ℝ) (i j : Fin N) (u : ℝ) (p : ℝ × Config d N) : Pos d :=
  (flowAt Zf u a (p.2 i)).1 - ∫ v in u..p.1, velocity K χ r₀ M δ α h f Zf a i j u v p.2

def source (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ α r b h : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ}
    (a : ℝ) (i j : Fin N) (u : ℝ) (p : ℝ × Config d N) : ℝ :=
  inner ℝ (score ψ b a₀ f Zf u (flowAt Zf u a (p.2 i))) (Kr K χ r
    (shifted K χ r₀ M δ α h f Zf a i j u p - shifted K χ r₀ M δ α h f Zf a j i u p))

theorem velocity_fam (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ) (hr₀ : 0 < r₀) (hM : 0 < M) (δ α h a : ℝ) (i j : Fin N) :
    Family fun q : ℝ × ℝ => velocity K χ r₀ M δ α h f Zf a i j q.1 q.2 := by
  have hB := Bfield_param_gen hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ h α Finset.univ
    (fun (_ : ℝ) (z : Config d N) => z)
    (fun k => IsParamC1On.of_contDiff (by fun_prop)) i j a
  have hF : Family (fun q : ℝ × ℝ => fun z : Config d N => flowAt Zf q.2 a (z i)) :=
    ((flow_family hd hK2 hs hKb hr hw hsol hZ a).reindex continuous_snd).comp
      (Family.ofLocal (show ContDiff ℝ 1 (fun z : Config d N => z i) by fun_prop).locallyLipschitz)
  exact (((jac_family hd hK2 hs hKb hr hw hsol hZ).comp hF).prod
    ((Family.ofParam hB).reindex continuous_snd)).map
    (show ContDiff ℝ 1 (fun p : (Pos d →L[ℝ] Pos d) × Pos d => p.1 p.2) by fun_prop)

theorem shifted_fam (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ) (hr₀ : 0 < r₀) (hM : 0 < M) (δ α h a : ℝ) (i j : Fin N) :
    Family (shifted K χ r₀ M δ α h f Zf a i j) := by
  have hv : Family fun q : ℝ × ℝ => fun p : ℝ × Config d N =>
      velocity K χ r₀ M δ α h f Zf a i j q.1 q.2 p.2 :=
    (velocity_fam hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ α h a i j).comp
      (Family.ofLocal (contDiff_snd (n := 1) (𝕜 := ℝ)).locallyLipschitz)
  have hf := (flow_family hd hK2 hs hKb hr hw hsol hZ a).comp (Family.ofLocal
    (show ContDiff ℝ 1 (fun p : ℝ × Config d N => p.2 i) by fun_prop).locallyLipschitz)
  exact (hf.map contDiff_fst).sub (hv.integral (Family.const continuous_id)
    (Family.ofLocal (contDiff_fst (n := 1) (𝕜 := ℝ)).locallyLipschitz))

theorem source_fam (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ) (hr₀ : 0 < r₀) (hM : 0 < M)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (δ α h a : ℝ) (i j : Fin N) :
    Family (source K χ ψ r₀ M δ α r b h f a₀ Zf a i j) := by
  have hp := shifted_fam (N := N) hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ α h a
  have hf := (flow_family hd hK2 hs hKb hr hw hsol hZ a).comp (Family.ofLocal
    (show ContDiff ℝ 1 (fun p : ℝ × Config d N => p.2 i) by fun_prop).locallyLipschitz)
  have hs' := (score_family hd hK2 hs hKb hr hw hsol hZ hf₀ ha₀ hT hψ hb).comp hf
  exact (hs'.prod (((hp i j).sub (hp j i)).map
    ((Kr_contDiff hχ hK2 hrpos).of_le (by norm_num)))).map
    (show ContDiff ℝ 1 (fun p : Pos d × Pos d => inner ℝ p.1 p.2) from
      (contDiff_fst.inner ℝ contDiff_snd))

#print axioms source_fam
end Fine
end KineticRiesz.Pro.MainC
