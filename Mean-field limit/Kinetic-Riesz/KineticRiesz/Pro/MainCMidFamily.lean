module
public import KineticRiesz.Pro.MainCMidFlow

/-! Transporting the velocity window to a fixed reference time. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneC.LemPairAux Fine
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {r₀ M δ H α t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}


namespace Mid
def auxU (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ)
    (f : ℝ → Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ}
    (a : ℝ) (i j : Fin N) (p : ℝ × Config d N) : Pos d :=
  ∫ w in max (p.1-H) 0..p.1, (1-(p.1-w)/H) •
    Bfield K χ r₀ M δ H α f Zf Finset.univ p.2 i j a (projIcc 0 (T:ℝ) T.2 w)

def X (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ)
    (f : ℝ → Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ}
    (a : ℝ) (i j : Fin N) (u : ℝ) (p : ℝ × Config d N) : Pos d :=
  let z := flowAt Zf p.1 a (p.2 i)
  (flowAt Zf u p.1 (z.1, z.2 - auxU K χ r₀ M δ H α f Zf a i j p)).1

theorem X_eq (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) (hH : 0 < H) (α : ℝ)
    (a : ℝ) (i j : Fin N) (u : ℝ) (ht : t ∈ Icc (0:ℝ) T) (Z : Config d N) :
    X K χ r₀ M δ H α f Zf a i j u (t,Z) =
      Xtilde K χ r₀ M δ H α f Zf Finset.univ (fun k => flowAt Zf t a (Z k)) i j 1 t u := by
  have he : auxU K χ r₀ M δ H α f Zf a i j (t,Z) =
    Ushift K χ r₀ M δ H α f Zf Finset.univ (fun k => flowAt Zf t a (Z k)) i j t := by
    refine intervalIntegral.integral_congr fun w hw' => ?_
    have hm := uIcc_subset_Icc (show max (t-H) 0 ∈ Icc (0:ℝ) T from
      ⟨le_max_right _ _,max_le ((sub_le_self _ hH.le).trans ht.2) T.2⟩) ht hw'
    have hc : (projIcc 0 (T:ℝ) T.2 w : ℝ) = w := congrArg Subtype.val (projIcc_of_mem T.2 hm)
    simp only [hc,Bfield,flowAt_cocycle hd hK2 hs hKb hr hw hsol hZ hf₀]
  simp only [X,Xtilde,he,one_smul]

theorem auxU_lip (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) (hH : 0 < H) (α : ℝ)
    (a : ℝ) (i j : Fin N) : LocallyLipschitz (auxU K χ r₀ M δ H α f Zf a i j) := by
  have hB := Bfield_param_gen hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α Finset.univ
    (fun (_ : ℝ) (z : Config d N) => z)
    (fun k => IsParamC1On.of_contDiff (by fun_prop)) i j a
  have hp : Family (fun q : Unit × ℝ => fun p : ℝ × Config d N => (1-(p.1-q.2)/H)) :=
    ((Family.ofLocal (contDiff_fst (𝕜 := ℝ) (n := 1)).locallyLipschitz).sub
      (Family.const continuous_snd)).map
        (show ContDiff ℝ 1 (fun x : ℝ => 1-x/H) by fun_prop)
  have hb := ((Family.ofParam hB).reindex
    (continuous_snd : Continuous (Prod.snd : Unit × ℝ → ℝ))).comp
      (Family.ofLocal (show ContDiff ℝ 1 (Prod.snd : ℝ × Config d N → Config d N) by fun_prop).locallyLipschitz)
  have hi := (hp.prod hb).map (show ContDiff ℝ 1 (fun p : ℝ × Pos d => p.1 • p.2) by fun_prop)
  exact (hi.integral (Family.ofLocal (lower_lip H).locallyLipschitz)
    (Family.ofLocal (contDiff_fst (𝕜 := ℝ) (n := 1)).locallyLipschitz)).loc ()

theorem inverse_fam (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (g : ℝ × Config d N → Phase d) (hg : LocallyLipschitz g) :
    Family (fun u => fun p : ℝ × Config d N => (flowAt Zf u p.1 (g p)).1) := by
  obtain ⟨L,B,hL,hB⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (by have := KineticRiesz.Impl.LaneA.ForceC1.one_add_lt_of_eqRange hr; linarith) hw hsol
  have hb : LocallyLipschitz fun p : ℝ × Phase d => flowAt Zf 0 p.1 p.2 := by
    unfold flowAt
    have he : projIcc 0 (T:ℝ) T.2 (0:ℝ) = ⟨0,left_mem_Icc.2 T.2⟩ := projIcc_of_mem _ (left_mem_Icc.2 T.2)
    simp only [he]
    exact inverse_lip hZ hL hB
  have hp := (show ContDiff ℝ 1 (Prod.fst : ℝ × Config d N → ℝ) by fun_prop).locallyLipschitz
  have hx := hb.comp (hp.prodMk hg)
  have hf := ((flow_family hd hK2 hs hKb hr hw hsol hZ 0).comp
    (Family.ofLocal hx)).map (show ContDiff ℝ 1 (Prod.fst : Phase d → Pos d) by fun_prop)
  simp only [Function.comp_def] at hf
  simp only [flowAt_cocycle hd hK2 hs hKb hr hw hsol hZ hf₀] at hf
  exact hf

theorem X_fam (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) (hH : 0 < H) (α : ℝ)
    (a : ℝ) (i j : Fin N) : Family (X K χ r₀ M δ H α f Zf a i j) := by
  have he := (show ContDiff ℝ 1 (fun p : ℝ × Config d N => (p.1,p.2 i)) by fun_prop).locallyLipschitz
  have hG := (forward_lip hd hK2 hs hKb hr hw hsol hZ hf₀ a).comp he
  have hU := auxU_lip hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α a i j
  have hφ := (show ContDiff ℝ 1 (fun q : Phase d × Pos d => (q.1.1,q.1.2-q.2)) by fun_prop).locallyLipschitz
  have hg := hφ.comp (hG.prodMk hU)
  have hX := inverse_fam hd hK2 hs hKb hr hw hsol hZ hf₀ _ hg
  unfold X
  simp only [Function.comp_def] at hX
  exact hX

#print axioms X_fam
end Mid
end KineticRiesz.Pro.MainC
