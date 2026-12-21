module
public import KineticRiesz.Pro.MainCMidTangent
public import KineticRiesz.Pro.MainCMidWindow
public import KineticRiesz.Pro.MainPDirection

/-! Equation velder, lines 2801–2826.  The two derivatives are the
ones used by Fine.material_split, with the full source set or any fixed
subset of it. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Impl.LaneC.ShiftsAux

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {r₀ M δ H α t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}


theorem Xtilde_flow_deriv (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) (hH : 0 < H) (α : ℝ)
    (I : Finset (Fin N)) (Z : Config d N) (i j : Fin N)
    (ht : t ∈ Ioo (0:ℝ) T) (htH : t ≠ H) (hu : u ∈ Icc (0:ℝ) T) :
    let U := Ushift K χ r₀ M δ H α f Zf I Z i j t
    let V := Vshift K χ r₀ M δ H α f Zf I Z i j t
    let B := Bfield K χ r₀ M δ H α f Zf I Z i j t t
    let p : Phase d := ((Z i).1, (Z i).2-U)
    HasDerivAt (fun v => Xtilde K χ r₀ M δ H α f Zf I (fun k => flowAt Zf v t (Z k)) i j 1 v u)
      (fderiv ℝ (flowAt Zf u t) p (U,V-B)).1 t := by
  intro U V B p
  have ht' := Ioo_subset_Icc_self ht
  let q := fun v => flowAt Zf v t (Z i)
  let G := fun v => Ushift K χ r₀ M δ H α f Zf I (fun k => flowAt Zf v t (Z k)) i j v
  let P := fun v => q v - ((0:Pos d),G v)
  have hq : HasDerivAt q ((Z i).2, vlasovForce K (f t) (Z i).1) t := by
    simpa only [flowAt_self hZ] using
      (flowAt_hasDerivWithinAt hZ ht' (Z i) ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hG : HasDerivAt G (B-V) t :=
    Ushift_flow_deriv hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α I Z i j ht htH
  have hP : HasDerivAt P
      (((Z i).2, vlasovForce K (f t) (Z i).1)-((0:Pos d),B-V)) t :=
    hq.sub ((hasDerivAt_const t (0:Pos d)).prodMk hG)
  have he : P t = p := by simp [P,p,G,q,U,flowAt_self hZ,Prod.ext_iff]
  have ha : ((Z i).2, vlasovForce K (f t) (Z i).1)-((0:Pos d),B-V) -
      ((P t).2,vlasovForce K (f t) (P t).1) = (U,V-B) := by
    rw [he]; ext1 <;> simp only [p,Prod.fst_sub,Prod.snd_sub] <;> abel
  have hd' := backward_deriv hd hK2 hs hKb hr hw hsol hZ hf₀ ht hu hP
  rw [ha,he] at hd'
  refine ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt _ hd').congr_of_eventuallyEq
    (Eventually.of_forall fun v => ?_)
  have hPv : P v = ((q v).1,(q v).2-G v) := by
    ext1 <;> simp only [P,Prod.fst_sub,Prod.snd_sub,sub_zero]
  rw [Function.comp_apply,hPv]
  simp only [Xtilde,one_smul] <;> rfl
theorem Xtilde_state_deriv (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) (hH : 0 < H) (α : ℝ)
    (I : Finset (Fin N)) (Z : Config d N) (i j : Fin N)
    (ht : t ∈ Icc (0:ℝ) T) (u : ℝ) (v : Fin N → Pos d) :
    let U := fun z => Ushift K χ r₀ M δ H α f Zf I z i j t
    let p : Phase d := ((Z i).1, (Z i).2-U Z)
    HasDerivAt (fun x : ℝ => Xtilde K χ r₀ M δ H α f Zf I (Z+(x-1) • Fine.stepV v) i j 1 t u)
      (velJacAt Zf u t p (v i - ∑ k, vDeriv U Z k (v k))) 1 := by
  intro U p
  let q := fun x : ℝ => (Z i).2 + (x-1) • v i - U (Z+(x-1) • Fine.stepV v)
  have hU := Ushift_state_deriv hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ hH α I Z i j ht v
  have hq : HasDerivAt q (v i - ∑ k, vDeriv U Z k (v k)) 1 := by
    have hh := ((((hasDerivAt_id' (1:ℝ)).sub_const 1).smul_const (v i)).const_add (Z i).2).sub hU
    rwa [one_smul] at hh
  have hD := velJac_hasFDerivAt
    ((flowAt_regular hd hK2 hs hKb hr hw hsol hZ).1 u t ((Z i).1,q 1))
  have he : q 1 = (Z i).2 - U Z := by simp [q]
  have h := hD.comp_hasDerivAt 1 hq
  rw [he] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  simp only [Xtilde,Function.comp_apply,q,U,Pi.add_apply,Pi.smul_apply,Fine.stepV,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_zero,add_zero,one_smul]

theorem velder_combine (J : Phase d →L[ℝ] Phase d) (U V B Δ D : Pos d) :
    (J (U,V-B)).1 + (J (0,Δ-D)).1 =
    (J (U,0)).1 + (J (0,Δ-B+V-D)).1 := by
  rw [← Prod.fst_add,← Prod.fst_add,← map_add,← map_add]
  congr 2
  ext1 <;> simp only [Prod.fst_add,Prod.snd_add] <;> abel

#print axioms Xtilde_flow_deriv
#print axioms Xtilde_state_deriv
#print axioms velder_combine
end KineticRiesz.Pro.MainC
