module
public import KineticRiesz.Pro.MainPLip
public import KineticRiesz.Pro.MainPSpatial
public import KineticRiesz.Pro.MainCThird
public import KineticRiesz.Impl.LaneC.ShiftsJ
public import KineticRiesz.Frozen.LaneC.Sec2.DeltaK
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
open KineticRiesz.Impl.LaneC.ShiftsAux

theorem fineB_lip (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ) (hr₀ : 0 < r₀) (hM : 0 < M)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (δ α : ℝ) (hh : 0 < h) (i j : Fin N) :
    LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) (fineB K χ ψ r₀ M δ α r b h f a₀ Zf i j) := by
  let S := Icc (0:ℝ) T ×ˢ (univ : Set (Config d N))
  let g := fun p : ℝ × Config d N => primitive K χ ψ r₀ M δ α r b h f a₀ Zf 0 i j
    (p.1,fun k => flowAt Zf 0 p.1 (p.2 k))
  have he (p) (hp : p ∈ S) : fineB K χ ψ r₀ M δ α r b h f a₀ Zf i j p = g p := by
    have hf := primitive_eq hd hK2 hs hKb hr hw hsol hZ hf₀ χ ψ r₀ M δ α r b hh a₀
      (left_mem_Icc.2 T.2) hp.1 i j (fun k => flowAt Zf 0 p.1 (p.2 k))
    have hback (k) : flowAt Zf p.1 0 (flowAt Zf 0 p.1 (p.2 k)) = p.2 k :=
      (cocycle hd hK2 hs hKb hr hw hsol hZ hf₀ hp.1 (left_mem_Icc.2 T.2) hp.1 _).trans (hZ _ _).1
    rw [show (fun k => flowAt Zf p.1 0 (flowAt Zf 0 p.1 (p.2 k))) = p.2 from funext hback] at hf
    exact hf
  intro p hp
  obtain ⟨L,U,hU,hL⟩ := pull_lip hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM ha₀ hT hψ hrpos hb δ α h i j p
  refine ⟨L,U ∩ S,inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin,
    fun x hx y hy => ?_⟩
  rw [he x hx.2,he y hy.2]
  exact hL hx.1 hy.1

theorem material_split
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (ht : t ∈ Ioo (0:ℝ) T) (hN : 2 ≤ N) {z : Config d N}
    {B : ℝ × Config d N → ℝ} (hB : DifferentiableAt ℝ B (t,z))
    {D D' : ℝ} (hD : HasDerivWithinAt (fun x => B (x,fun k => flowAt Zf x t (z k)))
      D (Icc 0 t) t)
    (hD' : HasDerivAt (fun x : ℝ => B (t,z+(x-1) • stepV (DeltaK K (f t) z))) D' 1) :
    material K B t z = D + D' := by
  let v := stepV (DeltaK K (f t) z)
  have he : newtonField K z - meanField K (f t) z = v := by
    ext1 i
    rw [kick_sum K (f t) hN]
    simp only [v,stepV,DeltaK,Finset.filter_ne',kick]
    ext1
    · simp [Prod.fst_sum]
    · simp only [Prod.snd_sum,Prod.smul_snd]
  have hh := Ioo_subset_Icc_self ht
  have hb : HasDerivAt (fun x => fun k => flowAt Zf x t (z k)) (meanField K (f t) z) t := by
    rw [hasDerivAt_pi]
    intro i
    simpa only [flowAt_self hZ,meanField] using
      (flowAt_hasDerivWithinAt hZ hh (z i) hh).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have he₁ : (fun x => (x,fun k => flowAt Zf x t (z k))) t = (t,z) := by
    simp only [flowAt_self hZ]
  have h₁ : HasDerivAt (fun x => B (x,fun k => flowAt Zf x t (z k)))
      (fderiv ℝ B (t,z) (1,meanField K (f t) z)) t := by
    have hd := hB.hasFDerivAt
    rw [← he₁] at hd
    simpa only [he₁] using! hd.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hb)
  have he₂ : (fun x : ℝ => (t,z+(x-1) • v)) 1 = (t,z) := by simp
  have h₂ : HasDerivAt (fun x : ℝ => B (t,z+(x-1) • v)) (fderiv ℝ B (t,z) (0,v)) 1 := by
    have hd := hB.hasFDerivAt
    rw [← he₂] at hd
    simpa only [he₂,one_smul] using! hd.comp_hasDerivAt 1
      ((hasDerivAt_const (1:ℝ) t).prodMk ((((hasDerivAt_id' (1:ℝ)).sub_const 1).smul_const v).const_add z))
  have hu := uniqueDiffOn_Icc ht.1 t ⟨ht.1.le,le_rfl⟩
  rw [(hD.derivWithin hu).symm.trans (h₁.hasDerivWithinAt.derivWithin hu),
    hD'.unique h₂,← map_add,Prod.mk_add_mk,add_zero,← he,add_sub_cancel]
  rfl

#print axioms material_split
#print axioms fineB_lip
end Fine
end KineticRiesz.Pro.MainC
