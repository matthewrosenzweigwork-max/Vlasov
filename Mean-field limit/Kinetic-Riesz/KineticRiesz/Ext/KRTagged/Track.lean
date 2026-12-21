module
public import KineticRiesz.Ext.KRTagged.Along
public import KineticRiesz.Ext.KRTagged.BDiff

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric Topology
open scoped Interval NNReal ENNReal
namespace KineticRiesz.Pro.Tagged.Material
open KineticRiesz.Pro.SF KineticRiesz.Fluct KineticRiesz.Pro.Fluct

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
    {L : ℝ≥0} {χ : Pos d → ℝ} {r h : ℝ}

variable {M : ℝ} {D P : ℝ≥0}
    (H : Regular K χ f₀ f Zf r M D P)

def S (K : Pos d → Pos d) (χ : Pos d → ℝ) (f : ℝ → Phase d → ℝ)
    (Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d) (r h t : ℝ)
    (p : Phase d × Phase d) :=
  A K χ f Zf r h t p - source K χ f T r t p

include H
theorem Regular.along (hh : 0 < h) {a b : ℝ}
    (ha : a ∈ Icc (0:ℝ) T) (hb : b ∈ Icc (0:ℝ) T) (p : Phase d × Phase d) :
    B K χ f Zf r h a (travel Zf a b p) =
      B K χ f Zf r h b p + ∫ u in a..b, S K χ f Zf r h u (travel Zf u b p) := by
  have hgc : Continuous (g K χ f Zf r b p) := by
    have h' := H.gcont.comp (show Continuous (fun u : ℝ => ((b,p),u)) by fun_prop)
    simpa only [Function.comp_def] using! h'
  have he (v) (hv : v ∈ Icc (0:ℝ) T) :
      g K χ f Zf r v (travel Zf v b p) = g K χ f Zf r b p := by
    funext u
    simp only [g,travel,H.cocycle v hv]
  have hs : EqOn (fun u => S K χ f Zf r h u (travel Zf u b p))
      (fun u => -(g K χ f Zf r b p u - avg (g K χ f Zf r b p) h u)) [[a,b]] := by
    intro u hu
    have hu' := uIcc_subset_Icc ha hb hu
    dsimp only [S]
    rw [(H.wform hh hu' _).2,he u hu',neg_sub]
    rfl
  rw [(H.wform hh ha _).1,he a ha,(H.wform hh hb _).1,intervalIntegral.integral_congr hs,
    intervalIntegral.integral_neg,← window_increment hgc hh]
  abel

section
/-- Local copy of Mathlib's `Prod.continuousSMul` at `Phase d × Phase d`, so the statement of
`Regular.material` does not need a long instance search (`ContinuousSMul` is a `Prop`). -/
local instance instContinuousSMulPhasePair : ContinuousSMul ℝ (Phase d × Phase d) :=
  Prod.continuousSMul

theorem Regular.material (hh : 0 < h)
    {x e : ℝ → Phase d × Phase d}
    (hx : ContinuousOn x (Icc (0:ℝ) T)) (he : ContinuousOn e (Icc (0:ℝ) T))
    (hd : ∀ a ∈ Icc (0:ℝ) T, HasDerivWithinAt
      (fun b => travel Zf a b (x b)) (e a) (Icc (0:ℝ) T) a) :
    let J := fun u => Material.source K χ f T r u (x u)
    let D := fun u => fderiv ℝ (B K χ f Zf r h u) (x u) (e u)
    let F := fun u => A K χ f Zf r h u (x u)
    IntervalIntegrable F volume 0 T ∧ IntervalIntegrable D volume 0 T ∧
    IntervalIntegrable J volume 0 T ∧ ∀ t ∈ Icc (0:ℝ) T,
      (∫ u in (0:ℝ)..t, J u) = B K χ f Zf r h t (x t) +
        (∫ u in (0:ℝ)..t, F u) - (∫ u in (0:ℝ)..t, D u) := by
  intro J D' F
  let U := B K χ f Zf r h
  let W := S K χ f Zf r h
  let Y := fun a b => travel Zf a b (x b)
  let I := Icc (0:ℝ) (T:ℝ)
  have hY : ContinuousOn (Function.uncurry Y) (I ×ˢ I) := by
    have hxt := hx.comp (continuous_snd.continuousOn (s := I ×ˢ I)) (fun _ h => h.2)
    exact (H.zcont.comp_continuousOn (continuous_fst.continuousOn.prodMk
      (continuous_snd.continuousOn.prodMk hxt.fst))).prodMk
      (H.zcont.comp_continuousOn (continuous_fst.continuousOn.prodMk
      (continuous_snd.continuousOn.prodMk hxt.snd)))
  have hdiag (a) (_ : a ∈ I) : Y a a = x a := by simp [Y,travel,H.diag]
  have hW : Continuous (Function.uncurry W) := by
    simpa only [Function.uncurry,Pi.sub_def,W,S] using! (H.Acont hh).sub H.source
  have hF : IntervalIntegrable F volume 0 T := by
    simpa only [Function.comp_def,Function.uncurry,id_eq,F] using!
      ((H.Acont hh).comp_continuousOn (continuousOn_id.prodMk hx)).intervalIntegrable_of_Icc T.2
  have hJ : IntervalIntegrable J volume 0 T := by
    simpa only [Function.comp_def,Function.uncurry,id_eq,J] using!
      (H.source.comp_continuousOn (continuousOn_id.prodMk hx)).intervalIntegrable_of_Icc T.2
  obtain ⟨C,hC⟩ := H.b_diff hh
  obtain ⟨M',hM⟩ := isCompact_Icc.exists_bound_of_continuousOn he
  have hd' (a) (ha : a ∈ I) :
      HasDerivWithinAt (fun b => U b (x b) + ∫ u in (0:ℝ)..b, W u (x u))
        (D' a) I a := by
    refine Material.compensated_derivative (Y := Y) (x := x) (e := e)
      (G := U) (S := W) ha hY hx hdiag (hd a ha) (hC a ha).1 hW (hF.sub hJ)
      (fun b hb => ?_) (fun b hb => H.along hh ha hb (x b))
    have hc : ContinuousOn (fun u => Y u b) I :=
      hY.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hu => ⟨hu,hb⟩)
    exact (hW.comp_continuousOn (continuousOn_id.prodMk hc)).intervalIntegrable_of_Icc T.2
  have hD (a) (ha : a ∈ I) : ‖D' a‖ ≤ C*M' := by
    refine ((fderiv ℝ (U a) (x a)).le_opNorm _).trans ?_
    exact mul_le_mul ((hC a ha).2 _) (hM _ ha) (norm_nonneg _)
      ((norm_nonneg _).trans ((hC a ha).2 (x a)))
  have hftc (t) (ht : t ∈ I) :=
    Material.compensated_ftc ht.1 (fun b => U b (x b)) D' (fun b => W b (x b))
      (Material.subinterval_integrable (hF.sub hJ) ⟨le_rfl,T.2⟩ ht)
      (fun a ha => (hd' a ⟨ha.1,ha.2.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2))
      (fun a ha => hD a ⟨ha.1,ha.2.trans ht.2⟩)
  have hDi := (hftc T ⟨T.2,le_rfl⟩).1
  refine ⟨hF,hDi,hJ,fun t ht => ?_⟩
  have hfin := (hftc t ht).2
  have h₀ : (0:ℝ) ∈ I := ⟨le_rfl,T.2⟩
  have hz : U 0 (x 0) = 0 := by
    rw [show U 0 (x 0) = _ from (H.wform hh h₀ (x 0)).1,win,
      max_eq_right (by linarith : 0-h ≤ 0),intervalIntegral.integral_same]
  have hW' : (fun u => W u (x u)) = (fun u => F u - J u) := rfl
  rw [hz,sub_zero,intervalIntegral.integral_sub (g := fun u => W u (x u)) (Material.subinterval_integrable hDi h₀ ht)
    (Material.subinterval_integrable (hF.sub hJ) h₀ ht),hW',
    intervalIntegral.integral_sub (Material.subinterval_integrable hF h₀ ht)
    (Material.subinterval_integrable hJ h₀ ht)] at hfin
  change _ = U t (x t) + _ - _
  rw [hfin]
  abel

end

#print axioms Regular.material
end KineticRiesz.Pro.Tagged.Material
