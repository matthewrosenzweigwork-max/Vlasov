module
public import KineticRiesz.Ext.KRTagged.Regular
public import KineticRiesz.Ext.KRTagged.Exchange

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


def raw (K : Pos d → Pos d) (χ : Pos d → ℝ)
    (Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d)
    (r u t : ℝ) (p : Phase d × Phase d) :=
  dyadicPiece K χ r ((flow Zf u t p.1).1 - (flow Zf u t p.2).1)

def weighted (K : Pos d → Pos d) (χ : Pos d → ℝ)
    (Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d)
    (r : ℝ) (q : ℝ → ℝ) (a t : ℝ) (z z' : Phase d) :=
  ∫ u in a..t, q u • raw K χ Zf r u t (z,z')

variable {M : ℝ} {D P : ℝ≥0}
    (H : Regular K χ f₀ f Zf r M D P)

include H

theorem Regular.weight_cont (a t : ℝ) {q : ℝ → ℝ} (hq : Continuous q) (z : Phase d) :
    Continuous (weighted K χ Zf r q a t z) := by
  unfold weighted
  refine continuous_moving (g := fun (y : Phase d) u => q u • raw K χ Zf r u t (z,y))
    ?_ continuous_const continuous_const
  have hc : Continuous (fun p : Phase d × ℝ => raw K χ Zf r p.2 t (z,p.1)) :=
    H.kdiff.continuous.comp
      ((H.zcont.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_const))).fst.sub
       (H.zcont.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_fst))).fst)
  exact (hq.comp (continuous_snd : Continuous (Prod.snd : Phase d × ℝ → ℝ))).smul hc

theorem Regular.center_weight {a t : ℝ} (ha : a ≤ t) (ht : t ∈ Icc (0:ℝ) T)
    {q : ℝ → ℝ} (hq : Continuous q) (p : Phase d × Phase d) :
    centerSecond (f (clampT T t)) (weighted K χ Zf r q a t) p.1 p.2 =
      ∫ u in a..t, q u • Material.source K χ f T r u (travel Zf u t p) := by
  have hp := H.prob
  let μ := densMeas f₀
  haveI : IsProbabilityMeasure μ := hp
  let G := fun (u : ℝ) (y : Phase d) => dyadicPiece K χ r ((flow Zf u t p.1).1 - (flow Zf u 0 y).1)
  have hg : Continuous (Function.uncurry G) :=
    H.kdiff.continuous.comp
      ((H.zcont.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_const))).fst.sub
       (H.zcont.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).fst)
  have he (u : ℝ) : Material.source K χ f T r u (travel Zf u t p) =
      raw K χ Zf r u t p - ∫ y, G u y ∂μ :=
    H.center u (c := fun z z' => dyadicPiece K χ r (z.1-z'.1)) (flow Zf u t p.1) (flow Zf u t p.2) (H.kdiff.continuous.comp (continuous_const.sub continuous_fst))

  have hc : Continuous (fun u => raw K χ Zf r u t p) :=
    H.kdiff.continuous.comp
      ((H.zcont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).fst.sub
       (H.zcont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).fst)
  have hproj (y : Phase d) :
      weighted K χ Zf r q a t p.1 (flow Zf t 0 y) = ∫ u in a..t, q u • G u y := by
    simp only [weighted,raw,H.cocycle t ht,G]
  rw [H.center t (c := weighted K χ Zf r q a t) p.1 p.2 (H.weight_cont a t hq p.1)]
  simp_rw [he,hproj]
  exact exchange (μ := μ) ha hq hg (fun _ _ => H.bound _) hc
#print axioms Regular.center_weight
end KineticRiesz.Pro.Tagged.Material
