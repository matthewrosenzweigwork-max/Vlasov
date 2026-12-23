module
public import KineticRiesz.Pro.ClassOmitQuad
public import KineticRiesz.Pro.CorEqualDyadEst
public import KineticRiesz.Pro.CorEqualQuadrature
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.EqualGrid
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Pro.Class
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassStab
open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneA.ThClass
open KineticRiesz.Impl.LaneP.LemEst KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneT.LemEst KineticRiesz.Pro.Est
variable {d n q N : ℕ} {hq : 2*q ≤ d}
variable {T Tst s c₀ β A A' A'' : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}

theorem exact_omit_quad_ev (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hp : 2 ≤ d-q)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1) (hAβ : A < β)
    (hb : BumpWith q hq c₀ h f₀) (hT : 0 ≤ T)
    (hTT : T < Tst) (hTst : ENNReal.ofReal Tst < rieszTMax s f₀)
    (hζ : IsCompCutoff s q hq f₀ Tst ζ) (L : ℝ) :
    ∀ᶠ N in atTop, ∀ Ψ, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
    ∀ H : ℝ, ∀ t ∈ Icc (0:ℝ) T,
    ∀ x ∈ comparisonRegion hq f₀ h Ψ ∅ ∅ H A A' A'' t,
    let Dv := fun i => accR s hq (count β q N) (side β N q) ∅ (fun j => (x j).1) i -
      refAcc s hq f₀ ζ (count β q N) (side β N q) Ψ i t (x i).1
    let b := fun i => bias s f₀ (count β q N) (side β N q) Ψ t i (x i).1
    let K := fun i j => centeredKernel f₀ (count β q N) (side β N q) Ψ (angAvgForce s q hq) j t (x i) (x j)
    ∀ i, ‖quadErr Dv b K i‖ ≤ (N : ℝ)^(-L) := by
  obtain ⟨K,δ,V,M,N₀,hK,hδ,hkr,hB⟩ := exact_compFlow_KRM hd hs0 hs hb hTst
    (hT.trans hTT.le) hζ hq0 hβ hrate
  filter_upwards [grid_quadrature (hq := hq) hs0 hs hp hq0 hβ hAβ hK hδ L,
    eventually_gt_atTop (0:ℕ),eventually_ge_atTop N₀] with N hN hn0 hN₀
  have hw := sum_gridWeight (β := β) (q := q) hn0
  intro Ψ hΨ H t ht x hx Dv b J i
  have ht' : t ∈ Icc (0:ℝ) Tst := ⟨ht.1,ht.2.trans hTT.le⟩
  obtain ⟨_,_,hreg⟩ := hΨ.regular
  have hf j := hB N hN₀ Ψ hΨ j t ht'
  have hxK j := ((hf j).1 (x j) (hx.2.1 j).ne').1
  have hm (j y) : |compDens f₀ Ψ j t y| ≤ M := by
    rw [abs_of_nonneg (show 0 ≤ compDens f₀ Ψ j t y from LaneA.bumpWith_nonneg hb _)]
    exact (hf j).2 _
  have hi j := LemEstInv.compDens_rot_invariant (by omega : 1 ≤ d) hs0
    (by linarith : s + 1 < d) hb hζ hΨ j t ht'
  have havg (j) := angular_mean (d := d) (by omega) hq hs0 (by linarith)
    (hreg j t ht').1.continuous.measurable (hi j) (hm j) (V := V)
    (fun y hy => ((hf j).1 y hy).2) (x i).1
  unfold quadErr Dv b J bias refAcc centeredKernel compField
  simp_rw [havg,(hkr _ (hxK i)).1,one_smul,sub_neg_eq_add]
  let Jr := fun j : Fin N =>
    (Fintype.card (GridIdx (side β N q j)) : ℝ)⁻¹ • ∑ α : GridIdx (side β N q j),
      rieszForce s ((x i).1 - planeRotation q hq (gridAngle α) (x j).1)
  refine difference_bound hn0 i _ _ (gridWeight (count β q N) (side β N q)) Jr
    (fun j => angAvgForce s q hq (x i).1 (x j).1)
    (fun j => ∫ y, rieszForce s ((x i).1 - y.1) ∂densMeas (compDens f₀ Ψ j t))
    (ThClassFb.gridWeight_nonneg _ _) hw ?_ (by positivity) ?_
  · simp only [Jr,accR,Finset.notMem_empty,not_false_eq_true,and_self,ite_true]

  · intro j hij
    exact hN _ (hxK i) _ (hxK j) (hkr _ (hxK i)).2 (hkr _ (hxK j)).2
      (hx.2.2.1 i j hij) j

end KineticRiesz.Pro.EqualGrid
