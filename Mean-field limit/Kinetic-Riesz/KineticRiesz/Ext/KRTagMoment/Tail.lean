module
public import KineticRiesz.Ext.KRTagMoment.FromPairs
public import KineticRiesz.Ext.KRTagged.Material
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct

theorem tag_tail {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf : IsLengthAdmissible w f₀) {T : ℝ≥0} (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ)
    {Kl : ℕ → Pos d → Pos d} (hKl : IsSmoothTruncation K χ Kl)
    (k : ℕ) {M : ℕ} (tν : Fin M → ℝ) :
    Tail (fun n => prodLaw f₀ (k+n))
      (fun n Z (i : Fin k) => JN K K f T tν Z (Fin.castAdd n i))
      (fun l n Z (i : Fin k) => JN K (Kl l) f T tν Z (Fin.castAdd n i)) := by
  refine tail_of_pairs hd hK2 hs hKb hr hw hf hT0 hT hsol hZ hχ hKl k tν ?_
  intro β N hN i Z hsurv l j hij
  obtain ⟨ha,hd',hu,he⟩ := material_pair hd hK2 hs hKb hr hw hf hT hsol hZ hχ
    (by positivity : 0 < (1/2:ℝ)^l) (by positivity : 0 < ((1/2:ℝ)^l)^β)
    N hN i j hij Z hsurv
  exact ⟨hu,ha,hd',he⟩

#print axioms tag_tail
#check tag_tail
end KineticRiesz.Pro.Tagged
