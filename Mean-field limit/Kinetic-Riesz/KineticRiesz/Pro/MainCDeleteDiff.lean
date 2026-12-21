module
public import KineticRiesz.Pro.MainCDeleteHit
public import KineticRiesz.Pro.MainCDeleteTag

/-! Weighted deletion at a fixed scale. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneM.Grad KineticRiesz.Impl.LaneB.Vacuum

open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.LemPairAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ α r b h t u s CK Ca e : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

variable {P : Measure (Config d N)} [SFinite P]
    {σ : Tag N → Config d N → ℝ}
    {I : Tag N → ℝ → Config d N → ℝ≥0∞} {u₀ : ℝ}
    {A B : ℝ} {D : ℝ≥0∞}

def hitCost (N d : ℕ) (A B r h : ℝ) (D W : ℝ≥0∞) :=
  4 * (N:ℝ≥0∞) * (W * singleCost d A r h D) + 2 * (W * doubleCost d B r h D)

theorem deleted_ordered (hd : 2 ≤ d) (hr : 0 < r) (hB : 0 ≤ B) (ht : u₀ ≤ t)
    (hc : ContactEstimate P σ I d u₀ t A B r D)
    {b : Phase d → Phase d → ℝ} (hb : Measurable (Function.uncurry b))
    {V : Config d N → Fin N → Fin N → ℝ}
    (hm : ∀ i j, Measurable (fun Z => V Z i j))
    {L R : ℝ≥0∞} (hL : L ≠ ⊤) (hR : R ≠ ⊤)
    (hw : ∀ (p : Tag N) Z, tagW b p Z ≤ L * (ENNReal.ofReal (σ p Z) * I p t Z))
    (hv : ∀ (q : Tag N), q.1 ≠ q.2 → ∀ Z, ‖V Z q.1 q.2‖ₑ ≤
       R * ∫⁻ u in Ioc u₀ t, ENNReal.ofReal (σ q Z) * I q u Z)
    (p : Tag N) (hp : p.1 ≠ p.2) :
    ∫⁻ Z, tagW b p Z * ‖orderedField V Finset.univ Z - orderedField V (afterTag p) Z‖ₑ ∂P ≤
      hitCost N d A B r (t-u₀) D (L*R) := by
  have key (q : Tag N) (hq : q ∈ contacts p) :
      ∫⁻ Z, tagW b p Z * ‖V Z q.1 q.2‖ₑ ∂P ≤ (L*R) * ∫⁻ Z,
        (ENNReal.ofReal (σ p Z)*I p t Z) *
        (∫⁻ u in Ioc u₀ t, ENNReal.ofReal (σ q Z)*I q u Z) ∂P := by
    rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hL hR)]
    refine lintegral_mono fun Z => ?_
    rw [mul_mul_mul_comm L R]
    exact mul_le_mul' (hw p Z) (hv q (contacts_spec hq).1 Z)
  refine weighted_difference P p (tagW_meas hb _) V hm ?_ ?_
  · intro q hq he he'
    exact (key q hq).trans (mul_le_mul_right
      (integrated_single hc ht p q hp (contacts_spec hq).1 (contacts_spec hq).2 he he') _)
  · intro q hq he
    exact (key q hq).trans (mul_le_mul_right
      (integrated_double hc ht p q hp (contacts_spec hq).1 he hd hr hB) _)

#print axioms deleted_ordered

end KineticRiesz.Pro.MainC
