module
public import KineticRiesz.Pro.MainCKeptTime

/-! Changes on null time slices for the equal-label scalar, and combination
of the lower-range bounds in the required order. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}


open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneB.LemStats




theorem retained_ae {D₀ D₁ : Finset ℕ} (hsub : D₀ ⊆ D₁) (l : ℕ → ℝ)
    (P S : ℕ → ℝ × Config d N → ℝ) (W : ℕ → ℝ → Phase d → Phase d → ℝ)
    {μ η : ℕ → ℝ → ℝ}
    (h : ∀ n ∈ D₁, ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), μ n t = η n t) :
    let V := scaleForce (N := N) K χ f W
    let cost := fun U : ℝ → Config d N → ℝ≥0∞ =>
      ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z, U t z ∂prodLaw (f t) N
    let first := fun u t z => ∑ n ∈ D₀, clipLoss (l n) (V u n t z) (P n (t,z))
    cost (keptCost K D₁ l S (V μ)) = cost (keptCost K D₁ l S (V η)) ∧
      cost (first μ) = cost (first η) := by
  intro V cost first
  have he : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), ∀ n ∈ D₁, V μ n t = V η n t := by
    filter_upwards [(Filter.eventually_all_finset D₁).2 h] with t ht
    intro n hn
    funext z
    simp only [V,scaleForce,ht n hn]
  constructor
  · apply lintegral_congr_ae
    filter_upwards [he] with t ht
    refine lintegral_congr_ae (Eventually.of_forall (fun z => Finset.sum_congr rfl (fun n hn => ?_)))
    rw [ht n hn]
  · apply lintegral_congr_ae
    filter_upwards [he] with t ht
    refine lintegral_congr_ae (Eventually.of_forall (fun z => Finset.sum_congr rfl (fun n hn => ?_)))
    rw [ht n (hsub hn)]

theorem combine_costs {A E G B R C : ℕ → ℝ≥0∞} {L : ℝ≥0∞}
    (hA : Tendsto A atTop (𝓝 0)) (hE : Tendsto E atTop (𝓝 0)) (hG : Tendsto G atTop (𝓝 0))
    (hB : limsup B atTop ≤ L)
    (hC : ∀ N, C N ≤ E N + (G N + (B N + (R N + A N)))) :
    limsup C atTop ≤ L + limsup R atTop := by
  have h := limsup_drop_zero (B := fun N => G N + (B N + (R N + A N)))
    hE (Eventually.of_forall hC)
  have hg := limsup_drop_zero (C := fun N => G N + (B N + (R N + A N)))
    (B := fun N => B N + (R N + A N)) hG (Eventually.of_forall fun _ => le_rfl)
  have hb := limsup_add_enn (W := fun N => B N + (R N + A N))
    (U := B) (V := fun N => R N + A N) (Eventually.of_forall fun _ => le_rfl)
  have ha := limsup_add_enn (W := fun N => R N + A N)
    (U := R) (V := A) (Eventually.of_forall fun _ => le_rfl)
  rw [hA.limsup_eq,add_zero] at ha
  exact h.trans (hg.trans (hb.trans (add_le_add hB ha)))

#print axioms retained_ae
#print axioms combine_costs
end KineticRiesz.Pro.MainC
