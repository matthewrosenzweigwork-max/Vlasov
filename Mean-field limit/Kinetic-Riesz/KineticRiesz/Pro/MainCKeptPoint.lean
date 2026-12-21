module
public import KineticRiesz.Pro.MainCIntegrated
public import KineticRiesz.Pro.MainCEqualActual
public import KineticRiesz.Pro.MainCCanonClipping

/-! Lower ranges. Keep the raw partner projection defect in dimension
two. Subtracting its mean too early would lose the scalar cancellation. -/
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





theorem principal_identity (μ : Measure (Phase d)) (x y : Phase d → Phase d → ℝ)
    (z : Config d N) (a b c v : ℝ)
    (h : a - Equal.scalar N μ x - b = c - Equal.sameDev μ x z - v) :
    a - Equal.scalar N μ (x-y) - b =
      c - Equal.sameDev μ (x-y) z - (v + ((N:ℝ)-1)⁻¹ * ustat y z) := by
  have he : ustat (x-y) z = ustat x z - ustat y z := by
    simp only [ustat,Pi.sub_apply,Finset.sum_sub_distrib,mul_sub]
  unfold Equal.scalar Equal.sameDev at *
  rw [he]
  linear_combination h

theorem material_add_ae (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {U V : ℝ × Config d N → ℝ}
    (hU : LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) U)
    (hV : LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) V) :
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), ∀ᵐ z ∂prodLaw (f t) N,
      material K (U+V) t z = material K U t z + material K V t z := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_diff_time hU,ae_diff_time hV] with t ht hu hv
  have hp := isProbDensity_of_continuous (hsol.regular t ht).1.continuous (hsol.nonneg t ht)
    (isProbabilityMeasure_densMeas_sol hf₀ hsol ht)
  rw [prodLaw_eq_withDensity hp,ae_iff]
  apply withDensity_absolutelyContinuous
  rw [← ae_iff]
  filter_upwards [hu,hv] with z h₁ h₂
  unfold material
  rw [(h₁.hasFDerivAt.add h₂.hasFDerivAt).fderiv]
  rfl

theorem kept_bound_point (K : Pos d → Pos d) (D₀ D₁ : Finset ℕ) (hsub : D₀ ⊆ D₁)
    (l : ℕ → ℝ) (P Y : ℕ → ℝ × Config d N → ℝ) (V : ℕ → ℝ → Config d N → ℝ)
    (A E G J : ℕ → ℝ) (t : ℝ) (z : Config d N)
    (hid : ∀ n ∈ D₁, V n t z - material K (P n) t z =
      A n - E n - (G n + J n))
    (hadd : ∀ n ∈ D₁ \ D₀, material K (P n + Y n) t z =
      material K (P n) t z + material K (Y n) t z) :
    let S := fun n => if n ∈ D₀ then P n else P n + Y n
    keptCost K D₁ l S V t z ≤
      (∑ n ∈ D₁, ‖E n‖ₑ) +
      ((∑ n ∈ D₀, ‖G n‖ₑ) +
      ((∑ n ∈ D₀, clipLoss (l n) (V n t z) (P n (t,z))) +
      (((∑ n ∈ D₁, ‖J n‖ₑ) + ∑ n ∈ D₁ \ D₀,
        (‖G n + material K (Y n) t z‖ₑ + clipLoss (l n) (V n t z) (S n (t,z)))) +
      (∑ n ∈ D₁, ‖A n‖ₑ)))) := by
  intro S
  have h (n : ℕ) : ENNReal.ofReal (|V n t z - material K (S n) t z| +
        if l n < |S n (t,z)| then |V n t z| else 0) ≤
      ‖V n t z - material K (S n) t z‖ₑ + clipLoss (l n) (V n t z) (S n (t,z)) := by
    rw [Real.enorm_eq_ofReal_abs]
    unfold clipLoss
    split <;> simp only [Real.enorm_eq_ofReal_abs,add_zero] <;>
      first | exact ENNReal.ofReal_add_le | exact le_rfl
  let C := fun n => ‖E n‖ₑ + (‖J n‖ₑ + ‖A n‖ₑ)
  have hn (x y z a : ℝ) : ‖x - y - (z + a)‖ₑ ≤ ‖y‖ₑ + (‖a‖ₑ + ‖x‖ₑ) + ‖z‖ₑ := by
    rw [show x-y-(z+a) = (x-y-a)-z by ring]
    have h₁ : ‖x-y‖ₑ ≤ ‖x‖ₑ + ‖y‖ₑ := enorm_sub_le
    have h₂ : ‖x-y-a‖ₑ ≤ ‖x-y‖ₑ + ‖a‖ₑ := enorm_sub_le
    refine le_trans enorm_sub_le (add_le_add ?_ le_rfl)
    exact (h₂.trans (add_le_add h₁ le_rfl)).trans_eq (by ac_rfl)
  let F := fun n => ‖G n‖ₑ + clipLoss (l n) (V n t z) (P n (t,z))
  let B := fun n => ‖G n + material K (Y n) t z‖ₑ + clipLoss (l n) (V n t z) (S n (t,z))
  refine le_trans (b := (∑ n ∈ D₁, C n) + ((∑ n ∈ D₁ \ D₀, B n) + (∑ n ∈ D₀, F n))) ?_ ?_
  · unfold keptCost
    rw [← Finset.sum_sdiff hsub,← Finset.sum_sdiff hsub,add_add_add_comm,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine add_le_add (Finset.sum_le_sum fun n hn' => (h n).trans ?_)
      (Finset.sum_le_sum fun n hn' => (h n).trans ?_)
    · dsimp only [B]
      rw [← add_assoc]
      refine add_le_add ?_ le_rfl
      have he : S n = P n + Y n := ite_eq_right (Finset.mem_sdiff.mp hn').2
      rw [he,hadd n hn',← sub_sub,hid n (Finset.mem_sdiff.mp hn').1,
        show A n-E n-(G n+J n)-material K (Y n) t z =
          A n-E n-(G n+material K (Y n) t z + J n) by ring]
      exact hn _ _ _ _
    · dsimp only [F]
      rw [show S n = P n from ite_eq_left hn',hid n (hsub hn'),← add_assoc]
      exact add_le_add (hn _ _ _ _) le_rfl
  · simp only [C,F,B,Finset.sum_add_distrib]
    exact le_of_eq (by ac_rfl)

#print axioms kept_bound_point
end KineticRiesz.Pro.MainC
