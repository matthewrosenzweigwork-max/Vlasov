module
public import KineticRiesz.Pro.MainCFineTotal
public import KineticRiesz.Pro.MainCClipShift
public import KineticRiesz.Pro.MainCShiftBounds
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

open KineticRiesz.Impl.LaneE.Criterion

variable {s xs e₂ ε e a c₀ c₁ c₂ κ h₀ p ξ γ : ℝ} {n₀ N₀ : ℕ}

/-- Specialize the *same* field, omission and gradient choices.  At this
point neither the displacement nor the set of deleted labels is varied. -/
theorem third_inputs
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂)
    (hpow : AllPowers d s xs e a c₀ c₁ c₂ κ p ξ γ)
    (hshift : shiftBounds K χ ψ f a₀ T Zf xs e a c₀ c₁ c₂ κ δ h₀ p n₀ N₀) :
    ∃ E G g : ℝ, 0 ≤ E ∧ 0 ≤ G ∧ 0 < g ∧
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ n : ℕ, n₀ ≤ n →
      (N:ℝ)^(-c₂) ≤ (2:ℝ)^(-(n:ℝ)) → (2:ℝ)^(-(n:ℝ)) < (N:ℝ)^(-c₁) →
    ∀ t ∈ Icc (0:ℝ) T,
    let r := (2:ℝ)^(-(n:ℝ))
    let r₀ := (2:ℝ)^(-(n₀:ℝ))
    let M := (N:ℝ)^(-posM d)
    let h := h₀ * r^a
    let b := bb d e κ N r
    costsAt K χ r₀ M δ e r b h f a₀ Zf t p E N ∧
    eLpNorm (Tfine K χ ψ r₀ M δ h (alpha d e) r b h (max (t-h) 0) t f a₀ Zf
      Finset.univ Finset.univ (fun _ => 1)) 2 (prodLaw (f t) N) ≤
        ENNReal.ofReal (G * (N:ℝ)^(-g)) := by
  have hlow {N : ℕ} (hN : 2 ≤ N) (n : ℕ) (hr : (2:ℝ)^(-(n:ℝ)) < (N:ℝ)^(-c₁)) :
      (2:ℝ)^(-(n:ℝ)) < (N:ℝ)^(-c₀) :=
    hr.trans_le (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ N by omega)) (neg_le_neg hpow.hc1))
  by_cases hd35 : 3 ≤ d ∧ d ≤ 5
  · obtain ⟨⟨CD,hD⟩,⟨CG,g,hg,hG⟩,⟨CO,hO⟩⟩ := hshift hd35
    let E := max |CD| |CO|
    have hE : 0 ≤ E := (abs_nonneg _).trans (le_max_left _ _)
    refine ⟨E,|CG|,g,hE,abs_nonneg _,hg,?_⟩
    intro N hN₀ hN n hn h₂ h₁ t ht r r₀ M h b
    have hN1 : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
    have hN0 : 0 < (N:ℝ) := by linarith
    have hr : 0 < r := by unfold r; positivity
    have h₀' := hlow hN n h₁
    have hp := (shift_params_radius hrow hN1 h₂ h₀').2.2
    rw [shiftM_eq_posM hN1 hr h₁] at hp
    constructor
    · intro u hu hut
      have hτ := sub_pos.mpr hut
      constructor
      intro i j hij l m hl hm W
      have ho := hO N hN₀ hN n hn h₂ h₀' _ _ hp t ht u hu (fun _ => hut) i j hij
        (Sum.inr (Sum.inr ())) (by simp) (fun _ => h₁) l m hl hm
      have hd := (hD N hN₀ hN n hn h₂ h₀' _ _ hp t ht u hu (fun _ => hut) i j hij
        (Sum.inr (Sum.inr ())) (by simp) (fun _ => h₁) l m hl hm).2
      simp only [if_neg (not_le.mpr h₁)] at ho hd
      have hmo : CO ≤ E := (le_abs_self _).trans (le_max_right _ _)
      have hmd : CD ≤ E := (le_abs_self _).trans (le_max_left _ _)
      have hM : 0 < M := by unfold M; positivity
      refine ⟨ho.1.trans ?_,ho.2.trans ?_,hd.trans ?_⟩
      · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hmo (pow_nonneg hr.le _)) (by positivity))
      · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hmo (pow_nonneg hr.le _)) (by positivity))
      · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hmd (pow_nonneg hr.le _)) (by positivity))
    · have hg' := (hG N hN₀ hN n hn h₂ h₀' _ _ hp t ht ∅ (by simp) (fun _ => 1)
        measurable_const (by simp)).2 h₁ true 0
      have hg'' := hg'.1.trans (ENNReal.ofReal_le_ofReal (hg'.2.trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))))
      simpa only [if_neg (not_le.mpr h₁),Finset.sdiff_empty,Finset.notMem_empty,
        if_false,if_true] using! hg''
  · refine ⟨0,0,1,le_rfl,le_rfl,one_pos,?_⟩
    intro N _ hN n _ h₂ h₁
    have hN1 : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
    obtain ⟨h3,h5,_⟩ := shift_params_radius hrow hN1 h₂ (hlow hN n h₁)
    exact (hd35 ⟨h3,h5⟩).elim

#print axioms third_inputs
end Fine
end KineticRiesz.Pro.MainC
