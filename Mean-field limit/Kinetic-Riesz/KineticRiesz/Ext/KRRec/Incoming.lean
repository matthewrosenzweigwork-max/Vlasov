module
public import KineticRiesz.Ext.KRRec.Split
set_option autoImplicit false
public section
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Recovery
variable {d N : ℕ}

open KineticRiesz.Impl.LaneG.Perturb KineticRiesz.LaneG
variable {s h ℓ c S δ lam : ℝ} {n : ℕ}

open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open ProbabilityTheory
variable {D : FailData d} {j K : ℕ} {Z : (Fin n → Unshifted d) → Config d (2*n)}
   {A : Set (Fin n → Param d)} {X : (Fin n → Param d) → Config d (2*n)} {B : ℝ}

@[expose] def Good (s lam ℓ h c S : ℝ) (Z : (Fin n → Unshifted d) → Config d (2*n))
    (X : (Fin n → Param d) → Config d (2*n)) (w : Fin n → Param d) :=
  ∃ x : ℝ → Config d (2*n), IsCFSolutionIcc (odeField s lam) (-h) h (X w) x ∧
    Track s lam ℓ h c S (offset h w) x ∧ frozen (offset h w) x = Z (basePart ∘ w)

lemma incoming (hd : 2 ≤ d) (hD : IsFailData d s D) (sys : System s lam ℓ h c S n K)
    (hB : 0 ≤ B) (hz : ∀ U, MeasurableSet U → bases D j n (Z ⁻¹' U) ≤ ENNReal.ofReal B * volume U)
    (hA : MeasurableSet A) (hA' : ENNReal.ofReal (Real.exp (-((2*n:ℕ):ℝ))) ≤ iid D j n A)
    (hm : Measurable X) (hx : ∀ᵐ w ∂iid D j n, w ∈ A → Good s lam ℓ h c S Z X w)
    {Φ : Config d (2*n) → Config d (2*n)} (hΦ : Measurable Φ)
    (he : ∀ W x, IsCFSolutionIcc (odeField s lam) (-h) h W x → Φ W = x (-h)) :
    ((iid D j n)[|A]).map (Φ ∘ X) ≤
      ENNReal.ofReal (Real.exp ((2*n:ℕ):ℝ) * (cost d (2*n) K ℓ * B)) • volume := by
  have hpos := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le hA'
  have := params_prob hd hD j
  have : IsProbabilityMeasure (iid D j n) := by unfold iid; infer_instance
  have := cond_isProbabilityMeasure hpos.ne'
  have := (Measure.isProbabilityMeasure_map_iff (μ := (iid D j n)[|A])
    (hΦ.comp hm).aemeasurable).mpr inferInstance
  apply measure_le_of_ball_le _ _ ENNReal.ofReal_ne_top
  intro x r hr

  let W := {w | ¬(w ∈ A → Good s lam ℓ h c S Z X w)}
  let T := toMeasurable (iid D j n) W
  have hT : iid D j n T = 0 := by
    rw [show T = toMeasurable (iid D j n) W from rfl, measure_toMeasurable]
    exact ae_iff.mp hx
  have he' : ∀ w ∈ A ∩ Tᶜ, ∃ y : ℝ → Config d (2*n),
      Track s lam ℓ h c S (offset h w) y ∧ frozen (offset h w) y = Z (basePart ∘ w) ∧
        (Φ ∘ X) w = y (-h) := by
    intro w hw
    have hg : Good s lam ℓ h c S Z X w := by
      by_contra hn
      exact hw.2 (subset_toMeasurable _ W (show w ∈ W from fun e => hn (e hw.1)))
    obtain ⟨y, hy, ha, hb⟩ := hg
    exact ⟨y,ha,hb,he _ y hy⟩
  have hb := section_le hd hD sys hB hz
    (hA.inter (measurableSet_toMeasurable _ W).compl) _ (hΦ.comp hm) he' x hr
  have hi := ENNReal.inv_le_inv.mpr hA'
  rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _), inv_inv] at hi
  rw [Measure.map_apply (hΦ.comp hm) measurableSet_ball, ProbabilityTheory.cond, Measure.smul_apply,
    smul_eq_mul,Measure.restrict_apply ((hΦ.comp hm) measurableSet_ball),
    ENNReal.ofReal_mul (Real.exp_pos _).le,mul_assoc]
  rw [← inter_assoc, measure_inter_conull (show iid D j n Tᶜᶜ = 0 by rwa [compl_compl])] at hb
  exact mul_le_mul' hi hb

end KineticRiesz.Pro.Round.Recovery



