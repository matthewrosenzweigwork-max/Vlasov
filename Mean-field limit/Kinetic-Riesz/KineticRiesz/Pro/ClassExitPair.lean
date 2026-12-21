module

public import KineticRiesz.Pro.ClassExitYoung

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneA.ThClass

variable {d q n : ℕ} {hq : 2*q ≤ d}

def pairExit (hq : 2*q ≤ d) (Pairs : Finset (Fin n × Fin n)) (Y : ℝ → (Fin n → Phase d) → (Fin n → Phase d))
    (σ : (Fin n → Phase d) → ℝ) (T L ρ : ℝ) : Set (Fin n → Phase d) :=
  {z | (∃ p ∈ Pairs, gridDist q hq (z p.1).1 (z p.2).1 ≤ ρ) ∨
    (0 < σ z ∧ σ z ≤ T ∧ ∃ p ∈ Pairs, gridDist q hq (Y (σ z) z p.1).1 (Y (σ z) z p.2).1 ≤ ρ ∧
      ∀ a ∈ Icc 0 (σ z), ∀ b ∈ Icc 0 (σ z),
        |gridDist q hq (Y a z p.1).1 (Y a z p.2).1 - gridDist q hq (Y b z p.1).1 (Y b z p.2).1| ≤
          L * |a - b|)}

/-- Restrict TC-10 to the comparison interval. Outside it, keep a fixed
product density and take the identity map with no survivors after T. -/
theorem pair_exit_interval (hq : 2*q ≤ d)
    (f : ℝ → Fin n → Phase d → ℝ) (Y : ℝ → (Fin n → Phase d) → (Fin n → Phase d))
    (σ : (Fin n → Phase d) → ℝ) {T L M R Rr l a u Cp γ : ℝ}
    (hn : 1 ≤ (n : ℝ)) (hT : 0 ≤ T) (hl : 0 ≤ l) (hL : 0 < L)
    (hM : 0 ≤ M) (hRr : 0 ≤ Rr)
    (hfm : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, Measurable (f t i))
    (hprob : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, IsProbabilityMeasure (densMeas (f t i)))
    (hfM : ∀ t ∈ Icc (0 : ℝ) T, ∀ i z, f t i z ≤ M)
    (hfR : ∀ t ∈ Icc (0 : ℝ) T, ∀ i z, f t i z ≠ 0 → ‖z.2‖ ≤ R)
    (hrad : ∀ t ∈ Icc (0 : ℝ) T, ∀ i z, f t i z ≠ 0 → ∀ k, planeRadius q hq k z.1 ≤ Rr)
    (hY : ∀ t ∈ Icc (0 : ℝ) T,
       AEMeasurable (Y t) ((Measure.pi fun j => densMeas (f 0 j)).restrict {z | t < σ z}))
    (hlaw : ∀ t ∈ Icc (0 : ℝ) T,
      ((Measure.pi fun j => densMeas (f 0 j)).restrict {z | t < σ z}).map (Y t) ≤
        ENNReal.ofReal ((n : ℝ) ^ (3*l)) • Measure.pi fun j => densMeas (f t j))
    (Pairs : Finset (Fin n × Fin n)) (hPairs : ∀ p ∈ Pairs, p.1 ≠ p.2)
    (ha : 0 ≤ a) (hr : 2 * (n : ℝ) ^ (-a) ≤ 1)
    (hCp : 0 ≤ Cp) (hcard : (Pairs.card : ℝ) ≤ Cp * (n : ℝ)^u)
    (hγ : 3*l + u - a * (((d-q : ℕ) : ℝ)-1) ≤ -γ) :
    Measure.pi (fun j => densMeas (f 0 j)) (pairExit hq Pairs Y σ T L ((n : ℝ) ^ (-a))) ≤
      ENNReal.ofReal (Cp * sbConst d q M Rr R * (1 + (T*L + 1) * 2 ^ (d-q)) * (n : ℝ) ^ (-γ)) := by
  classical
  let cl := fun t : ℝ => if t ∈ Icc 0 T then t else 0
  have hcl (t) : cl t ∈ Icc 0 T := by unfold cl; split; assumption; exact ⟨le_rfl, hT⟩
  let f' := fun t => f (cl t)
  let σ' := fun z => min (σ z) T
  let Y' := fun t => if t ∈ Icc 0 T then Y t else id
  let ν := fun t => Measure.pi (fun j => densMeas (f t j))
  have hf0 : f' 0 = f 0 := by simp [f',cl]
  have hsub (t : ℝ) : {z | t < σ' z} ⊆ {z | t < σ z} := by
    intro z hz
    exact (lt_min_iff.mp (show t < min (σ z) T from hz)).1
  have hm : ∀ t, AEMeasurable (Y' t) ((ν 0).restrict {z | t < σ' z}) := by
    intro t
    by_cases ht : t ∈ Icc (0 : ℝ) T
    · rw [show Y' t = Y t from ite_eq_left ht]
      exact (hY t ht).mono_measure (Measure.restrict_mono (hsub t) le_rfl)
    · rw [show Y' t = id from ite_eq_right ht]
      exact aemeasurable_id
  have hl' : ∀ t : ℝ, 0 ≤ t →
      ((ν 0).restrict {z | t < σ' z}).map (Y' t) ≤ ENNReal.ofReal ((n : ℝ)^(3*l)) • ν (cl t) := by
    intro t ht0
    by_cases ht : t ≤ T
    · have hu : t ∈ Icc 0 T := ⟨ht0, ht⟩
      rw [show Y' t = Y t from ite_eq_left hu, show cl t = t from ite_eq_left hu]
      refine le_trans ?_ (hlaw t hu)
      exact Measure.map_mono_of_aemeasurable (Measure.restrict_mono
        (hsub t) le_rfl) (hY t hu)
    · have he : {z | t < σ' z} = ∅ := eq_empty_of_forall_notMem fun z hz => ht (lt_min_iff.mp hz).2.le
      rw [he, Measure.restrict_empty, Measure.map_zero]
      exact bot_le
  have hK0 := sbConst_nonneg d q Rr R hM hRr
  have he := exit_prob_le_pi hq f' (fun t => hfm _ (hcl t)) (fun t => hprob _ (hcl t))
    hM hRr (fun t => hfM _ (hcl t)) (fun t => hfR _ (hcl t)) (fun t => hrad _ (hcl t))
    Pairs hPairs Y' σ' (by rw [hf0]; exact hm) _ (by rw [hf0]; exact hl')
    (pairExit hq Pairs Y σ T L ((n : ℝ) ^ (-a))) (T := T)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hn) _) hr hL
  rw [hf0] at he
  refine (he ?_).trans ((exit_prob_pow_le hn ha hl hT hL.le hK0 (d-q) Pairs.card hcard).trans ?_)
  · intro z hz
    rcases hz with h0 | ⟨h0, ht, p, hp, hD, hLip⟩
    · exact Or.inl h0
    have hs : σ' z = σ z := min_eq_left ht
    have hyt : ∀ t ∈ Icc (0 : ℝ) (σ z), Y' t = Y t := fun _ hu => ite_eq_left ⟨hu.1, hu.2.trans ht⟩
    rw [hs, hyt _ ⟨h0.le,le_rfl⟩]
    exact Or.inr ⟨h0, ht, p, hp, hD, fun a ha b hb => by rw [hyt _ ha, hyt _ hb]; exact hLip a ha b hb⟩
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn hγ) (by positivity))

end KineticRiesz.Pro.Class
