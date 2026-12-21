module
public import KineticRiesz.Ext.KRTight.FarVec
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
namespace KineticRiesz.Pro.Tagged

/-- The diagonal hypothesis forces the nested eventual quantifiers. No monotonicity
in either parameter is required. -/
theorem diagonal_eventually {p : ℕ → ℕ → Prop}
    (h : ∀ a : ℕ → ℕ, Tendsto a atTop atTop → ∀ᶠ n in atTop, p (a n) n) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, p j n := by
  classical
  by_contra hbad
  simp only [eventually_atTop] at hbad
  push Not at hbad
  have hx (r : ℕ) : ∃ j n, r ≤ j ∧ r ≤ n ∧ ¬ p j n := by
    obtain ⟨j,hj,hj'⟩ := hbad r
    obtain ⟨n,hn,hn'⟩ := hj' r
    exact ⟨j,n,hj,hn,hn'⟩
  choose j m hj hm hfail using hx
  let a (n : ℕ) := if h : ∃ r, m r = n then j h.choose else n
  have ha : Tendsto a atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b,eventually_gt_atTop ((Finset.range b).sup m)] with n hn hn'
    unfold a
    split
    · rename_i he
      refine le_trans ?_ (hj _)
      by_contra! hlt
      have hl := Finset.le_sup (f := m) (Finset.mem_range.mpr hlt)
      rw [he.choose_spec] at hl
      exact hn'.not_ge hl
    · exact hn
  obtain ⟨r,hr⟩ := eventually_atTop.mp (h a ha)
  have he : ∃ b, m b = m r := ⟨r,rfl⟩
  have hh := hr (m r) (hm r)
  rw [show a (m r) = j he.choose from dite_eq_left he] at hh
  exact hfail he.choose (by rwa [he.choose_spec])

theorem tail_of_convergence {k : ℕ} {S : ℕ → Type} [∀ n, MeasurableSpace (S n)]
    {E : Type} [MetricSpace E]
    (Q : (n : ℕ) → Measure (S n)) (A : (n : ℕ) → S n → Fin k → E)
    (B : ℕ → (n : ℕ) → S n → Fin k → E)
    (h : ∀ a : ℕ → ℕ, Tendsto a atTop atTop → ∀ i, ∀ ε > (0:ℝ),
      Tendsto (fun n => Q n {x | ε ≤ dist (B (a n) n x i) (A n x i)}) atTop (𝓝 0)) :
    Tail Q A B := by
  intro ε he δ hd
  apply diagonal_eventually
  intro a ha
  exact (prob_pi_of_prob Q (fun n => B (a n) n) A (h a ha) ε he).eventually
    (ge_mem_nhds hd)
#print axioms tail_of_convergence
end KineticRiesz.Pro.Tagged
