module
public import KineticRiesz.Ext.KRLaw.Near
public import KineticRiesz.Ext.KRLaw.Mix
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round

open MeasureTheory ProbabilityTheory Set Filter Topology
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d n : ℕ}

open Metric KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.FailEnt
open scoped NNReal
variable {s : ℝ} {δ : FailData d} {j k : ℕ}

open KRCycles Recovery
variable {lam a b c u V W η R r K U : ℝ} {E : ℕ → ℕ → ℝ}
    {X : ℕ → (n : ℕ) → Tuple d n → Config d (2*n)}
    {σ : ℕ → ℝ}
    {Q Q' : Tuple d n} {o : Bool}

open KineticRiesz.Impl.LaneG.Perturb

theorem good_of_precise (T : Setup δ s lam a b c η u E V W R r K U X)
    (hz : Tendsto σ atTop (𝓝 0))
    (hx : ∀ᶠ j in atTop, ∀ o, ∀ t : ℝ, 0 < t → ∀ᶠ n in atTop,
      Precise s lam a W (σ (2*n)) t o (X j n) (event δ j a b c u (E j) V W n)) :
    GoodDom (failF δ s) (fun j n => mixed δ s lam (stepH a (2*n)) j
      (event δ j a b c u (E j) V W n) (X j n)) := by
  apply avg T.hD
  intro m hm k ε₀ ε₁ hε₀ hε₁
  obtain ⟨p,hp,hp'⟩ := p_exists k hε₀
  have hs := And.intro T.H.hs T.H.hsd
  have hd := T.H.hd
  have hh0 : Tendsto (fun N => stepH a N) atTop (𝓝 0) := tendsto_nat_rpow_neg (neg_neg_of_pos T.H.ha)
  have ht : Tendsto (fun N => stepH a N * σ N + 2 * stepH a N * W) atTop (𝓝 0) := by
    simpa using (hh0.mul hz).add ((hh0.const_mul 2).mul_const W)
  filter_upwards [T.hm,hx,T.H.evt_at T.hD T.hu T.hV T.hW T.hE T.hz T.he hp] with j hm' hx' hj
  obtain ⟨r₀,τ,hr₀,hτ,hb⟩ := selected_bound hd T.hD hm j k hε₁
  have he := ((ht.comp double_inf).eventually (gt_mem_nhds hr₀))
  have he' := ((hz.comp double_inf).eventually (gt_mem_nhds hr₀))
  filter_upwards [hm',hj,hx' false τ hτ,hx' true τ hτ,he,he',eventually_gt_atTop 0]
    with n hmZ hi hf ht h1 h2 hn g hg B hB
  have hh : 0 < stepH a (2*n) := by unfold stepH; positivity
  have hA : MeasurableSet (event δ j a b c u (E j) V W n) := event_meas hd T.hD j n
  have hG : MeasurableSet (screen δ j a b u (E j) W (2*n)) := good_meas hd T.hD _ _ _ _ _ _ _
  have hshift : ∀ q ∈ event δ j a b c u (E j) V W n, ∀ i, |(q i).2.2| ≤ 1/4 :=
    fun q hq i => shift_of_core (hq.1 i).1
  have hqs : ∀ᵐ q ∂((iid δ j n)[|event δ j a b c u (E j) V W n]),
      q ∈ event δ j a b c u (E j) V W n := ae_cond_mem hA
  rw [picked_eq hs T.hlam a j _ hmZ]
  refine (mul_le_mul_left hp' _).trans (picked_mix g B ?_ ?_)
  · exact hb hh hG hi hA hqs (precise_section hs T.hlam hmZ hshift hh h1 h2 hτ hf) g hg hB
  exact hb hh hG hi hA hqs (precise_section hs T.hlam hmZ hshift hh h1 h2 hτ ht) g hg hB

end KineticRiesz.Pro.Round
