module
public import KineticRiesz.Ext.KRLaw.Cap
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round

open MeasureTheory ProbabilityTheory Set Filter Topology
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d n : ℕ}


variable {s a b c η V R u lam C : ℝ} {δ : FailData d} {E : ℕ → ℕ → ℝ}

theorem Powers.evt_at (H : Powers d s a b c η) (hδ : IsFailData d s δ)
    (hu : 0 < u) (hV : 0 < V) (hR : 0 < R)
    (hE : ∀ j, ∀ᶠ N in atTop, 0 ≤ E j N)
    (hz : ∀ j, Tendsto (E j) atTop (𝓝 0))
    (he : ∀ j, Tendsto (fun N => stepH a N * E j N / sepB c N) atTop (𝓝 0))
    {p : ℝ≥0∞} (hp : p < 1) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      CanInsert (params δ j) (stepH a (2*n)) (sepB c (2*n)) V
        (screen δ j a b u (E j) R (2*n)) n p := by
  obtain ⟨M,hM,hx,hv⟩ := both_le H.hd hδ
  filter_upwards [(core_mass H.hd hδ).eventually (lt_mem_nhds hp)] with j hj
  obtain ⟨h1,h2⟩ := H.grid_zero hR.le hu (hE j) (hz j) (he j)
  have ht := ((tendsto_const_nhds (x := p)).add (H.pairRisk_zero M V)).add ((econ M h1 h2).comp double_inf)
  rw [add_zero,add_zero] at ht
  have := params_prob H.hd hδ j
  filter_upwards [ht.eventually (gt_mem_nhds (show p < params δ j (core δ j) from hj)),eventually_gt_atTop 0]
    with n hn hnp
  have hh : 0 < stepH a (2*n) := by unfold stepH; positivity
  have hB : 0 < sepB c (2*n) := by unfold sepB; positivity
  apply canInsert_of (compat_le (le_trans (by decide : 1 ≤ 2) H.hd) hh.le hB hV hM (hx j _))
  let K := ENNReal.ofReal M
  have hg := good_cost (hx j (stepH a (2*n))) (hv j) (Dx := Dx b u (2*n)) (Dv := Dv a b u (2*n))
    (rX := stepH a (2*n) * E j (2*n)) (rV := E j (2*n)) (R := R)
  exact le_of_not_gt fun h => (not_lt_of_ge (hg.trans (add_le_add h.le le_rfl))) hn

end KineticRiesz.Pro.Round

