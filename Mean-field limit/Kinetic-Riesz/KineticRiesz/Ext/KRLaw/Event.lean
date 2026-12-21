module
public import KineticRiesz.Ext.KRLaw.GridZero
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round

open MeasureTheory ProbabilityTheory Set Filter Topology
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d n : ℕ}


@[expose] def screen (δ : FailData d) (j : ℕ) (a b u : ℝ) (E : ℕ → ℝ) (R : ℝ) (N : ℕ) :
    Set (Param d) := good δ j (stepH a N) (Dx b u N) (Dv a b u N) (stepH a N * E N) (E N) R

@[expose] def event (δ : FailData d) (j : ℕ) (a b c u : ℝ) (E : ℕ → ℝ) (V R : ℝ) (n : ℕ) :
    Set (Fin n → Param d) :=
  {ω | admitR (stepH a (2*n)) (sepB c (2*n)) V (screen δ j a b u E R (2*n)) ω}

variable {s a b c η V R u lam C : ℝ} {δ : FailData d} {E : ℕ → ℝ}

theorem event_meas (hd : 2 ≤ d) (hδ : IsFailData d s δ) (j n : ℕ) :
    MeasurableSet (event δ j a b c u E V R n) :=
  admit_meas _ _ _ (good_meas hd hδ _ _ _ _ _ _ _)

theorem econ (M : ℝ) {X Y : ℕ → ℝ≥0∞}
    (hx : Tendsto X atTop (𝓝 0)) (hy : Tendsto Y atTop (𝓝 0)) :
    Tendsto (fun N => 2 * (2 * (ENNReal.ofReal M * X N + ENNReal.ofReal M * Y N))) atTop (𝓝 0) := by
  have ht := (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) hx (Or.inr ENNReal.ofReal_ne_top)).add
    (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) hy (Or.inr ENNReal.ofReal_ne_top))
  have hg := ENNReal.Tendsto.const_mul (a := 2) ht (Or.inr (by simp))
  simpa using ENNReal.Tendsto.const_mul (a := 2) hg (Or.inr (by simp))

theorem Powers.evt (H : Powers d s a b c η) (hδ : IsFailData d s δ)
    (hu : 0 < u) (hV : 0 < V) (hR : 0 < R)
    (hE : ∀ᶠ N in atTop, 0 ≤ E N)
    (hz : Tendsto E atTop (𝓝 0))
    (he : Tendsto (fun N => stepH a N * E N / sepB c N) atTop (𝓝 0))
    {p : ℝ≥0∞} (hp : p < 1) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      CanInsert (params δ j) (stepH a (2*n)) (sepB c (2*n)) V
        (screen δ j a b u E R (2*n)) n p := by
  obtain ⟨M,hM,hx,hv⟩ := both_le H.hd hδ
  obtain ⟨h1,h2⟩ := H.grid_zero hR.le hu hE hz he
  have ht := ((tendsto_const_nhds (x := p)).add (H.pairRisk_zero M V)).add ((econ M h1 h2).comp double_inf)
  rw [add_zero,add_zero] at ht
  filter_upwards [(core_mass H.hd hδ).eventually (lt_mem_nhds hp)] with j hj
  have := params_prob H.hd hδ j
  filter_upwards [ht.eventually (gt_mem_nhds (show p < params δ j (core δ j) from hj)),eventually_gt_atTop 0]
    with n hn hnp
  have hh : 0 < stepH a (2*n) := by unfold stepH; positivity
  have hB : 0 < sepB c (2*n) := by unfold sepB; positivity
  apply canInsert_of (compat_le (le_trans (by decide : 1 ≤ 2) H.hd) hh.le hB hV hM (hx j _))
  let K := ENNReal.ofReal M
  have hg := good_cost (hx j (stepH a (2*n))) (hv j) (Dx := Dx b u (2*n)) (Dv := Dv a b u (2*n))
    (rX := stepH a (2*n) * E (2*n)) (rV := E (2*n)) (R := R)
  exact le_of_not_gt fun h => (not_lt_of_ge (hg.trans (add_le_add h.le le_rfl))) hn

end KineticRiesz.Pro.Round
