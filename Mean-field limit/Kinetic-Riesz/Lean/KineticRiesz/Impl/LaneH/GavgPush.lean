module

public import KineticRiesz.Impl.LaneH.GavgFlow
public import KineticRiesz.Impl.LaneA.LocalFlowLiouville

/-! # Lane H checked helper: lem:gavg chain, node G7 (the packet law is transported by the flow)
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidates, not anchors.
* `charFlow_eq_flow_mp`: `charFlow_eq_flow` plus Lebesgue-measure preservation of the flow (A's staged Liouville
  `kinFlow_measurePreserving`);
* `lintegral_sol_comp_flow`: `f_t` is the push-forward of `f₀` under `Φ_t`, i.e. `∫ φ f_t = ∫ φ(Φ_t w) f₀(w) dw`
  for `t ∈ [a,b]` (the law of `(Y(u), U(u))` in eq:ideal, l.7729, used in the mean, l.7826-7830). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter Topology
open scoped ContDiff NNReal ENNReal
open KineticRiesz KineticRiesz.LaneA.LocalFlow KineticRiesz.LaneA.LocalUniq

theorem charFlow_eq_flow_mp {d : ℕ} {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {a b : ℝ} (hab : a < b) (ha : a ≤ 0) (hb : 0 ≤ b)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ a b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f a b Φ) :
    ∃ Y Yi : ℝ → Phase d → Phase d,
      Continuous (fun p : ℝ × Phase d => Y p.1 p.2) ∧
      Continuous (fun p : ℝ × Phase d => Yi p.1 p.2) ∧
      (∀ t, Function.LeftInverse (Yi t) (Y t) ∧ Function.RightInverse (Yi t) (Y t)) ∧
      (∀ t ∈ Icc a b, ∀ z, f t (Y t z) = f₀ z) ∧
      (∀ t ∈ Icc a b, ∀ z, Φ t z = Y t z) ∧
      ∀ t, MeasurePreserving (Y t) volume volume := by
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ a b f := hf
  have hΦ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) f a b Φ := hΦ
  have hsl : ∀ i : Icc a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f i) := fun i => by
    have := hf'.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (s := univ)
      (fun z _ => (show ((i : ℝ), z) ∈ Icc a b ×ˢ (univ : Set (Phase d)) from ⟨i.2, mem_univ z⟩))
    exact contDiffOn_univ.1 this
  have hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ (i : Icc a b) z,
      ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f i) z‖ ≤ C := fun k L => by
    obtain ⟨C, hC⟩ := hf'.decay k L
    exact ⟨C, fun i z => hC i i.2 z k le_rfl⟩
  set F : ℝ → Pos d → Pos d := fun t => rieszFieldSmooth s (f (projIcc a b hab.le t)) with hFdef
  have hFs : ∀ t, ContDiff ℝ ∞ (F t) := fun t =>
    KineticRiesz.Impl.LaneD.FieldPackage.contDiff_rieszFieldSmooth hs hsl hdec (projIcc a b hab.le t)
  have hFb : ∀ j : ℕ, ∃ C : ℝ, ∀ t x, ‖iteratedFDeriv ℝ j (F t) x‖ ≤ C := fun j => by
    obtain ⟨B, hB⟩ := KineticRiesz.Impl.LaneD.FieldPackage.bdd_iteratedFDeriv_rieszFieldSmooth
      hs hsl hdec j
    exact ⟨B, fun t x => hB _ x⟩
  have hFJ : IsJC F := ⟨hFs, fun j =>
    KineticRiesz.Impl.LaneD.TimeCont.continuous_iteratedFDeriv_rieszFieldSmooth_projIcc hs hab
      hf'.smooth hf'.decay j⟩
  set H : ℝ → Phase d → Phase d := fun t p => (p.2, (1 : ℝ) • F t p.1) with hHdef
  have hH : IsSmoothBddField H := kin_isSmoothBddField hFJ hFb 1
  obtain ⟨Y, Yi, hYeq, -, hinv, hYs, hYc, hYic, -, -, -⟩ := flow_smooth hH
  have hYJ : IsJC Y := ⟨fun t => (hYs t).1, hYc⟩
  have hHc : Continuous (fun p : ℝ × Phase d => H p.1 p.2) := hH.isJC.continuous
  have hcurv : ∀ w, Continuous (fun u => H u (Y u w)) := fun w =>
    hHc.comp (continuous_id.prodMk (hYJ.continuous.comp (continuous_id.prodMk continuous_const)))
  have hY0 : ∀ w, Y 0 w = w := fun w => by
    rw [hYeq 0 w, intervalIntegral.integral_same, add_zero]
  have hderiv : ∀ w u, HasDerivAt (fun u => Y u w) (H u (Y u w)) u := fun w u => by
    have h := ((hcurv w).integral_hasStrictDerivAt 0 u).hasDerivAt.const_add w
    have e : (fun u => Y u w) = fun u => w + ∫ r in (0 : ℝ)..u, H r (Y r w) :=
      funext fun u => hYeq u w
    rw [e]
    exact h
  have hP : ∀ u ∈ Icc a b, ((projIcc a b hab.le u : Icc a b) : ℝ) = u := fun u hu => by
    rw [projIcc_of_mem hab.le hu]
  have hEq : ∀ u ∈ Icc a b, ∀ z', HasDerivWithinAt (fun u' => f u' z')
      (-(fderiv ℝ (f u) z' (H u z'))) (Icc a b) u := fun u hu z' => by
    have h := hf'.equation u hu z'
    simpa [H, hFdef, hP u hu] using h
  have h0mem : (0 : ℝ) ∈ Icc a b := ⟨ha, hb⟩
  have hconst : ∀ t ∈ Icc a b, ∀ w, f t (Y t w) = f₀ w := fun t ht w => by
    have hc := const_along hab hf'.smooth hEq (hderiv w)
    rw [hc t ht, ← hc 0 h0mem, hY0, hf'.initial]
  -- Lipschitz bound of the clamped field
  obtain ⟨Cs, hCs⟩ := hH.exists_bounds
  have hHd : ∀ t, Differentiable ℝ (H t) := fun t =>
    (hH.1 t).differentiable (by simp)
  set K : ℝ≥0 := ⟨Cs 1, hCs.nonneg le_rfl⟩
  have hLip : ∀ t, LipschitzOnWith K (H t) univ := fun t =>
    (LipschitzWith.of_dist_le_mul fun y y' => by
      rw [dist_eq_norm, dist_eq_norm]
      exact hCs.lipschitz hHd t y y').lipschitzOnWith
  -- `Φ` solves the same ODE within `[a,b]`
  have hΦd : ∀ z, ∀ t ∈ Icc a b, HasDerivWithinAt (fun u => Φ u z) (H t (Φ t z)) (Icc a b) t :=
    fun z t ht => by
      have h := hΦ'.2 z t ht
      simpa [H, hFdef, hP t ht] using h
  have hΦc : ∀ z, ContinuousOn (fun u => Φ u z) (Icc a b) := fun z t ht =>
    (hΦd z t ht).continuousWithinAt
  have hYc' : ∀ z, ContinuousOn (fun u => Y u z) (Icc a b) := fun z =>
    (hYJ.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  -- Liouville (A's staged `kinFlow_measurePreserving`)
  obtain ⟨C1, hC1⟩ := hFb 1
  obtain ⟨C0, hC0⟩ := hFb 0
  have hLipF : ∀ t, LipschitzWith ⟨max C1 0, le_max_right _ _⟩ (F t) := fun t =>
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm]
      have hdF : Differentiable ℝ (F t) := (hFs t).differentiable (by simp)
      refine Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hdF z) (fun z _ => ?_)
        convex_univ (mem_univ _) (mem_univ _)
      rw [norm_fderiv_eq_norm_iteratedFDeriv_one']
      exact (hC1 t z).trans (le_max_left _ _)
  have hmp : ∀ t, MeasurePreserving (Y t) volume volume := fun t =>
    KineticRiesz.LaneA.LocalFlow.kinFlow_measurePreserving (F := F) hFJ.continuous
      (fun _ => ⟨_, fun t _ => hLipF t⟩)
      (fun _ => ⟨⟨max C0 0, le_max_right _ _⟩, fun t _ x => by
        have := hC0 t x
        rw [norm_iteratedFDeriv_zero] at this
        exact this.trans (le_max_left _ _)⟩)
      (fun z => hYJ.continuous.comp (continuous_id.prodMk continuous_const))
      (fun t z => by simpa [H] using hYeq t z) t
  refine ⟨Y, Yi, hYJ.continuous, hYic, hinv, hconst, fun t ht z => ?_, hmp⟩
  have h00 : Φ 0 z = Y 0 z := by rw [hΦ'.1 z, hY0]
  rcases le_total 0 t with h0t | ht0
  · have hr := ODE_solution_unique_of_mem_Icc_right (v := H) (s := fun _ => univ) (K := K)
      (a := 0) (b := b) (fun u _ => hLip u) ((hΦc z).mono (Icc_subset_Icc ha le_rfl))
      (fun u hu => (hΦd z u ⟨ha.trans hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ha.trans hu.1, hu.2⟩)) (fun _ _ => mem_univ _)
      ((hYc' z).mono (Icc_subset_Icc ha le_rfl))
      (fun u _ => (hderiv z u).hasDerivWithinAt) (fun _ _ => mem_univ _) h00
    exact hr ⟨h0t, ht.2⟩
  · have hl := ODE_solution_unique_of_mem_Icc_left (v := H) (s := fun _ => univ) (K := K)
      (a := a) (b := 0) (fun u _ => hLip u) ((hΦc z).mono (Icc_subset_Icc le_rfl hb))
      (fun u hu => (hΦd z u ⟨hu.1.le, hu.2.trans hb⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨hu.1, hu.2.trans hb⟩)) (fun _ _ => mem_univ _)
      ((hYc' z).mono (Icc_subset_Icc le_rfl hb))
      (fun u _ => (hderiv z u).hasDerivWithinAt) (fun _ _ => mem_univ _) h00
    exact hl ⟨ht.1, ht0⟩

theorem lintegral_sol_comp_flow {d : ℕ} {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {a b : ℝ} (hab : a < b) (ha : a ≤ 0) (hb : 0 ≤ b)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ a b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f a b Φ) {t : ℝ} (ht : t ∈ Icc a b)
    (φ : Phase d → ℝ≥0∞) :
    ∫⁻ w, ENNReal.ofReal (f t w) * φ w = ∫⁻ w, ENNReal.ofReal (f₀ w) * φ (Φ t w) := by
  obtain ⟨Y, Yi, hYc, hYic, hinv, hconst, hΦY, hmp⟩ := charFlow_eq_flow_mp hs hab ha hb hf hΦ
  have hYt : Continuous (Y t) := hYc.comp (continuous_const.prodMk continuous_id)
  have hYit : Continuous (Yi t) := hYic.comp (continuous_const.prodMk continuous_id)
  let e : Phase d ≃ₜ Phase d :=
    { toFun := Y t, invFun := Yi t, left_inv := (hinv t).1, right_inv := (hinv t).2,
      continuous_toFun := hYt, continuous_invFun := hYit }
  have hemb : MeasurableEmbedding (Y t) := e.measurableEmbedding
  rw [← (hmp t).lintegral_comp_emb hemb]
  refine lintegral_congr fun w => ?_
  rw [hconst t ht w, hΦY t ht w]

end KineticRiesz.Impl.LaneH
