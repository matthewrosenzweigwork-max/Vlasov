module

public import KineticRiesz.Impl.LaneH.G4b.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Lane H checked helper: lem:gavg node G4b-4 sub-node C1 (regularity of the components; l.7722-7731)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Consumer: G4b-4 C2 (frame component is an `IsPerturbedRieszSol`,
condition C5 of C's REVIEW_PRD42), hence `idealMajorant_of_local_stab` (interface 6a8a5e97).
* `charFlow_eq_flow_smooth`: `GavgPush.charFlow_eq_flow_mp` (staged; same proof, provenance GavgPush.lean) keeping
  A's `flow_smooth` outputs: `C^∞` of `Y t`, `Yi t`, joint continuity of the spatial derivatives of `Y`, uniform
  derivative bounds of `Y t`, `Yi t` on bounded time intervals, and the clamped phase field `H` with
  `H t = (v, F[f_t])` on `[a,b]`.
* `hasDerivAt_flow_inv`: for a flow `Y` of a jointly continuous field `H` with jointly continuous `DY` and locally
  uniformly Lipschitz inverses, `d/du Y t₀ (Yi u z) = -H t₀ z` at `u = t₀` (no inverse function theorem).
* `comp_transport`: for `g ∈ C_c^∞`, the component `g ∘ Yi t` is `C^∞` in `z`, jointly continuous, has rapidly
  decreasing derivatives uniformly on `[a,b]` (compact support), and solves `∂_t c = -Dc · (v, F[f_t])` on `[a,b]`. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.G4b

open Set MeasureTheory Filter Topology Asymptotics KineticRiesz
open scoped ContDiff NNReal ENNReal
open KineticRiesz.LaneA.LocalFlow KineticRiesz.LaneA.LocalUniq

variable {d : ℕ}

theorem fderiv_eq_curryFin1 {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] (g : B → B) (x : B) :
    fderiv ℝ g x = continuousMultilinearCurryFin1 ℝ B B (iteratedFDeriv ℝ 1 g x) := by
  ext v
  simp [iteratedFDeriv_one_apply]

/-- `charFlow_eq_flow_mp` keeping the smoothness outputs of `flow_smooth`. -/
theorem charFlow_eq_flow_smooth {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {a b : ℝ} (hab : a < b) (ha : a ≤ 0) (hb : 0 ≤ b)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ a b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f a b Φ) :
    ∃ Y Yi H : ℝ → Phase d → Phase d,
      Continuous (fun p : ℝ × Phase d => H p.1 p.2) ∧
      (∀ t ∈ Icc a b, ∀ p : Phase d, H t p = (p.2, rieszFieldSmooth s (f t) p.1)) ∧
      (∀ w u, HasDerivAt (fun u => Y u w) (H u (Y u w)) u) ∧
      Continuous (fun p : ℝ × Phase d => Y p.1 p.2) ∧
      Continuous (fun p : ℝ × Phase d => Yi p.1 p.2) ∧
      (∀ t, Function.LeftInverse (Yi t) (Y t) ∧ Function.RightInverse (Yi t) (Y t)) ∧
      (∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Y t) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Yi t)) ∧
      (∀ j : ℕ, Continuous (fun p : ℝ × Phase d => iteratedFDeriv ℝ j (Y p.1) p.2)) ∧
      (∀ (T : ℝ) (j : ℕ), 1 ≤ j → ∃ C : ℝ, ∀ t ∈ Icc (-T) T, ∀ z,
        ‖iteratedFDeriv ℝ j (Y t) z‖ ≤ C ∧ ‖iteratedFDeriv ℝ j (Yi t) z‖ ≤ C) ∧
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
  obtain ⟨Y, Yi, hYeq, -, hinv, hYs, hYc, hYic, -, -, hYb⟩ := flow_smooth hH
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
  have hHeq : ∀ t ∈ Icc a b, ∀ p : Phase d, H t p = (p.2, rieszFieldSmooth s (f t) p.1) :=
    fun t ht p => by simp [H, hFdef, hP t ht]
  have hEq : ∀ u ∈ Icc a b, ∀ z', HasDerivWithinAt (fun u' => f u' z')
      (-(fderiv ℝ (f u) z' (H u z'))) (Icc a b) u := fun u hu z' => by
    have h := hf'.equation u hu z'
    simpa [H, hFdef, hP u hu] using h
  have h0mem : (0 : ℝ) ∈ Icc a b := ⟨ha, hb⟩
  have hconst : ∀ t ∈ Icc a b, ∀ w, f t (Y t w) = f₀ w := fun t ht w => by
    have hc := const_along hab hf'.smooth hEq (hderiv w)
    rw [hc t ht, ← hc 0 h0mem, hY0, hf'.initial]
  obtain ⟨Cs, hCs⟩ := hH.exists_bounds
  have hHd : ∀ t, Differentiable ℝ (H t) := fun t =>
    (hH.1 t).differentiable (by simp)
  set K : ℝ≥0 := ⟨Cs 1, hCs.nonneg le_rfl⟩
  have hLip : ∀ t, LipschitzOnWith K (H t) univ := fun t =>
    (LipschitzWith.of_dist_le_mul fun y y' => by
      rw [dist_eq_norm, dist_eq_norm]
      exact hCs.lipschitz hHd t y y').lipschitzOnWith
  have hΦd : ∀ z, ∀ t ∈ Icc a b, HasDerivWithinAt (fun u => Φ u z) (H t (Φ t z)) (Icc a b) t :=
    fun z t ht => by
      have h := hΦ'.2 z t ht
      simpa [H, hFdef, hP t ht] using h
  have hΦc : ∀ z, ContinuousOn (fun u => Φ u z) (Icc a b) := fun z t ht =>
    (hΦd z t ht).continuousWithinAt
  have hYc' : ∀ z, ContinuousOn (fun u => Y u z) (Icc a b) := fun z =>
    (hYJ.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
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
  refine ⟨Y, Yi, H, hHc, hHeq, hderiv, hYJ.continuous, hYic, hinv, hYs, hYc, hYb, hconst,
    fun t ht z => ?_, hmp⟩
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

section FlowInv

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Time derivative of the two-time map `u ↦ Y t₀ (Yi u z)` at `u = t₀`. -/
theorem hasDerivAt_flow_inv {Y Yi H : ℝ → B → B}
    (hYd : ∀ w u, HasDerivAt (fun u => Y u w) (H u (Y u w)) u)
    (hYdiff : ∀ t, Differentiable ℝ (Y t))
    (hDY : Continuous (fun p : ℝ × B => fderiv ℝ (Y p.1) p.2))
    (hYic : Continuous (fun p : ℝ × B => Yi p.1 p.2))
    (hinv : ∀ t, Function.LeftInverse (Yi t) (Y t) ∧ Function.RightInverse (Yi t) (Y t))
    {t₀ C : ℝ} (hLip : ∀ᶠ u in 𝓝 t₀, ∀ x y, ‖Yi u x - Yi u y‖ ≤ C * ‖x - y‖) (z : B) :
    HasDerivAt (fun u => Y t₀ (Yi u z)) (-H t₀ z) t₀ := by
  set w₀ := Yi t₀ z with hw₀
  have hz : Y t₀ w₀ = z := (hinv t₀).2 z
  set x : ℝ → B := fun u => Y u w₀ with hx
  have hxd : HasDerivAt x (H t₀ z) t₀ := by
    have h := hYd w₀ t₀
    rw [hz] at h
    exact h
  have hxt : x t₀ = z := hz
  have hYix : ∀ u, Yi u (x u) = w₀ := fun u => (hinv u).1 w₀
  have hdecomp : ∀ u, Y t₀ (Yi u z) - Y t₀ (Yi t₀ z) - (u - t₀) • (-H t₀ z) =
      ((Y t₀ (Yi u z) - Y u (Yi u z)) - (Y t₀ w₀ - Y u w₀)) -
        (x u - x t₀ - (u - t₀) • H t₀ z) := by
    intro u
    have h1 : Y u (Yi u z) = z := (hinv u).2 z
    rw [h1, hxt, ← hw₀, hz]
    simp only [x, smul_neg]
    abel
  rw [hasDerivAt_iff_isLittleO]
  have hO : (fun u => x u - x t₀) =O[𝓝 t₀] (fun u => u - t₀) := hxd.hasFDerivAt.isBigO_sub
  have hA : (fun u => (Y t₀ (Yi u z) - Y u (Yi u z)) - (Y t₀ w₀ - Y u w₀)) =o[𝓝 t₀]
      (fun u => x u - x t₀) := by
    rw [isLittleO_iff]
    intro c hc
    set ε := c / (|C| + 1) with hε
    have hε0 : 0 < ε := by positivity
    obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.1 (hDY.continuousAt (x := (t₀, w₀))) (ε / 2)
      (by positivity)
    have hev1 : ∀ᶠ u in 𝓝 t₀, dist u t₀ < r := Metric.ball_mem_nhds _ hr
    have hcz : ContinuousAt (fun u => Yi u z) t₀ :=
      (hYic.comp (continuous_id.prodMk continuous_const)).continuousAt
    have hev2 : ∀ᶠ u in 𝓝 t₀, dist (Yi u z) w₀ < r :=
      hcz.eventually (Metric.ball_mem_nhds _ hr)
    filter_upwards [hev1, hev2, hLip] with u hu1 hu2 hu3
    set g : B → B := fun y => Y t₀ y - Y u y with hg
    have hgd : ∀ y ∈ Metric.ball w₀ r, HasFDerivWithinAt g
        (fderiv ℝ (Y t₀) y - fderiv ℝ (Y u) y) (Metric.ball w₀ r) y := fun y _ =>
      (((hYdiff t₀) y).hasFDerivAt.sub ((hYdiff u) y).hasFDerivAt).hasFDerivWithinAt
    have hgb : ∀ y ∈ Metric.ball w₀ r, ‖fderiv ℝ (Y t₀) y - fderiv ℝ (Y u) y‖ ≤ ε := by
      intro y hy
      have hy' : dist y w₀ < r := hy
      have e1 : dist ((t₀, y) : ℝ × B) (t₀, w₀) < r := by
        rw [Prod.dist_eq, dist_self]; exact max_lt hr hy'
      have e2 : dist ((u, y) : ℝ × B) (t₀, w₀) < r := by
        rw [Prod.dist_eq]; exact max_lt hu1 hy'
      have b1 := hball e1
      have b2 := hball e2
      rw [dist_eq_norm] at b1 b2
      calc ‖fderiv ℝ (Y t₀) y - fderiv ℝ (Y u) y‖
          = ‖(fderiv ℝ (Y t₀) y - fderiv ℝ (Y t₀) w₀) - (fderiv ℝ (Y u) y - fderiv ℝ (Y t₀) w₀)‖ := by
            congr 1; abel
        _ ≤ ‖fderiv ℝ (Y t₀) y - fderiv ℝ (Y t₀) w₀‖ + ‖fderiv ℝ (Y u) y - fderiv ℝ (Y t₀) w₀‖ :=
            norm_sub_le _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add b1.le b2.le
        _ = ε := add_halves ε
    have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hgd hgb (convex_ball w₀ r)
      (Metric.mem_ball_self hr) (show Yi u z ∈ Metric.ball w₀ r from hu2)
    have hL : ‖Yi u z - w₀‖ ≤ C * ‖x u - x t₀‖ := by
      have h := hu3 z (x u)
      rw [hYix] at h
      rw [hxt, norm_sub_rev (x u) z]
      exact h
    have hC : C * ‖x u - x t₀‖ ≤ |C| * ‖x u - x t₀‖ :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
    have hεC : ε * |C| ≤ c := by
      rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg C]
    calc ‖(Y t₀ (Yi u z) - Y u (Yi u z)) - (Y t₀ w₀ - Y u w₀)‖ = ‖g (Yi u z) - g w₀‖ := rfl
      _ ≤ ε * ‖Yi u z - w₀‖ := hmv
      _ ≤ ε * (|C| * ‖x u - x t₀‖) := mul_le_mul_of_nonneg_left (hL.trans hC) hε0.le
      _ = (ε * |C|) * ‖x u - x t₀‖ := by ring
      _ ≤ c * ‖x u - x t₀‖ := mul_le_mul_of_nonneg_right hεC (norm_nonneg _)
  have hsum := (hA.trans_isBigO hO).sub (hasDerivAt_iff_isLittleO.1 hxd)
  refine hsum.congr_left (fun u => ?_)
  exact (hdecomp u).symm

/-- Time derivative of a transported function `g ∘ Yi u` at `u = t₀`. -/
theorem hasDerivAt_comp_flow_inv {Y Yi H : ℝ → B → B} {g : B → ℝ}
    (hYd : ∀ w u, HasDerivAt (fun u => Y u w) (H u (Y u w)) u)
    (hYdiff : ∀ t, Differentiable ℝ (Y t))
    (hDY : Continuous (fun p : ℝ × B => fderiv ℝ (Y p.1) p.2))
    (hYic : Continuous (fun p : ℝ × B => Yi p.1 p.2))
    (hinv : ∀ t, Function.LeftInverse (Yi t) (Y t) ∧ Function.RightInverse (Yi t) (Y t))
    {t₀ C : ℝ} (hLip : ∀ᶠ u in 𝓝 t₀, ∀ x y, ‖Yi u x - Yi u y‖ ≤ C * ‖x - y‖)
    (hgd : Differentiable ℝ (fun y => g (Yi t₀ y))) (z : B) :
    HasDerivAt (fun u => g (Yi u z)) (-(fderiv ℝ (fun y => g (Yi t₀ y)) z (H t₀ z))) t₀ := by
  have h1 := hasDerivAt_flow_inv hYd hYdiff hDY hYic hinv hLip z
  have hz : Y t₀ (Yi t₀ z) = z := (hinv t₀).2 z
  have h2 : HasFDerivAt (fun y => g (Yi t₀ y)) (fderiv ℝ (fun y => g (Yi t₀ y)) z)
      (Y t₀ (Yi t₀ z)) := by
    rw [hz]; exact (hgd z).hasFDerivAt
  have h3 := h2.comp_hasDerivAt t₀ h1
  have e : ((fun y => g (Yi t₀ y)) ∘ fun u => Y t₀ (Yi u z)) = fun u => g (Yi u z) := by
    funext u
    simp only [Function.comp, (hinv t₀).1 (Yi u z)]
  rw [e, map_neg] at h3
  exact h3

/-- Uniform Lipschitz bound of `Yi u` near `t₀` from a first-derivative bound on `[-T, T]`. -/
theorem eventually_lipschitz_inv {Yi : ℝ → B → B} (hYis : ∀ t, Differentiable ℝ (Yi t))
    {C T t₀ : ℝ} (ht₀ : |t₀| < T)
    (hb : ∀ t ∈ Icc (-T) T, ∀ z, ‖iteratedFDeriv ℝ 1 (Yi t) z‖ ≤ C) :
    ∀ᶠ u in 𝓝 t₀, ∀ x y, ‖Yi u x - Yi u y‖ ≤ C * ‖x - y‖ := by
  have hmem : Icc (-T) T ∈ 𝓝 t₀ := by
    rw [abs_lt] at ht₀
    exact Icc_mem_nhds ht₀.1 ht₀.2
  filter_upwards [hmem] with u hu x y
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (fun w _ => hYis u w) (fun w _ => ?_)
    convex_univ (mem_univ _) (mem_univ _)
  rw [fderiv_eq_curryFin1, LinearIsometryEquiv.norm_map]
  exact hb u hu w

end FlowInv

section Decay

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Rapid decay, uniformly on `[a,b]`, of `g ∘ Yi t` for `g ∈ C_c^∞` and a flow with bounded derivatives. -/
theorem decay_comp_inv {Y Yi : ℝ → B → B} {g : B → ℝ} {a b : ℝ}
    (hYc : Continuous (fun p : ℝ × B => Y p.1 p.2))
    (hYic : Continuous (fun p : ℝ × B => Yi p.1 p.2))
    (hinv : ∀ t, Function.RightInverse (Yi t) (Y t))
    (hYis : ∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Yi t))
    (hYb : ∀ (T : ℝ) (j : ℕ), 1 ≤ j → ∃ C : ℝ, ∀ t ∈ Icc (-T) T, ∀ z,
      ‖iteratedFDeriv ℝ j (Yi t) z‖ ≤ C)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hgc : HasCompactSupport g) :
    ∀ k L : ℕ, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ z, ∀ j ≤ k,
      ‖z‖ ^ L * ‖iteratedFDeriv ℝ j (fun y => g (Yi t y)) z‖ ≤ C := by
  intro k L
  -- spatial bound of the transported support
  obtain ⟨R, hR⟩ := (isCompact_Icc.prod hgc.isCompact).exists_bound_of_continuousOn
    (f := fun p : ℝ × B => Y p.1 p.2) hYc.continuousOn
  set R' := max R 0
  -- bounds for the derivatives of `g`
  have hgb : ∀ i : ℕ, ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ y, ‖iteratedFDeriv ℝ i g y‖ ≤ Cg := fun i => by
    obtain ⟨Cg, hCg⟩ := (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hgc.iteratedFDeriv i)
    exact ⟨max Cg 0, le_max_right _ _, fun y => (hCg y).trans (le_max_left _ _)⟩
  choose Cg hCg0 hCg using hgb
  set Cgk : ℝ := ∑ i ∈ Finset.range (k + 1), Cg i
  have hCgk0 : 0 ≤ Cgk := Finset.sum_nonneg fun i _ => hCg0 i
  have hCgk : ∀ i ≤ k, ∀ y, ‖iteratedFDeriv ℝ i g y‖ ≤ Cgk := fun i hi y =>
    (hCg i y).trans (Finset.single_le_sum (fun i _ => hCg0 i)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
  -- bounds for the derivatives of `Yi t`
  set T := max |a| |b|
  have hTab : ∀ t ∈ Icc a b, t ∈ Icc (-T) T := fun t ht => by
    constructor
    · have : -|a| ≤ a := neg_abs_le a
      have : |a| ≤ T := le_max_left _ _
      linarith [ht.1]
    · have : b ≤ |b| := le_abs_self b
      have : |b| ≤ T := le_max_right _ _
      linarith [ht.2]
  have hDb : ∀ i : ℕ, ∃ Ci : ℝ, ∀ t ∈ Icc (-T) T, ∀ z, 1 ≤ i → ‖iteratedFDeriv ℝ i (Yi t) z‖ ≤ Ci :=
    fun i => by
      by_cases hi : 1 ≤ i
      · obtain ⟨Ci, hCi⟩ := hYb T i hi
        exact ⟨Ci, fun t ht z _ => hCi t ht z⟩
      · exact ⟨0, fun t _ z h => absurd h hi⟩
  choose Ci hCi using hDb
  set D : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), |Ci i|
  have hD1 : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _)
  have hDi : ∀ i, 1 ≤ i → i ≤ k → ∀ t ∈ Icc (-T) T, ∀ z, ‖iteratedFDeriv ℝ i (Yi t) z‖ ≤ D ^ i :=
    fun i h1 hk t ht z => by
      calc ‖iteratedFDeriv ℝ i (Yi t) z‖ ≤ Ci i := hCi i t ht z h1
        _ ≤ |Ci i| := le_abs_self _
        _ ≤ ∑ i ∈ Finset.range (k + 1), |Ci i| :=
            Finset.single_le_sum (fun i _ => abs_nonneg (Ci i))
              (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
        _ ≤ D := le_add_of_nonneg_left zero_le_one
        _ ≤ D ^ i := le_self_pow₀ hD1 (by omega)
  refine ⟨R' ^ L * ((k.factorial : ℝ) * Cgk * D ^ k), fun t ht z j hj => ?_⟩
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hR'0 : 0 ≤ R' := le_max_right _ _
  have hbound : ‖iteratedFDeriv ℝ j (fun y => g (Yi t y)) z‖ ≤ (k.factorial : ℝ) * Cgk * D ^ k := by
    have h := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) hg (hYis t) (n := j)
      (by exact_mod_cast le_top) z (C := Cgk) (D := D)
      (fun i hi => hCgk i (hi.trans hj) _) (fun i h1 hi => hDi i h1 (hi.trans hj) t (hTab t ht) z)
    calc _ ≤ (j.factorial : ℝ) * Cgk * D ^ j := h
      _ ≤ (k.factorial : ℝ) * Cgk * D ^ k := by
        gcongr
  by_cases hz : iteratedFDeriv ℝ j (fun y => g (Yi t y)) z = 0
  · rw [hz, norm_zero, mul_zero]
    exact mul_nonneg (pow_nonneg hR'0 _) (by positivity)
  · have hzs : z ∈ tsupport (fun y => g (Yi t y)) := support_iteratedFDeriv_subset j hz
    have hzt : Yi t z ∈ tsupport g :=
      tsupport_comp_subset_preimage g ((hYic.comp (continuous_const.prodMk continuous_id))) hzs
    have hzR : ‖z‖ ≤ R' := by
      have h := hR (t, Yi t z) ⟨ht, hzt⟩
      simp only [hinv t z] at h
      exact h.trans (le_max_left _ _)
    calc ‖z‖ ^ L * ‖iteratedFDeriv ℝ j (fun y => g (Yi t y)) z‖
        ≤ R' ^ L * ((k.factorial : ℝ) * Cgk * D ^ k) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzR L) hbound (norm_nonneg _)
            (pow_nonneg hR'0 _)
      _ = _ := rfl

end Decay

/-- C1: the components `gⱼ ∘ (Y t)⁻¹` along the total characteristic flow are smooth, jointly continuous, rapidly
decreasing uniformly on `[a,b]`, and transported by the total phase field `(v, F[f_t])`; together with G4b-2. -/
theorem comp_transport {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {L : ℕ}
    {g₀ : Phase d → ℝ} {gc : Fin L → Phase d → ℝ}
    (hsum : ∀ z, g₀ z = (1 / (L : ℝ)) * ∑ j, gc j z) (hgc : ∀ j, IsProbDensity (gc j))
    (hgs : ∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gc j)) (hgK : ∀ j, HasCompactSupport (gc j))
    {a b : ℝ} (hab : a < b) (ha : a ≤ 0) (hb : 0 ≤ b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 g₀ a b f) :
    ∃ Y Yi : ℝ → Phase d → Phase d,
      Continuous (fun p : ℝ × Phase d => Y p.1 p.2) ∧
      Continuous (fun p : ℝ × Phase d => Yi p.1 p.2) ∧
      (∀ t, Function.LeftInverse (Yi t) (Y t) ∧ Function.RightInverse (Yi t) (Y t)) ∧
      (∀ t, MeasurePreserving (Y t) volume volume) ∧
      IsSmoothCharFlow s 1 f a b Y ∧
      (∀ t ∈ Icc a b, ∀ w, f t (Y t w) = g₀ w) ∧
      (∀ t ∈ Icc a b, ∀ z, f t z = (1 / (L : ℝ)) * ∑ j, gc j (Yi t z)) ∧
      ∀ j, (∀ t, IsProbDensity (fun z => gc j (Yi t z))) ∧
        (∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => gc j (Yi t z))) ∧
        Continuous (fun p : ℝ × Phase d => gc j (Yi p.1 p.2)) ∧
        (∀ k L' : ℕ, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ z, ∀ i ≤ k,
          ‖z‖ ^ L' * ‖iteratedFDeriv ℝ i (fun y => gc j (Yi t y)) z‖ ≤ C) ∧
        ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => gc j (Yi u z))
          (-(fderiv ℝ (fun y => gc j (Yi t y)) z (z.2, rieszFieldSmooth s (f t) z.1))) (Icc a b) t := by
  obtain ⟨Φ, hΦ⟩ := exists_smoothCharFlow hs hf ha hb
  obtain ⟨Y, Yi, H, -, hHeq, hYd, hYc, hYic, hinv, hYs, hYJ, hYb, hconst, hΦY, hmp⟩ :=
    charFlow_eq_flow_smooth hs hab ha hb hf hΦ
  have hΦ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) f a b Φ := hΦ
  have hYflow : IsSmoothCharFlow s 1 f a b Y := by
    refine ⟨fun z => ?_, fun z t ht => ?_⟩
    · rw [← hΦY 0 ⟨ha, hb⟩ z]; exact hΦ'.1 z
    · have h := hΦ'.2 z t ht
      rw [hΦY t ht z] at h
      exact h.congr (fun u hu => (hΦY u hu z).symm) (hΦY t ht z).symm
  have hDY : Continuous (fun p : ℝ × Phase d => fderiv ℝ (Y p.1) p.2) := by
    have e : (fun p : ℝ × Phase d => fderiv ℝ (Y p.1) p.2) =
        fun p => continuousMultilinearCurryFin1 ℝ (Phase d) (Phase d) (iteratedFDeriv ℝ 1 (Y p.1) p.2) :=
      funext fun p => fderiv_eq_curryFin1 _ _
    rw [e]
    exact (continuousMultilinearCurryFin1 ℝ (Phase d) (Phase d)).continuous.comp (hYJ 1)
  have hYdiff : ∀ t, Differentiable ℝ (Y t) := fun t => (hYs t).1.differentiable (by simp)
  have hYidiff : ∀ t, Differentiable ℝ (Yi t) := fun t => (hYs t).2.differentiable (by simp)
  refine ⟨Y, Yi, hYc, hYic, hinv, hmp, hYflow, hconst, fun t ht z => ?_, fun j => ⟨fun t => ?_,
    fun t => (hgs j).comp (hYs t).2, (hgs j).continuous.comp hYic,
    decay_comp_inv hYc hYic (fun t => (hinv t).2) (fun t => (hYs t).2)
      (fun T i hi => (hYb T i hi).imp fun C hC t ht z => (hC t ht z).2) (hgs j) (hgK j),
    fun t ht z => ?_⟩⟩
  · rw [← hsum, ← hconst t ht, (hinv t).2 z]
  · exact isProbDensity_comp_inv (hgc j) (hYc.comp (continuous_const.prodMk continuous_id))
      (hYic.comp (continuous_const.prodMk continuous_id)) (hinv t).1 (hinv t).2 (hmp t)
  · obtain ⟨C, hC⟩ := hYb (|t| + 1) 1 le_rfl
    have hLip := eventually_lipschitz_inv hYidiff (lt_add_one |t|)
      (fun u hu w => (hC u hu w).2)
    have hgd : Differentiable ℝ (fun y => gc j (Yi t y)) :=
      ((hgs j).comp (hYs t).2).differentiable (by simp)
    have h := hasDerivAt_comp_flow_inv hYd hYdiff hDY hYic hinv hLip hgd z
    rw [hHeq t ht z] at h
    exact h.hasDerivWithinAt

end KineticRiesz.Impl.LaneH.G4b
