module

public import KineticRiesz.Impl.LaneD.LocalLimitExtract
public import KineticRiesz.Impl.LaneD.LocalLimitJC
public import KineticRiesz.Impl.LaneA.LocalFlowJC
public import KineticRiesz.Frozen.Shared.Phase
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# lem:local, node L5 (ε → 0), part F: extraction of the limit (lane F)

Source: proof of lem:local, l.9776-9786 (the regularized solutions are bounded in every weighted
`C^k` norm on the window, and Lipschitz in time through the equation; Arzelà-Ascoli gives a
subsequence converging with all derivatives).

`exists_limit`. Let `fe n` solve `∂_t fe n = -D(fe n t)·(v, κ E n t)` with `E n` bounded on the
window `[a, b]`, and have weighted bounds there uniform in `n`. Then a subsequence converges to some
`f` with all state derivatives, uniformly on balls in each slice `t ∈ [a, b]`. The limit (frozen
outside `[a, b]` through `projIcc`) has jointly continuous state derivatives and weighted bounds
for all times.

Proof-internal helper; no frozen statement.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneD.LocalLimit

open Set Filter Topology Metric KineticRiesz KineticRiesz.LaneA.LocalFlow
open scoped ContDiff

variable {d : ℕ}

/-- Extraction of a limit of the regularized solutions. -/
theorem exists_limit {κ a b : ℝ} (hab : a ≤ b) {fe : ℕ → ℝ → Phase d → ℝ}
    (hsm : ∀ n t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fe n t)) {E : ℕ → ℝ → Pos d → Pos d}
    (hpde : ∀ n t z, HasDerivAt (fun u => fe n u z)
      (-(fderiv ℝ (fe n t) z (z.2, κ • E n t z.1))) t)
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ n, ∀ t ∈ Icc a b, ∀ z,
      ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fe n t) z‖ ≤ C)
    {CE : ℝ} (hE : ∀ n, ∀ t ∈ Icc a b, ∀ x, ‖E n t x‖ ≤ CE) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ℝ → Phase d → ℝ, IsJC f ∧
      (∀ k L : ℕ, ∃ C : ℝ, ∀ t z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f t) z‖ ≤ C) ∧
      (∀ t ∈ Icc a b, ∀ z, Tendsto (fun n => fe (φ n) t z) atTop (𝓝 (f t z))) ∧
      (∀ t ∈ Icc a b, ∀ (m : ℕ) (R : ℝ), TendstoUniformlyOn
        (fun n => iteratedFDeriv ℝ m (fe (φ n) t)) (iteratedFDeriv ℝ m (f t)) atTop
        (closedBall 0 R)) := by
  set P : ℝ → ℝ := fun t => (projIcc a b hab t : ℝ) with hPdef
  have hPm : ∀ t, P t ∈ Icc a b := fun t => (projIcc a b hab t).2
  have hPL : ∀ t t', |P t - P t'| ≤ |t - t'| := fun t t' => by
    have := (LipschitzWith.projIcc hab).dist_le_mul t t'
    simpa [Subtype.dist_eq, Real.dist_eq, hPdef] using this
  have hPid : ∀ t ∈ Icc a b, P t = t := fun t ht => by simp [hPdef, projIcc_of_mem hab ht]
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  obtain ⟨C0, hC0⟩ := hdec 0 0
  obtain ⟨C1, hC1⟩ := hdec 1 0
  obtain ⟨C11, hC11⟩ := hdec 1 1
  have hb0 : ∀ n, ∀ t ∈ Icc a b, ∀ z, |fe n t z| ≤ C0 := fun n t ht z => by
    simpa [norm_iteratedFDeriv_zero] using hC0 n t ht z
  have hb1 : ∀ n, ∀ t ∈ Icc a b, ∀ z, ‖fderiv ℝ (fe n t) z‖ ≤ C1 := fun n t ht z => by
    simpa [norm_iteratedFDeriv_one] using hC1 n t ht z
  have hb11 : ∀ n, ∀ t ∈ Icc a b, ∀ z, ‖z‖ * ‖fderiv ℝ (fe n t) z‖ ≤ C11 := fun n t ht z => by
    simpa [norm_iteratedFDeriv_one] using hC11 n t ht z
  have hC1n : 0 ≤ C1 := (norm_nonneg _).trans (hb1 0 a ha 0)
  have hCEn : 0 ≤ CE := (norm_nonneg _).trans (hE 0 a ha 0)
  have hC11n : 0 ≤ C11 := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hb11 0 a ha 0)
  set M : ℝ := C11 + |κ| * CE * C1 with hMdef
  have hMn : 0 ≤ M := by positivity
  -- the time derivative is bounded on the window
  have hdt : ∀ n, ∀ t ∈ Icc a b, ∀ z, ‖-(fderiv ℝ (fe n t) z (z.2, κ • E n t z.1))‖ ≤ M := by
    intro n t ht z
    rw [norm_neg]
    have hv : ‖((z.2, κ • E n t z.1) : Phase d)‖ ≤ ‖z‖ + |κ| * CE := by
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · linarith [norm_snd_le z, mul_nonneg (abs_nonneg κ) hCEn]
      · rw [norm_smul, Real.norm_eq_abs]
        have := mul_le_mul_of_nonneg_left (hE n t ht z.1) (abs_nonneg κ)
        linarith [norm_nonneg z]
    calc ‖fderiv ℝ (fe n t) z (z.2, κ • E n t z.1)‖
        ≤ ‖fderiv ℝ (fe n t) z‖ * ‖((z.2, κ • E n t z.1) : Phase d)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderiv ℝ (fe n t) z‖ * (‖z‖ + |κ| * CE) :=
          mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ = ‖z‖ * ‖fderiv ℝ (fe n t) z‖ + |κ| * CE * ‖fderiv ℝ (fe n t) z‖ := by ring
      _ ≤ C11 + |κ| * CE * C1 :=
          add_le_add (hb11 n t ht z) (mul_le_mul_of_nonneg_left (hb1 n t ht z) (by positivity))
  -- Lipschitz bounds in time and in state
  have hlt : ∀ n z, ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, |fe n t z - fe n t' z| ≤ M * |t - t'| := by
    intro n z t ht t' ht'
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u => fe n u z)
      (fun u _ => (hpde n u z).hasDerivWithinAt) (fun u hu => hdt n u hu z) (convex_Icc a b) ht' ht
    simpa [Real.norm_eq_abs] using this
  have hlz : ∀ n, ∀ t ∈ Icc a b, ∀ z z', |fe n t z - fe n t z'| ≤ C1 * ‖z - z'‖ := by
    intro n t ht z z'
    have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fe n t)
      (fun x _ => (hsm n t).differentiable (by simp) x) (fun x _ => hb1 n t ht x)
      (mem_univ z') (mem_univ z)
    simpa [Real.norm_eq_abs] using this
  -- extraction
  set u : ℕ → ℝ × Phase d → ℝ := fun n q => fe n (P q.1) q.2 with hudef
  have hΛ : 0 ≤ M + C1 := by positivity
  have hub : ∀ n q, |u n q| ≤ C0 := fun n q => hb0 n _ (hPm _) _
  have hul : ∀ n q q', |u n q - u n q'| ≤ (M + C1) * dist q q' := by
    intro n q q'
    have h1 := hlt n q.2 _ (hPm q.1) _ (hPm q'.1)
    have h2 := hlz n _ (hPm q'.1) q.2 q'.2
    have hd1 : |q.1 - q'.1| ≤ dist q q' := by rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
    have hd2 : ‖q.2 - q'.2‖ ≤ dist q q' := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
    calc |u n q - u n q'|
        = |(fe n (P q.1) q.2 - fe n (P q'.1) q.2) + (fe n (P q'.1) q.2 - fe n (P q'.1) q'.2)| := by
          congr 1; simp only [hudef]; ring
      _ ≤ |fe n (P q.1) q.2 - fe n (P q'.1) q.2| + |fe n (P q'.1) q.2 - fe n (P q'.1) q'.2| :=
          abs_add_le _ _
      _ ≤ M * |P q.1 - P q'.1| + C1 * ‖q.2 - q'.2‖ := add_le_add h1 h2
      _ ≤ M * dist q q' + C1 * dist q q' :=
          add_le_add (mul_le_mul_of_nonneg_left ((hPL _ _).trans hd1) hMn)
            (mul_le_mul_of_nonneg_left hd2 hC1n)
      _ = (M + C1) * dist q q' := by ring
  obtain ⟨φ, hφ, w, hwL, hwU⟩ := exists_subseq_tendstoUniformlyOn hΛ hub hul
  set f : ℝ → Phase d → ℝ := fun t z => w (P t, z) with hfdef
  have h0 : ∀ R : ℝ, TendstoUniformlyOn
      (fun n (p : ℝ × Phase d) => (fun t => fe (φ n) (P t)) p.1 p.2) (fun p => f p.1 p.2) atTop
      (univ ×ˢ closedBall 0 R) := by
    intro R
    have hK := hwU (Icc a b ×ˢ closedBall 0 R) (isCompact_Icc.prod (isCompact_closedBall 0 R))
    have hc := (hK.comp (fun p : ℝ × Phase d => (P p.1, p.2))).mono
      (fun p (hp : p ∈ univ ×ˢ closedBall (0 : Phase d) R) => (⟨hPm p.1, hp.2⟩ : (P p.1, p.2) ∈ Icc a b ×ˢ closedBall (0 : Phase d) R))
    refine hc.congr (Eventually.of_forall fun n p _ => ?_)
    simp only [Function.comp_apply, hudef, hPid _ (hPm _)]
  obtain ⟨hfs, hDU⟩ := tendstoUniformlyOn_iteratedFDeriv (I := univ)
    (f := fun n t => fe (φ n) (P t)) (w := f) (fun n t _ => hsm _ _)
    (fun j => by
      obtain ⟨C, hC⟩ := hdec j 0
      exact ⟨C, fun n t _ z => by simpa using hC (φ n) (P t) (hPm t) z⟩) h0
  have hpt : ∀ j t z, Tendsto (fun n => iteratedFDeriv ℝ j (fe (φ n) (P t)) z) atTop
      (𝓝 (iteratedFDeriv ℝ j (f t) z)) := fun j t z =>
    (hDU j ‖z‖).tendsto_at (x := (t, z)) ⟨trivial, mem_closedBall_zero_iff.2 le_rfl⟩
  have hdf : ∀ k L : ℕ, ∃ C : ℝ, ∀ t z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f t) z‖ ≤ C := by
    intro k L
    obtain ⟨C, hC⟩ := hdec k L
    exact ⟨C, fun t z => le_of_tendsto' (((hpt k t z).norm).const_mul _)
      fun n => hC (φ n) (P t) (hPm t) z⟩
  have hfL : ∀ t t' z, |f t z - f t' z| ≤ (M + C1) * |t - t'| := by
    intro t t' z
    have := hwL (P t, z) (P t', z)
    have hd : dist ((P t, z) : ℝ × Phase d) (P t', z) = |P t - P t'| := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]; exact max_eq_left (abs_nonneg _)
    rw [hd] at this
    exact this.trans (mul_le_mul_of_nonneg_left (hPL t t') hΛ)
  have hJ : IsJC f := ⟨fun t => hfs t trivial, fun j =>
    continuous_iteratedFDeriv_of_lip (fun t => hfs t trivial)
      (fun j => by
        obtain ⟨C, hC⟩ := hdf j 0
        exact ⟨C, fun t z => by simpa using hC t z⟩) hfL j⟩
  refine ⟨φ, hφ, f, hJ, hdf, fun t ht z => ?_, fun t ht m R => ?_⟩
  · have := (h0 ‖z‖).tendsto_at (x := (t, z)) ⟨trivial, mem_closedBall_zero_iff.2 le_rfl⟩
    simpa only [hPid t ht] using this
  · have hc := ((hDU m R).comp (fun z : Phase d => (t, z))).mono
      (fun z (hz : z ∈ closedBall (0 : Phase d) R) => (⟨trivial, hz⟩ : (t, z) ∈ univ ×ˢ closedBall (0 : Phase d) R))
    refine hc.congr (Eventually.of_forall fun n z _ => ?_)
    simp only [Function.comp_apply, hPid t ht]

end KineticRiesz.Impl.LaneD.LocalLimit
