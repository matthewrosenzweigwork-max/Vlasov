module

public import KineticRiesz.Impl.LaneD.LocalLimitInterp
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# lem:local, node L5 (ε → 0), part F: convergence of all derivatives (lane F)

Source: proof of lem:local, l.9776-9785 ("a subsequence converges locally uniformly with all phase
derivatives").

`tendstoUniformlyOn_iteratedFDeriv`. Let `f n t` be `C^∞` in `z`, with every derivative bounded
uniformly in `n` and `t ∈ I`. Suppose `f n` converges to `w` uniformly on `I × closedBall 0 R` for
every `R`. Then:
- every `w t` (`t ∈ I`) is `C^∞`;
- `D^j (f n t) → D^j (w t)` uniformly on `I × closedBall 0 R`, for every `j` and `R`.

Steps:
- uniform Cauchy at every order (interpolation, `norm_iteratedFDeriv_succ_le_interp`);
- limits by completeness;
- identification through `hasFDerivAt_of_tendstoUniformlyOn`.

Proof-internal helper; no frozen statement.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneD.LocalLimit

open Set Metric Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_iteratedFDeriv_zero_sub' (Y A : E → ℝ) (x : E) :
    ‖iteratedFDeriv ℝ 0 Y x - iteratedFDeriv ℝ 0 A x‖ = ‖Y x - A x‖ := by
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    Function.comp_apply, ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]

theorem fderiv_iteratedFDeriv_eq (g : E → ℝ) (j : ℕ) (y : E) :
    fderiv ℝ (iteratedFDeriv ℝ j g) y =
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) ℝ
        (iteratedFDeriv ℝ (j + 1) g y) := by
  rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]

/-- All derivatives converge, uniformly on `I × closedBall 0 R`, and the limit slices are `C^∞`. -/
theorem tendstoUniformlyOn_iteratedFDeriv {I : Set ℝ} {f : ℕ → ℝ → E → ℝ} {w : ℝ → E → ℝ}
    (hs : ∀ n, ∀ t ∈ I, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f n t))
    (hb : ∀ j : ℕ, ∃ C : ℝ, ∀ n, ∀ t ∈ I, ∀ z, ‖iteratedFDeriv ℝ j (f n t) z‖ ≤ C)
    (h0 : ∀ R : ℝ, TendstoUniformlyOn (fun n (p : ℝ × E) => f n p.1 p.2) (fun p => w p.1 p.2)
      atTop (I ×ˢ closedBall 0 R)) :
    (∀ t ∈ I, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (w t)) ∧
      ∀ (j : ℕ) (R : ℝ), TendstoUniformlyOn
        (fun n (p : ℝ × E) => iteratedFDeriv ℝ j (f n p.1) p.2)
        (fun p => iteratedFDeriv ℝ j (w p.1) p.2) atTop (I ×ˢ closedBall 0 R) := by
  have hN : ∀ i : ℕ, ((i : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun i =>
    WithTop.coe_le_coe.2 le_top
  have hdif : ∀ n, ∀ t ∈ I, ∀ i : ℕ, Differentiable ℝ (iteratedFDeriv ℝ i (f n t)) :=
    fun n t ht i => (hs n t ht).differentiable_iteratedFDeriv
      (by exact_mod_cast WithTop.coe_lt_coe.2 (ENat.natCast_lt_top i))
  -- Step 1: uniform Cauchy at every order
  have hC : ∀ (j : ℕ) (R : ℝ), UniformCauchySeqOn
      (fun n (p : ℝ × E) => iteratedFDeriv ℝ j (f n p.1) p.2) atTop (I ×ˢ closedBall 0 R) := by
    intro j
    induction j with
    | zero =>
      intro R
      have h := (h0 R).uniformCauchySeqOn
      rw [Metric.uniformCauchySeqOn_iff] at h ⊢
      intro ε hε
      obtain ⟨N, hN'⟩ := h ε hε
      refine ⟨N, fun m hm n hn p hp => ?_⟩
      rw [dist_eq_norm, norm_iteratedFDeriv_zero_sub', ← dist_eq_norm]
      exact hN' m hm n hn p hp
    | succ j ih =>
      intro R
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      obtain ⟨C, hCb⟩ := hb (j + 2)
      obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * |C| := ⟨_, rfl⟩
      have hM0 : 0 ≤ M := by rw [hM]; positivity
      obtain ⟨h, hh⟩ : ∃ h : ℝ, h = min 1 (ε / (4 * (M + 1))) := ⟨_, rfl⟩
      have hh0 : 0 < h := by rw [hh]; exact lt_min one_pos (by positivity)
      have hh1 : h ≤ 1 := by rw [hh]; exact min_le_left _ _
      have hhε : M * h ≤ ε / 4 := by
        have : h ≤ ε / (4 * (M + 1)) := by rw [hh]; exact min_le_right _ _
        calc M * h ≤ (M + 1) * (ε / (4 * (M + 1))) :=
              mul_le_mul (by linarith) this hh0.le (by linarith)
          _ = ε / 4 := by field_simp
      have hδ : 0 < ε * h / 8 := by positivity
      obtain ⟨N, hN'⟩ := Metric.uniformCauchySeqOn_iff.1 (ih (R + 1)) _ hδ
      refine ⟨N, fun m hm n hn p hp => ?_⟩
      obtain ⟨t, z⟩ := p
      obtain ⟨ht, hz⟩ := hp
      have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f m t - f n t) := (hs m t ht).sub (hs n t ht)
      have hsub : ∀ (i : ℕ) x, iteratedFDeriv ℝ i (f m t - f n t) x =
          iteratedFDeriv ℝ i (f m t) x - iteratedFDeriv ℝ i (f n t) x := fun i x =>
        iteratedFDeriv_sub_apply ((hs m t ht).contDiffAt.of_le (hN i))
          ((hs n t ht).contDiffAt.of_le (hN i))
      have key := norm_iteratedFDeriv_succ_le_interp hg j (z := z) (S := ε * h / 8) hh0 hM0
        (fun x hx => by
          rw [hsub]
          have hx' : x ∈ closedBall (0 : E) (R + 1) := by
            rw [mem_closedBall, dist_zero_right]
            have h1 := mem_closedBall.1 hx
            have h2 := mem_closedBall.1 hz
            rw [dist_eq_norm] at h1
            rw [dist_zero_right] at h2
            calc ‖x‖ = ‖(x - z) + z‖ := by rw [sub_add_cancel]
              _ ≤ ‖x - z‖ + ‖z‖ := norm_add_le _ _
              _ ≤ R + 1 := by linarith
          have := hN' m hm n hn (t, x) ⟨ht, hx'⟩
          rw [dist_eq_norm] at this
          exact this.le)
        (fun x _ => by
          rw [hsub]
          calc _ ≤ ‖iteratedFDeriv ℝ (j + 2) (f m t) x‖ + ‖iteratedFDeriv ℝ (j + 2) (f n t) x‖ :=
                norm_sub_le _ _
            _ ≤ C + C := add_le_add (hCb m t ht x) (hCb n t ht x)
            _ ≤ M := by rw [hM]; linarith [le_abs_self C])
      rw [hsub] at key
      rw [dist_eq_norm]
      calc _ ≤ 2 * (ε * h / 8) / h + M * h := key
        _ = ε / 4 + M * h := by field_simp; ring
        _ < ε := by linarith
  -- Step 2: limits
  have hlim : ∀ (j : ℕ) (p : ℝ × E), ∃ y : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℝ,
      p.1 ∈ I → Tendsto (fun n => iteratedFDeriv ℝ j (f n p.1) p.2) atTop (𝓝 y) := by
    intro j p
    by_cases hp : p.1 ∈ I
    · obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete ((hC j ‖p.2‖).cauchySeq
        (show p ∈ I ×ˢ closedBall (0 : E) ‖p.2‖ from ⟨hp, by rw [mem_closedBall, dist_zero_right]⟩))
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose g hg using hlim
  have hTU : ∀ (j : ℕ) (R : ℝ), TendstoUniformlyOn
      (fun n (p : ℝ × E) => iteratedFDeriv ℝ j (f n p.1) p.2) (g j) atTop
      (I ×ˢ closedBall 0 R) := fun j R =>
    (hC j R).tendstoUniformlyOn_of_tendsto fun p hp => hg j p hp.1
  -- Step 3: identification
  have hid : ∀ j : ℕ, ∀ t ∈ I, ∀ z, g j (t, z) = iteratedFDeriv ℝ j (w t) z := by
    intro j
    induction j with
    | zero =>
      intro t ht z
      have h1 := hg 0 (t, z) ht
      have h2 : Tendsto (fun n => iteratedFDeriv ℝ 0 (f n t) z) atTop
          (𝓝 (iteratedFDeriv ℝ 0 (w t) z)) := by
        simp_rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
        exact ((continuousMultilinearCurryFin0 ℝ E ℝ).symm.continuous.tendsto _).comp
          ((h0 ‖z‖).tendsto_at (show (t, z) ∈ I ×ˢ closedBall (0 : E) ‖z‖ from
            ⟨ht, by rw [mem_closedBall, dist_zero_right]⟩))
      exact tendsto_nhds_unique h1 h2
    | succ j ih =>
      intro t ht z
      set Lq := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) ℝ
      have hzs : z ∈ ball (0 : E) (‖z‖ + 1) := by
        rw [mem_ball, dist_zero_right]; linarith
      have hf' : TendstoUniformlyOn (fun n x => fderiv ℝ (iteratedFDeriv ℝ j (f n t)) x)
          (fun x => Lq (g (j + 1) (t, x))) atTop (ball 0 (‖z‖ + 1)) := by
        have h1 := ((hTU (j + 1) (‖z‖ + 1)).comp (fun x : E => (t, x))).mono
          (show ball (0 : E) (‖z‖ + 1) ⊆ (fun x : E => (t, x)) ⁻¹' (I ×ˢ closedBall 0 (‖z‖ + 1)) from
            fun x hx => ⟨ht, ball_subset_closedBall hx⟩)
        have h2 := Lq.isometry.uniformContinuous.comp_tendstoUniformlyOn h1
        refine h2.congr (Eventually.of_forall fun n x _ => ?_)
        exact (fderiv_iteratedFDeriv_eq (f n t) j x).symm
      have hder := hasFDerivAt_of_tendstoUniformlyOn (f := fun n x => iteratedFDeriv ℝ j (f n t) x)
        (g := fun x => g j (t, x)) isOpen_ball hf'
        (fun n x _ => (hdif n t ht j x).hasFDerivAt)
        (fun x _ => hg j (t, x) ht) hzs
      have he : (fun x => g j (t, x)) = iteratedFDeriv ℝ j (w t) := funext fun x => ih t ht x
      rw [he] at hder
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hder.fderiv,
        LinearIsometryEquiv.symm_apply_apply]
  have hdw : ∀ t ∈ I, ∀ j : ℕ, Differentiable ℝ (iteratedFDeriv ℝ j (w t)) := by
    intro t ht j z
    set Lq := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) ℝ
    have hzs : z ∈ ball (0 : E) (‖z‖ + 1) := by
      rw [mem_ball, dist_zero_right]; linarith
    have hf' : TendstoUniformlyOn (fun n x => fderiv ℝ (iteratedFDeriv ℝ j (f n t)) x)
        (fun x => Lq (g (j + 1) (t, x))) atTop (ball 0 (‖z‖ + 1)) := by
      have h1 := ((hTU (j + 1) (‖z‖ + 1)).comp (fun x : E => (t, x))).mono
        (show ball (0 : E) (‖z‖ + 1) ⊆ (fun x : E => (t, x)) ⁻¹' (I ×ˢ closedBall 0 (‖z‖ + 1)) from
          fun x hx => ⟨ht, ball_subset_closedBall hx⟩)
      have h2 := Lq.isometry.uniformContinuous.comp_tendstoUniformlyOn h1
      refine h2.congr (Eventually.of_forall fun n x _ => ?_)
      exact (fderiv_iteratedFDeriv_eq (f n t) j x).symm
    have hder := hasFDerivAt_of_tendstoUniformlyOn (f := fun n x => iteratedFDeriv ℝ j (f n t) x)
      (g := fun x => g j (t, x)) isOpen_ball hf'
      (fun n x _ => (hdif n t ht j x).hasFDerivAt)
      (fun x _ => hg j (t, x) ht) hzs
    have he : (fun x => g j (t, x)) = iteratedFDeriv ℝ j (w t) := funext fun x => hid j t ht x
    rw [he] at hder
    exact hder.differentiableAt
  refine ⟨fun t ht => contDiff_of_differentiable_iteratedFDeriv fun m _ => hdw t ht m,
    fun j R => (hTU j R).congr_right fun p hp => ?_⟩
  exact hid j p.1 hp.1 p.2

end KineticRiesz.Impl.LaneD.LocalLimit
