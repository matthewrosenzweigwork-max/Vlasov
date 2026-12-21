module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.ProjIcc
public import KineticRiesz.LaneG.PerturbBarrier

/-!
# th:failure (iv), node Fiv5e-tide (chart-independent part): integrating the tidal variation (source l.6615-6645)

"The derivative of the internal acceleration with respect to `C_l` is a matrix times `∂_{C_l}Y`, with bound `M` on
the matrix. By eq:tide and the integral estimate in the proof of lem:perturb, applied with source bounded by
`C_δ h/N`, the derivative of `Y` is bounded by `C_δ t² h/N`. Its contribution through the internal force to the
velocity derivative is `o_δ(h²/N)`, since `h⁻¹ ∫_0^h t² M(t) dt = o(1)` ... Integration once more costs at most `h`."

`tide_ode`: `u = ∂Y`, `u' = ∂Y'`, `u'' = a` on `[0,h]`, `u(0) = u'(0) = 0`, and `‖a - g‖ ≤ M ‖u‖ + η` with the tide
`g` (`‖g‖ ≤ G`) and the internal coefficient `M` satisfying the lem:perturb barrier condition. Then, with
`C_u = 2 (G + η) e^{K/2}` (G's staged `second_order_family`, `ι = Unit`, `L = 0`):
* `‖u(t)‖ ≤ C_u t²`;
* `‖u'(h) - ∫_0^h g‖ ≤ C_u ∫_0^h t² M + η h`;
* `‖u(h) - ∫_0^h (h - t) g‖ ≤ h (C_u ∫_0^h t² M + η h)`.
UNCONDITIONAL. Proof-internal helper for th:failure; no frozen statement.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneD.Fiv5

open Set Filter Topology MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem tide_ode {u u' a g : ℝ → E} {M : ℝ → ℝ} {h K τ η G : ℝ}
    (hh : 0 ≤ h) (hK : 0 ≤ K) (hτ : 0 < τ) (hη : 0 ≤ η) (hG : 0 ≤ G)
    (hu : ∀ t ∈ Icc 0 h, HasDerivWithinAt u (u' t) (Icc 0 h) t)
    (hu' : ∀ t ∈ Icc 0 h, HasDerivWithinAt u' (a t) (Icc 0 h) t)
    (hu0 : u 0 = 0) (hu'0 : u' 0 = 0)
    (hM0 : ∀ t ∈ Icc 0 h, 0 ≤ M t) (hMc : ContinuousOn M (Icc 0 h))
    (hMt : ∀ t ∈ Icc 0 h, t ^ 2 * M t ≤ 1 / 4 + K * t ^ 2 * τ ^ 2 / (τ ^ 2 + t ^ 2) ^ 2)
    (hgc : ContinuousOn g (Icc 0 h)) (hg : ∀ t ∈ Icc 0 h, ‖g t‖ ≤ G)
    (ha : ∀ t ∈ Icc 0 h, ‖a t - g t‖ ≤ M t * ‖u t‖ + η) :
    (∀ t ∈ Icc 0 h, ‖u t‖ ≤ 2 * (G + η) * Real.exp (K / 2) * t ^ 2) ∧
    ‖u' h - ∫ t in (0 : ℝ)..h, g t‖ ≤
      2 * (G + η) * Real.exp (K / 2) * (∫ t in (0 : ℝ)..h, t ^ 2 * M t) + η * h ∧
    ‖u h - ∫ t in (0 : ℝ)..h, (h - t) • g t‖ ≤
      h * (2 * (G + η) * Real.exp (K / 2) * (∫ t in (0 : ℝ)..h, t ^ 2 * M t) + η * h) := by
  -- (1) the barrier bound for `u`
  obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn hMc
  have hsof := KineticRiesz.Impl.LaneG.Perturb.second_order_family (ι := Unit) (e := fun _ => u) (ε := fun _ => u') (ε' := fun _ => a)
    (T := h) (A := G + η) (L := 0) (K := K) (Mmax := Mb) (η := 1) (M := fun _ => M) (τ := fun _ => τ)
    (by positivity) hK le_rfl (fun _ => hτ) one_pos (fun _ => hu) (fun _ => hu') (fun _ => hu0)
    (fun _ => hu'0) (fun _ => hM0) (fun _ t ht => (le_abs_self _).trans (hMb t ht)) (fun _ => hMt)
    (by rw [zero_mul, zero_mul]; norm_num)
    (fun t ht _ _ R _ => by
      have ht' : t ∈ Icc 0 h := Ico_subset_Icc_self ht
      calc ‖a t‖ = ‖g t + (a t - g t)‖ := by rw [add_sub_cancel]
        _ ≤ ‖g t‖ + ‖a t - g t‖ := norm_add_le _ _
        _ ≤ G + (M t * ‖u t‖ + η) := add_le_add (hg t ht') (ha t ht')
        _ = G + η + M t * ‖u t‖ + 0 * R := by ring)
  set Cu := 2 * (G + η) * Real.exp (K / 2) with hCu
  have hCu0 : 0 ≤ Cu := by positivity
  have hub : ∀ t ∈ Icc 0 h, ‖u t‖ ≤ Cu * t ^ 2 := fun t ht => (hsof () t ht).1
  refine ⟨hub, ?_⟩
  -- (2) continuous extensions
  set gh : ℝ → E := fun t => g (projIcc 0 h hh t) with hghdef
  set Mh : ℝ → ℝ := fun t => M (projIcc 0 h hh t) with hMhdef
  have hgh : Continuous gh :=
    hgc.comp_continuous (continuous_subtype_val.comp continuous_projIcc) (fun t => (projIcc 0 h hh t).2)
  have hMh : Continuous Mh :=
    hMc.comp_continuous (continuous_subtype_val.comp continuous_projIcc) (fun t => (projIcc 0 h hh t).2)
  have hgeq : ∀ t ∈ Icc 0 h, gh t = g t := fun t ht => by simp only [hghdef, projIcc_of_mem hh ht]
  have hMeq : ∀ t ∈ Icc 0 h, Mh t = M t := fun t ht => by simp only [hMhdef, projIcc_of_mem hh ht]
  set b : ℝ → ℝ := fun t => Cu * (t ^ 2 * Mh t) + η with hbdef
  have hb : Continuous b := by simp only [hbdef]; fun_prop
  set B : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, b s with hBdef
  have hB : ∀ t, HasDerivAt B (b t) t := fun t => (hb.integral_hasStrictDerivAt 0 t).hasDerivAt
  set G1 : ℝ → E := fun t => ∫ s in (0 : ℝ)..t, gh s with hG1def
  have hG1 : ∀ t, HasDerivAt G1 (gh t) t := fun t => (hgh.integral_hasStrictDerivAt 0 t).hasDerivAt
  have huIcc : uIcc (0 : ℝ) h = Icc 0 h := uIcc_of_le hh
  have hint_g : (∫ t in (0 : ℝ)..h, g t) = G1 h :=
    intervalIntegral.integral_congr (fun t ht => by rw [huIcc] at ht; exact (hgeq t ht).symm)
  have hb0 : ∀ t ∈ Icc 0 h, 0 ≤ b t := fun t ht => by
    simp only [hbdef, hMeq t ht]; have := hM0 t ht; positivity
  have hBh : B h = Cu * (∫ t in (0 : ℝ)..h, t ^ 2 * M t) + η * h := by
    have h1 : (∫ t in (0 : ℝ)..h, t ^ 2 * M t) = ∫ t in (0 : ℝ)..h, t ^ 2 * Mh t :=
      intervalIntegral.integral_congr (fun t ht => by rw [huIcc] at ht; simp only [hMeq t ht])
    rw [h1]
    simp only [hBdef, hbdef]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun t => Cu * (t ^ 2 * Mh t)).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hBmono : ∀ t ∈ Icc 0 h, B t ≤ B h := fun t ht => by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := t) (c := h) (μ := volume)
      (hb.intervalIntegrable _ _) (hb.intervalIntegrable _ _)
    have hnn : 0 ≤ ∫ s in t..h, b s :=
      intervalIntegral.integral_nonneg ht.2 (fun s hs => hb0 s ⟨ht.1.trans hs.1, hs.2⟩)
    simp only [hBdef]; linarith
  have hnhds : ∀ x ∈ Ico 0 h, Icc 0 h ∈ 𝓝[Ici x] x := fun x hx =>
    mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc_left hx.1)
  -- (3) the velocity comparison
  have hφ : ∀ x ∈ Icc 0 h, ‖u' x - G1 x‖ ≤ B x := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f' := fun x => a x - gh x)
      (fun x hx => ((hu' x hx).continuousWithinAt).sub (hG1 x).continuousAt.continuousWithinAt)
      (fun x hx => ((hu' x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin (hnhds x hx)).sub
        (hG1 x).hasDerivWithinAt) ?_ hB ?_
    · simp [hBdef, hG1def, hu'0]
    · intro x hx
      have hx' : x ∈ Icc 0 h := Ico_subset_Icc_self hx
      rw [hgeq x hx']
      calc ‖a x - g x‖ ≤ M x * ‖u x‖ + η := ha x hx'
        _ ≤ M x * (Cu * x ^ 2) + η := by gcongr; exact hM0 x hx'; exact hub x hx'
        _ = b x := by simp only [hbdef, hMeq x hx']; ring
  refine ⟨?_, ?_⟩
  · rw [hint_g, ← hBh]; exact hφ h ⟨hh, le_rfl⟩
  -- (4) the position comparison
  set G2 : ℝ → E := fun t => ∫ s in (0 : ℝ)..t, s • gh s with hG2def
  have hG2 : ∀ t, HasDerivAt G2 (t • gh t) t := fun t =>
    ((continuous_id.smul hgh).integral_hasStrictDerivAt 0 t).hasDerivAt
  set ψ : ℝ → E := fun t => u t - (t • G1 t - G2 t) with hψdef
  have hψ' : ∀ t ∈ Icc 0 h, HasDerivWithinAt ψ (u' t - (t • gh t + (1 : ℝ) • G1 t - t • gh t)) (Icc 0 h) t :=
    fun t ht => (hu t ht).sub ((((hasDerivAt_id t).smul (hG1 t)).sub (hG2 t)).hasDerivWithinAt)
  have hψb : ∀ t ∈ Ico 0 h, ‖u' t - (t • gh t + (1 : ℝ) • G1 t - t • gh t)‖ ≤ B h := fun t ht => by
    rw [one_smul, add_sub_cancel_left]
    exact (hφ t (Ico_subset_Icc_self ht)).trans (hBmono t (Ico_subset_Icc_self ht))
  have key := norm_image_sub_le_of_norm_deriv_le_segment' hψ' hψb h ⟨hh, le_rfl⟩
  have hψ0 : ψ 0 = 0 := by simp [hψdef, hG1def, hG2def, hu0]
  have hident : (∫ t in (0 : ℝ)..h, (h - t) • g t) = h • G1 h - G2 h := by
    have h1 : (∫ t in (0 : ℝ)..h, (h - t) • g t) = ∫ t in (0 : ℝ)..h, (h • gh t - t • gh t) :=
      intervalIntegral.integral_congr (fun t ht => by
        rw [huIcc] at ht; simp only [hgeq t ht, sub_smul])
    have hI1 : IntervalIntegrable (fun t : ℝ => h • gh t) volume 0 h :=
      (by fun_prop : Continuous fun t : ℝ => h • gh t).intervalIntegrable _ _
    have hI2 : IntervalIntegrable (fun t : ℝ => t • gh t) volume 0 h :=
      (by fun_prop : Continuous fun t : ℝ => t • gh t).intervalIntegrable _ _
    have h2 := intervalIntegral.integral_sub hI1 hI2
    have h3 : (∫ t in (0 : ℝ)..h, h • gh t) = h • ∫ t in (0 : ℝ)..h, gh t := intervalIntegral.integral_smul h _
    rw [h1, h2, h3]
  rw [hψ0, sub_zero] at key
  rw [hident, ← hBh]
  calc ‖u h - (h • G1 h - G2 h)‖ = ‖ψ h‖ := rfl
    _ ≤ B h * (h - 0) := key
    _ = h * B h := by ring

end KineticRiesz.Impl.LaneD.Fiv5
