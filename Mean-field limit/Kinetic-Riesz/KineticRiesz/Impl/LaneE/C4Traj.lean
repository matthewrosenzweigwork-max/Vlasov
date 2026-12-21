module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# th:main approximation chain, C4.1 node H1.b (part 1): integral Gronwall for two trajectories (source l.5323-5326, eq:cutU)

`traj_dist_int`: two trajectories from the same point at time `0`, the first driven by a `K`-Lipschitz field `V`, the
second by `W` with `‖W - V‖ ≤ δ(t)` along it (`δ` continuous), satisfy `‖ψ t - φ t‖ ≤ e^{Kt} ∫₀ᵗ δ`.
This is the integral (not sup) form needed to close the Gronwall argument of eq:unif. Proof: Mathlib's fencing
theorem `image_norm_le_of_norm_deriv_right_lt_deriv_boundary` against `B = e^{Kx}(η + ∫₀ˣ (δ + η) e^{-Ku})`, `η → 0`.
`traj_dist_int_bwd`: the same for trajectories meeting at the final time `t` (backward characteristics);
`traj_dist_int_mid`: their distance at an intermediate time `v`, `≤ e^{K(t-v)} ∫ᵥᵗ δ` (exit exclusion H1.e).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open Set Filter Topology
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fenced bound for fixed `η > 0`. -/
theorem traj_dist_int_eta {V W : ℝ → E → E} {K : ℝ≥0} {T : ℝ} {φ ψ : ℝ → E} {δ : ℝ → ℝ}
    (hδc : Continuous δ) (hV : ∀ t ∈ Icc 0 T, LipschitzWith K (V t))
    (hφ : ∀ t ∈ Icc 0 T, HasDerivWithinAt φ (V t (φ t)) (Icc 0 T) t)
    (hψ : ∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (W t (ψ t)) (Icc 0 T) t)
    (hδ : ∀ t ∈ Icc 0 T, ‖W t (ψ t) - V t (ψ t)‖ ≤ δ t) (h0 : φ 0 = ψ 0) {η : ℝ} (hη : 0 < η) :
    ∀ t ∈ Icc 0 T, ‖ψ t - φ t‖ ≤
      Real.exp (K * t) * (η + ∫ u in (0 : ℝ)..t, (δ u + η) * Real.exp (-(K * u))) := by
  set g : ℝ → ℝ := fun u => (δ u + η) * Real.exp (-(K * u)) with hg
  have hgc : Continuous g := by fun_prop
  set B : ℝ → ℝ := fun x => Real.exp (K * x) * (η + ∫ u in (0 : ℝ)..x, g u) with hB
  have hBd : ∀ x, HasDerivAt B (K * B x + (δ x + η)) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (K * x)) (Real.exp (K * x) * (K * 1)) x :=
      (Real.hasDerivAt_exp _).comp x ((hasDerivAt_id x).const_mul (K : ℝ))
    have h2 : HasDerivAt (fun x => η + ∫ u in (0 : ℝ)..x, g u) (g x) x :=
      ((hgc.integral_hasStrictDerivAt 0 x).hasDerivAt).const_add η
    convert h1.mul h2 using 1
    simp only [hB, hg]
    have : Real.exp (K * x) * Real.exp (-(K * x)) = 1 := by
      rw [← Real.exp_add]; simp
    linear_combination (-(δ x + η)) * this
  intro t ht
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hfc : ContinuousOn (fun x => ψ x - φ x) (Icc 0 t) := fun x hx =>
    (((hψ x (hsub hx)).sub (hφ x (hsub hx))).continuousWithinAt).mono hsub
  have hf' : ∀ x ∈ Ico 0 t, HasDerivWithinAt (fun x => ψ x - φ x)
      (W x (ψ x) - V x (φ x)) (Ici x) x := fun x hx => by
    have hxT : x ∈ Ico 0 T := ⟨hx.1, lt_of_lt_of_le hx.2 ht.2⟩
    exact ((hψ x (Ico_subset_Icc_self hxT)).sub (hφ x (Ico_subset_Icc_self hxT))).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hxT.2) (Icc_subset_Icc_left hxT.1))
  have ha : ‖ψ 0 - φ 0‖ ≤ B 0 := by simp [hB, h0, hη.le]
  have hbound : ∀ x ∈ Ico 0 t, ‖ψ x - φ x‖ = B x →
      ‖W x (ψ x) - V x (φ x)‖ < K * B x + (δ x + η) := fun x hx hxB => by
    have hxT : x ∈ Icc 0 T := hsub (Ico_subset_Icc_self hx)
    have e1 : W x (ψ x) - V x (φ x) = (W x (ψ x) - V x (ψ x)) + (V x (ψ x) - V x (φ x)) := by abel
    have hL : ‖V x (ψ x) - V x (φ x)‖ ≤ K * ‖ψ x - φ x‖ := by
      have := (hV x hxT).dist_le_mul (ψ x) (φ x)
      simpa [dist_eq_norm] using this
    rw [e1]
    calc ‖(W x (ψ x) - V x (ψ x)) + (V x (ψ x) - V x (φ x))‖
        ≤ ‖W x (ψ x) - V x (ψ x)‖ + ‖V x (ψ x) - V x (φ x)‖ := norm_add_le _ _
      _ ≤ δ x + K * ‖ψ x - φ x‖ := add_le_add (hδ x hxT) hL
      _ < K * B x + (δ x + η) := by rw [hxB]; linarith
  exact image_norm_le_of_norm_deriv_right_lt_deriv_boundary hfc hf' ha hBd hbound
    (right_mem_Icc.2 ht.1)

/-- Integral Gronwall for two trajectories from a common point. -/
theorem traj_dist_int {V W : ℝ → E → E} {K : ℝ≥0} {T : ℝ} {φ ψ : ℝ → E} {δ : ℝ → ℝ}
    (hδc : Continuous δ) (hV : ∀ t ∈ Icc 0 T, LipschitzWith K (V t))
    (hφ : ∀ t ∈ Icc 0 T, HasDerivWithinAt φ (V t (φ t)) (Icc 0 T) t)
    (hψ : ∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (W t (ψ t)) (Icc 0 T) t)
    (hδ : ∀ t ∈ Icc 0 T, ‖W t (ψ t) - V t (ψ t)‖ ≤ δ t) (h0 : φ 0 = ψ 0) :
    ∀ t ∈ Icc 0 T, ‖ψ t - φ t‖ ≤ Real.exp (K * t) * ∫ u in (0 : ℝ)..t, δ u := by
  intro t ht
  have hδ0 : ∀ u ∈ Icc 0 t, 0 ≤ δ u := fun u hu =>
    (norm_nonneg _).trans (hδ u (Icc_subset_Icc le_rfl ht.2 hu))
  have hE : 0 < Real.exp (K * t) := Real.exp_pos _
  have hc : 0 < Real.exp (K * t) * (1 + t) := mul_pos hE (by linarith [ht.1])
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set η := ε / (Real.exp (K * t) * (1 + t)) with hηdef
  have hη : 0 < η := div_pos hε hc
  have h1 := traj_dist_int_eta hδc hV hφ hψ hδ h0 hη t ht
  have hint : ∫ u in (0 : ℝ)..t, (δ u + η) * Real.exp (-(K * u)) ≤
      ∫ u in (0 : ℝ)..t, (δ u + η) := by
    refine intervalIntegral.integral_mono_on ht.1 ((by fun_prop : Continuous fun u =>
        (δ u + η) * Real.exp (-(K * u))).intervalIntegrable 0 t)
      ((by fun_prop : Continuous fun u => δ u + η).intervalIntegrable 0 t) fun u hu => ?_
    have he : Real.exp (-(K * u)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ (K : ℝ) * u := mul_nonneg K.2 hu.1
      linarith
    calc (δ u + η) * Real.exp (-(K * u)) ≤ (δ u + η) * 1 :=
          mul_le_mul_of_nonneg_left he (by linarith [hδ0 u hu])
      _ = δ u + η := mul_one _
  have hsplit : ∫ u in (0 : ℝ)..t, (δ u + η) = (∫ u in (0 : ℝ)..t, δ u) + t * η := by
    rw [intervalIntegral.integral_add (hδc.intervalIntegrable 0 t) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hηc : Real.exp (K * t) * (η * (1 + t)) = ε := by
    have h1t : (1 + t) ≠ 0 := by linarith [ht.1]
    rw [hηdef]; field_simp
  calc ‖ψ t - φ t‖ ≤ Real.exp (K * t) * (η + ∫ u in (0 : ℝ)..t, (δ u + η) * Real.exp (-(K * u))) := h1
    _ ≤ Real.exp (K * t) * (η + ((∫ u in (0 : ℝ)..t, δ u) + t * η)) := by
        rw [← hsplit]; exact mul_le_mul_of_nonneg_left (by linarith) hE.le
    _ = Real.exp (K * t) * (∫ u in (0 : ℝ)..t, δ u) + Real.exp (K * t) * (η * (1 + t)) := by ring
    _ = Real.exp (K * t) * (∫ u in (0 : ℝ)..t, δ u) + ε := by rw [hηc]

/-- Backward form: trajectories meeting at the final time `t`. -/
theorem traj_dist_int_bwd {V W : ℝ → E → E} {K : ℝ≥0} {t : ℝ} {φ ψ : ℝ → E} {δ : ℝ → ℝ}
    (ht : 0 ≤ t) (hδc : Continuous δ) (hV : ∀ u ∈ Icc 0 t, LipschitzWith K (V u))
    (hφ : ∀ u ∈ Icc 0 t, HasDerivWithinAt φ (V u (φ u)) (Icc 0 t) u)
    (hψ : ∀ u ∈ Icc 0 t, HasDerivWithinAt ψ (W u (ψ u)) (Icc 0 t) u)
    (hδ : ∀ u ∈ Icc 0 t, ‖W u (ψ u) - V u (ψ u)‖ ≤ δ u) (ht' : φ t = ψ t) :
    ‖ψ 0 - φ 0‖ ≤ Real.exp (K * t) * ∫ u in (0 : ℝ)..t, δ u := by
  have hmap : MapsTo (fun σ : ℝ => t - σ) (Icc 0 t) (Icc 0 t) := fun σ hσ =>
    ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  have hrefl : ∀ {χ : ℝ → E} {U : ℝ → E → E},
      (∀ u ∈ Icc 0 t, HasDerivWithinAt χ (U u (χ u)) (Icc 0 t) u) →
      ∀ σ ∈ Icc 0 t, HasDerivWithinAt (fun σ => χ (t - σ)) ((fun σ y => -U (t - σ) y) σ (χ (t - σ)))
        (Icc 0 t) σ := by
    intro χ U hχ σ hσ
    have h1 := (hχ (t - σ) (hmap hσ)).scomp σ (((hasDerivAt_id σ).const_sub t).hasDerivWithinAt) hmap
    simpa [Function.comp_def] using h1
  have hV' : ∀ σ ∈ Icc 0 t, LipschitzWith K ((fun σ y => -V (t - σ) y) σ) := fun σ hσ =>
    LipschitzWith.of_dist_le_mul fun x y => by
      simp only [dist_neg_neg]; exact (hV (t - σ) (hmap hσ)).dist_le_mul x y
  have h := traj_dist_int (V := fun σ y => -V (t - σ) y) (W := fun σ y => -W (t - σ) y) (K := K)
    (T := t) (φ := fun σ => φ (t - σ)) (ψ := fun σ => ψ (t - σ)) (δ := fun σ => δ (t - σ))
    (hδc.comp (continuous_const.sub continuous_id)) hV' (hrefl hφ) (hrefl hψ)
    (fun σ hσ => by
      have := hδ (t - σ) (hmap hσ)
      rw [← norm_neg] at this
      simpa [neg_sub, sub_neg_eq_add, add_comm, sub_eq_add_neg] using this)
    (by simp [ht']) t ⟨ht, le_rfl⟩
  have hI : ∫ u in (0 : ℝ)..t, δ (t - u) = ∫ u in (0 : ℝ)..t, δ u := by
    rw [intervalIntegral.integral_comp_sub_left (fun u => δ u) t]; simp
  simpa [hI] using h

/-- Trajectories meeting at the final time `t` are `e^{K(t-v)} ∫ᵥᵗ δ` close at every intermediate time `v`. -/
theorem traj_dist_int_mid {V W : ℝ → E → E} {K : ℝ≥0} {t v : ℝ} {φ ψ : ℝ → E} {δ : ℝ → ℝ}
    (hv : v ∈ Icc 0 t) (hδc : Continuous δ) (hV : ∀ u ∈ Icc 0 t, LipschitzWith K (V u))
    (hφ : ∀ u ∈ Icc 0 t, HasDerivWithinAt φ (V u (φ u)) (Icc 0 t) u)
    (hψ : ∀ u ∈ Icc 0 t, HasDerivWithinAt ψ (W u (ψ u)) (Icc 0 t) u)
    (hδ : ∀ u ∈ Icc 0 t, ‖W u (ψ u) - V u (ψ u)‖ ≤ δ u) (ht' : φ t = ψ t) :
    ‖ψ v - φ v‖ ≤ Real.exp (K * (t - v)) * ∫ u in v..t, δ u := by
  have hT : 0 ≤ t - v := by linarith [hv.2]
  have hmap : MapsTo (fun σ : ℝ => v + σ) (Icc 0 (t - v)) (Icc 0 t) := fun σ hσ =>
    ⟨by linarith [hv.1, hσ.1], by linarith [hσ.2]⟩
  have hshift : ∀ {χ : ℝ → E} {U : ℝ → E → E},
      (∀ u ∈ Icc 0 t, HasDerivWithinAt χ (U u (χ u)) (Icc 0 t) u) →
      ∀ σ ∈ Icc 0 (t - v), HasDerivWithinAt (fun σ => χ (v + σ))
        ((fun σ y => U (v + σ) y) σ (χ (v + σ))) (Icc 0 (t - v)) σ := by
    intro χ U hχ σ hσ
    have h1 := (hχ (v + σ) (hmap hσ)).scomp σ (((hasDerivAt_id σ).const_add v).hasDerivWithinAt) hmap
    simpa [Function.comp_def] using h1
  have h := traj_dist_int_bwd (V := fun σ y => V (v + σ) y) (W := fun σ y => W (v + σ) y) (K := K)
    (t := t - v) (φ := fun σ => φ (v + σ)) (ψ := fun σ => ψ (v + σ)) (δ := fun σ => δ (v + σ)) hT
    (hδc.comp (continuous_const.add continuous_id)) (fun σ hσ => hV (v + σ) (hmap hσ))
    (hshift hφ) (hshift hψ) (fun σ hσ => hδ (v + σ) (hmap hσ))
    (by simp only [add_sub_cancel]; exact ht')
  have hI : ∫ σ in (0 : ℝ)..(t - v), δ (v + σ) = ∫ u in v..t, δ u := by
    rw [intervalIntegral.integral_comp_add_left (fun u => δ u) v]; simp
  simpa [hI] using h

end KineticRiesz.Impl.LaneE.C4
