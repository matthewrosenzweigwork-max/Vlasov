module

public import KineticRiesz.Impl.LaneA.ThClassBetween

/-!
# th:class TC-18b/c piece 4a (author A): within-grid Taylor coefficients (source l.4780-4821)

- `anorm_series_pair_le`: if `F(γ) = ∑ₙ Lₙ(u(γ)ⁿ)`, `F'(γ) = ∑ₙ L'ₙ(u'(γ)ⁿ)` with `‖Lₙ‖, ‖L'ₙ‖ ≤ Aκⁿ`,
  `‖Lₙ - L'ₙ‖ ≤ Aκⁿ δ`, `|u|_{ρ,0}, |u'|_{ρ,0} ≤ M` and `2dκM ≤ 1`, then
  `|(F - L₀) - (F' - L'₀)|_{ρ,0} ≤ 2AδdκM + 4Adκ|u - u'|_{ρ,0}` (source l.4806-4815, telescoping).
- `Kc s q hq P n = (n!)⁻¹ D^n K_s(P)` (through `Bm` with `x' = 0`), `hasSum_Kc` (Taylor series of `K_s` at `P`),
  `norm_Kc_le`, `norm_Kc_sub_le`: Cauchy's inequalities on uniform balls, `|c_γ(P)| ≤ C^{j+1}`,
  `|c_γ(P) - c_γ(P')| ≤ C^{j+1}|P - P'|` (source l.4797-4802), for `|P|, |P'| ≥ c₀`.
-/

set_option autoImplicit false

@[expose] public section

open Finset Complex Metric

namespace KineticRiesz.Impl.LaneA.ThClassWithin

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneA.ThClassSubmult KineticRiesz.Impl.LaneA.ThClassTaylor
  KineticRiesz.Impl.LaneA.ThClassStrip KineticRiesz.Impl.LaneA.ThClassBetween

variable {d q : ℕ}

/-! ### 1. Abstract series bound -/

theorem anorm_series_pair_le {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (L L' : (n : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin n => Pos d) (Pos d))
    (u u' F F' : GridIdx S → Pos d)
    (hF : ∀ γ, HasSum (fun n => L n (fun _ => u γ)) (F γ))
    (hF' : ∀ γ, HasSum (fun n => L' n (fun _ => u' γ)) (F' γ))
    {A κ δ M : ℝ} (hA : 0 ≤ A) (hκ : 0 ≤ κ) (hδ : 0 ≤ δ)
    (hL' : ∀ n, ‖L' n‖ ≤ A * κ ^ n) (hLL : ∀ n, ‖L n - L' n‖ ≤ A * κ ^ n * δ)
    (hu : anorm ρ 0 u ≤ M) (hu' : anorm ρ 0 u' ≤ M) (ht : 2 * (d * κ * M) ≤ 1) :
    anorm ρ 0 (fun γ => (F γ - L 0 (fun _ => u γ)) - (F' γ - L' 0 (fun _ => u' γ))) ≤
      2 * A * δ * (d * κ * M) + 4 * A * (d * κ) * anorm ρ 0 (fun γ => u γ - u' γ) := by
  have hM : 0 ≤ M := (anorm_nonneg _ _ _).trans hu
  set t : ℝ := d * κ * M with htdef
  set D : ℝ := anorm ρ 0 (fun γ => u γ - u' γ) with hDdef
  have ht0 : 0 ≤ t := by positivity
  have ht2 : t ≤ 1 / 2 := by linarith
  have hD0 : 0 ≤ D := anorm_nonneg _ _ _
  set g : ℕ → GridIdx S → Pos d := fun n γ =>
    L (n + 1) (fun _ => u γ) - L' (n + 1) (fun _ => u' γ) with hgdef
  have hg : ∀ γ, HasSum (fun n => g n γ)
      ((F γ - L 0 (fun _ => u γ)) - (F' γ - L' 0 (fun _ => u' γ))) := by
    intro γ
    have h := (hasSum_nat_add_iff' 1).2 ((hF γ).sub (hF' γ))
    simp only [Finset.sum_range_one] at h
    convert h using 1
    abel
  set c : ℕ → ℝ := fun n => A * δ * t * ((1 : ℝ) / 2) ^ n +
    A * (d * κ) * D * ((n : ℝ) * ((1 : ℝ) / 2) ^ n + ((1 : ℝ) / 2) ^ n) with hcdef
  have hcs : HasSum c (A * δ * t * 2 + A * (d * κ) * D * (((1 : ℝ) / 2) / (1 - (1 : ℝ) / 2) ^ 2 + 2)) := by
    have h1 := hasSum_geometric_two
    have h2 := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := (1 : ℝ) / 2) (by norm_num)
    exact (h1.mul_left (A * δ * t)).add ((h2.add h1).mul_left (A * (d * κ) * D))
  have hterm : ∀ n, anorm ρ 0 (g n) ≤ c n := by
    intro n
    have e : g n = fun γ => (L (n + 1) - L' (n + 1)) (fun _ => u γ) +
        (L' (n + 1) (fun _ => u γ) - L' (n + 1) (fun _ => u' γ)) := by
      funext γ
      simp only [hgdef, sub_apply]
      abel
    have hun : anorm ρ 0 u ^ (n + 1) ≤ M ^ (n + 1) := pow_le_pow_left₀ (anorm_nonneg _ _ _) hu _
    have htn : t ^ n ≤ ((1 : ℝ) / 2) ^ n := pow_le_pow_left₀ ht0 ht2 _
    rw [e]
    calc anorm ρ 0 (fun γ => (L (n + 1) - L' (n + 1)) (fun _ => u γ) +
          (L' (n + 1) (fun _ => u γ) - L' (n + 1) (fun _ => u' γ)))
        ≤ anorm ρ 0 (fun γ => (L (n + 1) - L' (n + 1)) (fun _ => u γ)) +
            anorm ρ 0 (fun γ => L' (n + 1) (fun _ => u γ) - L' (n + 1) (fun _ => u' γ)) :=
          anorm_add_le _ _ _ _
      _ ≤ (d : ℝ) ^ (n + 1) * ‖L (n + 1) - L' (n + 1)‖ * anorm ρ 0 u ^ (n + 1) +
            (d : ℝ) ^ (n + 1) * ‖L' (n + 1)‖ * ((n + 1 : ℕ) * M ^ (n + 1 - 1) * D) :=
          add_le_add (anorm_multilinear_le hS hρ _ u) (anorm_multilinear_sub_le hS hρ _ u u' hu hu')
      _ ≤ (d : ℝ) ^ (n + 1) * (A * κ ^ (n + 1) * δ) * M ^ (n + 1) +
            (d : ℝ) ^ (n + 1) * (A * κ ^ (n + 1)) * ((n + 1 : ℕ) * M ^ (n + 1 - 1) * D) := by
          have hdn : (0 : ℝ) ≤ (d : ℝ) ^ (n + 1) := by positivity
          refine add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (hLL _) hdn) hun
            (pow_nonneg (anorm_nonneg _ _ _) _) (by positivity))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hL' _) hdn) (by positivity))
      _ = A * δ * t * t ^ n + A * (d * κ) * D * (((n : ℝ) + 1) * t ^ n) := by
          rw [htdef, Nat.add_sub_cancel]; push_cast; ring
      _ ≤ A * δ * t * ((1 : ℝ) / 2) ^ n + A * (d * κ) * D * (((n : ℝ) + 1) * ((1 : ℝ) / 2) ^ n) := by
          have h1 : (0 : ℝ) ≤ A * δ * t := by positivity
          have h2 : (0 : ℝ) ≤ A * (d * κ) * D := by positivity
          have h3 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
          exact add_le_add (mul_le_mul_of_nonneg_left htn h1)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htn h3) h2)
      _ = c n := by rw [hcdef]; ring
  have hmain := anorm_le_of_hasSum ρ g _ hg c hterm hcs.summable
  rw [hcs.tsum_eq] at hmain
  refine hmain.trans (le_of_eq ?_)
  norm_num
  ring

/-! ### 2. Taylor coefficients of `K_s` at `P` -/

theorem planeRotation_zero_vec (hq : 2 * q ≤ d) (α : Fin q → ℝ) : planeRotation q hq α (0 : Pos d) = 0 := by
  ext i; simp only [planeRotation, PiLp.toLp_apply, WithLp.ofLp_zero, Pi.zero_apply]; split_ifs <;> simp

theorem cι_zero : cι (0 : Pos d) = 0 := by funext i; simp [cι]

theorem cRot_zero_vec (hq : 2 * q ≤ d) (ζ : Fin q → ℂ) : cRot q hq ζ (0 : Fin d → ℂ) = 0 := by
  funext i; simp only [cRot, Pi.zero_apply]; split_ifs <;> simp

/-- `(n!)⁻¹ D^n K_s(P)` as the `(u,0)`-restriction of `Bm` with `x' = 0`. -/
noncomputable def Kc (s : ℝ) (hq : 2 * q ≤ d) (P : Pos d) (n : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => Pos d) (Pos d) :=
  ((n.factorial : ℝ))⁻¹ • (Bm s q hq P 0 n 0).compContinuousLinearMap
    (fun _ => ContinuousLinearMap.inl ℝ (Pos d) (Pos d))

theorem Kc_apply (s : ℝ) (hq : 2 * q ≤ d) (P : Pos d) (n : ℕ) (m : Fin n → Pos d) :
    Kc s hq P n m = ((n.factorial : ℝ))⁻¹ • Bm s q hq P 0 n 0 (fun i => (m i, 0)) := rfl

theorem Kc_zero_apply (s : ℝ) (hq : 2 * q ≤ d) (P : Pos d) (m : Fin 0 → Pos d) :
    Kc s hq P 0 m = rieszForce s P := by
  rw [Kc_apply, Bm_zero_apply, planeRotation_zero_vec]; simp

/-- Taylor series of `K_s` at `P` (source l.4797). -/
theorem hasSum_Kc (s : ℝ) (hs : 0 ≤ s) (hq : 2 * q ≤ d) (P : Pos d) (hP : P ≠ 0) {r : ℝ} (hr1 : r ≤ 1)
    (hr : r * 11 ≤ ‖P‖ / (8 * d)) (u : Pos d) (hu : ‖u‖ < r) :
    HasSum (fun n => Kc s hq P n (fun _ => u)) (rieszForce s (P + u)) := by
  have h0 := planeRotation_zero_vec (d := d) hq (0 : Fin q → ℝ)
  have hp : P - planeRotation q hq 0 (0 : Pos d) ≠ 0 := by rwa [h0, sub_zero]
  have hr' : r * (8 * ‖(0 : Pos d)‖ + 11) ≤ ‖P - planeRotation q hq 0 (0 : Pos d)‖ / (8 * d) := by
    rwa [h0, sub_zero, norm_zero, mul_zero, zero_add]
  have hw : ‖((u, 0) : Pos d × Pos d)‖ < r := by simpa [Prod.norm_def] using hu
  have h := hasSum_taylor s hs q hq P 0 0 hp hr1 hr' (u, 0) hw
  have hF : Fr s q hq P 0 0 (u, 0) = rieszForce s (P + u) := by
    simp only [Fr, h0, sub_zero]
  rw [hF] at h
  exact h

/-! ### 3. Cauchy bounds on a uniform polydisc -/

/-- The base point `(ι0, 0)`. -/
noncomputable def a0 (d q : ℕ) : (Fin q → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ)) :=
  ((fun j => (((0 : Fin q → ℝ) j : ℝ) : ℂ)), 0)

theorem norm_Bm_apply_le (s : ℝ) (hs : 0 ≤ s) (hq : 2 * q ≤ d) (P : Pos d) (hP : P ≠ 0) (n : ℕ)
    (m : Fin n → Pos d × Pos d) :
    ‖Bm s q hq P 0 n 0 m‖ ≤ ‖(reL : (Fin d → ℂ) →L[ℝ] Pos d)‖ *
      ‖iteratedFDeriv ℂ n (cG s q hq P 0) (a0 d q)‖ * ∏ i, ‖m i‖ := by
  have h0 := planeRotation_zero_vec (d := d) hq (0 : Fin q → ℝ)
  have hp : P - planeRotation q hq 0 (0 : Pos d) ≠ 0 := by rwa [h0, sub_zero]
  have e := iteratedFDeriv_real_eq s hs q hq P 0 0 hp n m
  rw [show Bm s q hq P 0 n 0 m = _ from e]
  refine (reL.le_opNorm _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine ((iteratedFDeriv ℂ n (cG s q hq P 0) (a0 d q)).le_opNorm _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  gcongr with i
  exact norm_embL_le q (m i)

theorem norm_Bm_sub_apply_le (s : ℝ) (hs : 0 ≤ s) (hq : 2 * q ≤ d) (P P' : Pos d) (hP : P ≠ 0)
    (hP' : P' ≠ 0) (n : ℕ) (m : Fin n → Pos d × Pos d) :
    ‖Bm s q hq P 0 n 0 m - Bm s q hq P' 0 n 0 m‖ ≤ ‖(reL : (Fin d → ℂ) →L[ℝ] Pos d)‖ *
      ‖iteratedFDeriv ℂ n (cG s q hq P 0) (a0 d q) - iteratedFDeriv ℂ n (cG s q hq P' 0) (a0 d q)‖ *
        ∏ i, ‖m i‖ := by
  have h0 := planeRotation_zero_vec (d := d) hq (0 : Fin q → ℝ)
  have hp : P - planeRotation q hq 0 (0 : Pos d) ≠ 0 := by rwa [h0, sub_zero]
  have hp' : P' - planeRotation q hq 0 (0 : Pos d) ≠ 0 := by rwa [h0, sub_zero]
  rw [show Bm s q hq P 0 n 0 m = _ from iteratedFDeriv_real_eq s hs q hq P 0 0 hp n m,
    show Bm s q hq P' 0 n 0 m = _ from iteratedFDeriv_real_eq s hs q hq P' 0 0 hp' n m,
    ← map_sub, ← sub_apply]
  refine (reL.le_opNorm _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  gcongr with i
  exact norm_embL_le q (m i)

/-- Translation: `𝔊_P = 𝔊_{P'}(· + h)`, `h = (0, (ιP - ιP', 0))`. -/
theorem cG_shift (s : ℝ) (hq : 2 * q ≤ d) (P P' : Pos d) (w : (Fin q → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ))) :
    cG s q hq P 0 w = cG s q hq P' 0 (w + (0, (cι P - cι P', 0))) := by
  have h0 : ∀ ζ, cRot q hq ζ (cι (0 : Pos d)) = 0 := fun ζ => by rw [cι_zero, cRot_zero_vec]
  simp only [cG, cArg, h0, Prod.fst_add, Prod.snd_add, add_zero, sub_zero]
  congr 1
  abel

theorem iteratedFDeriv_cG_shift (s : ℝ) (hq : 2 * q ≤ d) (P P' : Pos d) (n : ℕ) :
    iteratedFDeriv ℂ n (cG s q hq P 0) (a0 d q) =
      iteratedFDeriv ℂ n (cG s q hq P' 0) (a0 d q + (0, (cι P - cι P', 0))) := by
  have : cG s q hq P 0 = fun w => cG s q hq P' 0 (w + (0, (cι P - cι P', 0))) :=
    funext fun w => cG_shift s hq P P' w
  rw [this, iteratedFDeriv_comp_add_right]

theorem pow_div_le_exp_mul_factorial (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ((n : ℝ) / ρ) ^ n ≤ (Real.exp 1 / ρ) ^ n * (n.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) (Nat.cast_nonneg n) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hf, ← Real.exp_one_pow] at h
  rw [div_pow, div_pow, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- Uniform polydisc: smoothness and the Cauchy bound at every `ξ` within `ρ` of the base point. -/
theorem cG_cauchy (s : ℝ) (hs : 0 ≤ s) (hq : 2 * q ≤ d) (P : Pos d) (hP : P ≠ 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : 2 * ρ ≤ 1) (hρP : 2 * ρ * 11 ≤ ‖P‖ / (8 * d)) (ξ : (Fin q → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ)))
    (hξ : ‖ξ - a0 d q‖ ≤ ρ) (n : ℕ) :
    ContDiffAt ℂ (⊤ : ℕ∞) (cG s q hq P 0) ξ ∧
      ‖iteratedFDeriv ℂ n (cG s q hq P 0) ξ‖ ≤
        2 ^ ((s + 4) / 2) * ‖P‖ ^ (-(s + 1)) * ((Real.exp 1 / ρ) ^ n * (n.factorial : ℝ)) := by
  have h0 := planeRotation_zero_vec (d := d) hq (0 : Fin q → ℝ)
  have hp : P - planeRotation q hq 0 (0 : Pos d) ≠ 0 := by rwa [h0, sub_zero]
  have hr' : 2 * ρ * (8 * ‖(0 : Pos d)‖ + 11) ≤ ‖P - planeRotation q hq 0 (0 : Pos d)‖ / (8 * d) := by
    rwa [h0, sub_zero, norm_zero, mul_zero, zero_add]
  have hpoly : ∀ w ∈ closedBall ξ ρ, ContDiffAt ℂ (⊤ : ℕ∞) (cG s q hq P 0) w ∧
      ‖cG s q hq P 0 w‖ ≤ 2 ^ ((s + 4) / 2) * ‖P‖ ^ (-(s + 1)) := by
    intro w hw
    have hw' : ‖w - ((fun j => (((0 : Fin q → ℝ) j : ℝ) : ℂ)), 0)‖ ≤ 2 * ρ := by
      have := norm_sub_le_norm_sub_add_norm_sub w ξ (a0 d q)
      rw [mem_closedBall, dist_eq_norm] at hw
      unfold a0 at this hξ
      linarith
    have h := cG_polydisc s hs q hq P 0 0 hp hρ1 hr' w hw'
    rw [h0, sub_zero] at h
    exact h
  refine ⟨(hpoly ξ (mem_closedBall_self hρ.le)).1, ?_⟩
  refine (norm_iteratedFDeriv_le_of_closedBall n ξ ρ hρ (fun w hw => (hpoly w hw).1)
    (fun w hw => (hpoly w hw).2)).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_div_le_exp_mul_factorial n hρ) (by positivity)

/-! ### 4. Coefficient bounds -/

/-- Cauchy's inequality `|c_γ(P)| ≤ C^{j+1}` (source l.4799), in operator norm. -/
theorem norm_Kc_le (s : ℝ) (hs : 0 ≤ s) (hq : 2 * q ≤ d) (P : Pos d) (hP : P ≠ 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : 2 * ρ ≤ 1) (hρP : 2 * ρ * 11 ≤ ‖P‖ / (8 * d)) (n : ℕ) :
    ‖Kc s hq P n‖ ≤ ‖(reL : (Fin d → ℂ) →L[ℝ] Pos d)‖ * (2 ^ ((s + 4) / 2) * ‖P‖ ^ (-(s + 1))) *
      (Real.exp 1 / ρ) ^ n := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hC := (cG_cauchy s hs hq P hP hρ hρ1 hρP (a0 d q) (by simp [hρ.le]) n).2
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  rw [Kc_apply, norm_smul, norm_inv, Real.norm_of_nonneg hf.le]
  have hB := norm_Bm_apply_le s hs hq P hP n (fun i => (m i, 0))
  have hprod : ∏ i, ‖((m i, 0) : Pos d × Pos d)‖ = ∏ i, ‖m i‖ := by
    refine Finset.prod_congr rfl fun i _ => ?_; simp [Prod.norm_def]
  rw [hprod] at hB
  have hpn : 0 ≤ ∏ i, ‖m i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  calc ((n.factorial : ℝ))⁻¹ * ‖Bm s q hq P 0 n 0 (fun i => (m i, 0))‖
      ≤ ((n.factorial : ℝ))⁻¹ * (‖(reL : (Fin d → ℂ) →L[ℝ] Pos d)‖ *
          (2 ^ ((s + 4) / 2) * ‖P‖ ^ (-(s + 1)) * ((Real.exp 1 / ρ) ^ n * (n.factorial : ℝ))) *
            ∏ i, ‖m i‖) := by
        gcongr
        exact hB.trans (by gcongr)
    _ = _ := by field_simp

theorem norm_shift_le (P P' : Pos d) :
    ‖((0, (cι P - cι P', 0)) : (Fin q → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ)))‖ ≤ ‖P - P'‖ := by
  rw [← cι_sub]
  simpa [Prod.norm_def] using norm_cι_le (P - P')

/-- `|c_γ(P) - c_γ(P')| ≤ C^{j+1}|P - P'|` (source l.4800-4802), for `|P|, |P'|` in the uniform range. -/
theorem norm_Kc_sub_le (s : ℝ) (hs : 0 ≤ s) (hq : 2 * q ≤ d) (P P' : Pos d) (hP : P ≠ 0) (hP' : P' ≠ 0)
    {ρ M₀ : ℝ} (hρ : 0 < ρ) (hρ1 : 2 * ρ ≤ 1) (hρP : 2 * ρ * 11 ≤ ‖P‖ / (8 * d))
    (hρP' : 2 * ρ * 11 ≤ ‖P'‖ / (8 * d)) (hM : 2 ^ ((s + 4) / 2) * ‖P‖ ^ (-(s + 1)) ≤ M₀)
    (hM' : 2 ^ ((s + 4) / 2) * ‖P'‖ ^ (-(s + 1)) ≤ M₀) (n : ℕ) :
    ‖Kc s hq P n - Kc s hq P' n‖ ≤ ‖(reL : (Fin d → ℂ) →L[ℝ] Pos d)‖ * M₀ *
      (2 * Real.exp 1 / ρ) ^ (n + 1) * ‖P - P'‖ := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hM0 : 0 ≤ M₀ := le_trans (by positivity) hM
  set h : (Fin q → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ)) := (0, (cι P - cι P', 0)) with hh
  have hhn : ‖h‖ ≤ ‖P - P'‖ := norm_shift_le P P'
  set E := Real.exp 1 / ρ with hE
  have hE0 : 0 ≤ E := by positivity
  have hE1 : 1 ≤ 2 * Real.exp 1 / ρ := by
    rw [le_div_iff₀ hρ]
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  -- bound on the difference of complex derivatives at the base point
  have hdiff : ‖iteratedFDeriv ℂ n (cG s q hq P 0) (a0 d q) - iteratedFDeriv ℂ n (cG s q hq P' 0) (a0 d q)‖ ≤
      M₀ * (2 * Real.exp 1 / ρ) ^ (n + 1) * (n.factorial : ℝ) * ‖P - P'‖ := by
    have hbase : ∀ X : Pos d, X ≠ 0 → 2 * ρ * 11 ≤ ‖X‖ / (8 * d) →
        2 ^ ((s + 4) / 2) * ‖X‖ ^ (-(s + 1)) ≤ M₀ →
        ‖iteratedFDeriv ℂ n (cG s q hq X 0) (a0 d q)‖ ≤ M₀ * (E ^ n * (n.factorial : ℝ)) := by
      intro X hX hρX hMX
      exact (cG_cauchy s hs hq X hX hρ hρ1 hρX (a0 d q) (by simp [hρ.le]) n).2.trans (by gcongr)
    rcases le_or_gt ‖h‖ ρ with hsm | hbig
    · rw [iteratedFDeriv_cG_shift s hq P P' n]
      -- mean value inequality on the ball of radius ρ around the base point
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
        (f := iteratedFDeriv ℂ n (cG s q hq P' 0)) (s := closedBall (a0 d q) ρ)
        (C := M₀ * (E ^ (n + 1) * ((n + 1).factorial : ℝ)))
        (fun ξ hξ => ((cG_cauchy s hs hq P' hP' hρ hρ1 hρP' ξ
          (by rwa [mem_closedBall, dist_eq_norm] at hξ) n).1.differentiableAt_iteratedFDeriv
            (by exact_mod_cast ENat.natCast_lt_top n)))
        (fun ξ hξ => by
          rw [norm_fderiv_iteratedFDeriv]
          exact (cG_cauchy s hs hq P' hP' hρ hρ1 hρP' ξ
            (by rwa [mem_closedBall, dist_eq_norm] at hξ) (n + 1)).2.trans (by gcongr))
        (convex_closedBall _ _) (mem_closedBall_self hρ.le)
        (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hsm)
      rw [add_sub_cancel_left] at hmv
      refine hmv.trans ?_
      have h2 : ((n + 1 : ℕ) : ℝ) ≤ 2 ^ (n + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := n + 1)).le
      have hfac : ((n + 1).factorial : ℝ) = (n + 1 : ℕ) * (n.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ n
      rw [hfac]
      calc M₀ * (E ^ (n + 1) * (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ))) * ‖h‖
          ≤ M₀ * (E ^ (n + 1) * (2 ^ (n + 1) * (n.factorial : ℝ))) * ‖P - P'‖ := by gcongr
        _ = M₀ * (2 * Real.exp 1 / ρ) ^ (n + 1) * (n.factorial : ℝ) * ‖P - P'‖ := by
          rw [hE, mul_div_assoc, mul_pow]; ring
    · refine (norm_sub_le _ _).trans ?_
      have h1 := hbase P hP hρP hM
      have h2 := hbase P' hP' hρP' hM'
      have hEn : E ^ n ≤ (2 * Real.exp 1 / ρ) ^ n := by
        gcongr
        rw [hE, mul_div_assoc]; linarith [div_nonneg (Real.exp_pos 1).le hρ.le]
      have hfar : 2 ≤ (2 * Real.exp 1 / ρ) * ‖P - P'‖ := by
        have hb : ρ < ‖P - P'‖ := hbig.trans_le hhn
        rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
        have := Real.add_one_le_exp (1 : ℝ)
        nlinarith
      calc ‖iteratedFDeriv ℂ n (cG s q hq P 0) (a0 d q)‖ + ‖iteratedFDeriv ℂ n (cG s q hq P' 0) (a0 d q)‖
          ≤ M₀ * (E ^ n * (n.factorial : ℝ)) + M₀ * (E ^ n * (n.factorial : ℝ)) := add_le_add h1 h2
        _ = M₀ * (n.factorial : ℝ) * E ^ n * 2 := by ring
        _ ≤ M₀ * (n.factorial : ℝ) * (2 * Real.exp 1 / ρ) ^ n * ((2 * Real.exp 1 / ρ) * ‖P - P'‖) := by
          gcongr
        _ = M₀ * (2 * Real.exp 1 / ρ) ^ (n + 1) * (n.factorial : ℝ) * ‖P - P'‖ := by ring
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  rw [sub_apply, Kc_apply, Kc_apply, ← smul_sub, norm_smul, norm_inv,
    Real.norm_of_nonneg hf.le]
  have hB := norm_Bm_sub_apply_le s hs hq P P' hP hP' n (fun i => (m i, 0))
  have hprod : ∏ i, ‖((m i, 0) : Pos d × Pos d)‖ = ∏ i, ‖m i‖ := by
    refine Finset.prod_congr rfl fun i _ => ?_; simp [Prod.norm_def]
  rw [hprod] at hB
  have hpn : 0 ≤ ∏ i, ‖m i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  calc ((n.factorial : ℝ))⁻¹ * ‖Bm s q hq P 0 n 0 (fun i => (m i, 0)) - Bm s q hq P' 0 n 0 (fun i => (m i, 0))‖
      ≤ ((n.factorial : ℝ))⁻¹ * (‖(reL : (Fin d → ℂ) →L[ℝ] Pos d)‖ *
          (M₀ * (2 * Real.exp 1 / ρ) ^ (n + 1) * (n.factorial : ℝ) * ‖P - P'‖) * ∏ i, ‖m i‖) := by
        gcongr
        exact hB.trans (by gcongr)
    _ = _ := by field_simp

/-! ### 5. The paired Taylor bound with uniform constants (source l.4803-4815) -/

/-- For `|P|, |P'| ≥ c₀` and `|u|_{ρ,0}, |u'|_{ρ,0} ≤ M ≤ ε₀`:
`|(K(P+u) - K(P)) - (K(P'+u') - K(P'))|_{ρ,0} ≤ C (|P - P'| M + |u - u'|_{ρ,0})`. -/
theorem exists_anorm_K_pair_le (s : ℝ) (hs : 0 ≤ s) (hq : 2 * q ≤ d) (hd : 0 < d) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ Cw ε₀ : ℝ, 0 ≤ Cw ∧ 0 < ε₀ ∧ ∀ {S : Fin q → ℕ}, (∀ l, 0 < S l) → ∀ {ρ : ℝ}, 0 ≤ ρ →
      ∀ (P P' : Pos d) (u u' : GridIdx S → Pos d) (M : ℝ), c₀ ≤ ‖P‖ → c₀ ≤ ‖P'‖ →
      anorm ρ 0 u ≤ M → anorm ρ 0 u' ≤ M → M ≤ ε₀ →
      anorm ρ 0 (fun γ => (rieszForce s (P + u γ) - rieszForce s P) -
          (rieszForce s (P' + u' γ) - rieszForce s P')) ≤
        Cw * (‖P - P'‖ * M + anorm ρ 0 (fun γ => u γ - u' γ)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set rt : ℝ := min (1 / 4) (c₀ / (176 * d)) with hrt
  have hrt0 : 0 < rt := lt_min (by norm_num) (by positivity)
  have hrt1 : 2 * rt ≤ 1 := by have := min_le_left (1 / 4 : ℝ) (c₀ / (176 * d)); linarith
  have hrtc : 2 * rt * 11 ≤ c₀ / (8 * d) := by
    have h1 := min_le_right (1 / 4 : ℝ) (c₀ / (176 * d))
    have h2 : c₀ / (176 * d) * 22 = c₀ / (8 * d) := by field_simp; ring
    nlinarith
  set κ : ℝ := 2 * Real.exp 1 / rt with hκ
  have hκ0 : 0 < κ := by positivity
  have he1 : Real.exp 1 / rt ≤ κ := by
    rw [hκ, mul_div_assoc]; linarith [div_nonneg (Real.exp_pos 1).le hrt0.le]
  have hκ1 : 1 ≤ κ := by
    rw [hκ, le_div_iff₀ hrt0]
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  set M₀ : ℝ := 2 ^ ((s + 4) / 2) * c₀ ^ (-(s + 1)) with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  set A : ℝ := ‖(reL : (Fin d → ℂ) →L[ℝ] Pos d)‖ * M₀ * κ with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨4 * A * (d * κ), min rt (1 / (2 * (d * κ))), by positivity, lt_min hrt0 (by positivity), ?_⟩
  intro S hS ρ hρ P P' u u' M hP hP' hu hu' hMe
  have hP0 : P ≠ 0 := fun h => by rw [h, norm_zero] at hP; linarith
  have hP'0 : P' ≠ 0 := fun h => by rw [h, norm_zero] at hP'; linarith
  have hρX : ∀ X : Pos d, c₀ ≤ ‖X‖ → 2 * rt * 11 ≤ ‖X‖ / (8 * d) := fun X hX =>
    hrtc.trans (div_le_div_of_nonneg_right hX (by positivity))
  have hMX : ∀ X : Pos d, c₀ ≤ ‖X‖ → 2 ^ ((s + 4) / 2) * ‖X‖ ^ (-(s + 1)) ≤ M₀ := fun X hX =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hc₀ hX (by linarith)) (by positivity)
  have hM1 : M ≤ rt := hMe.trans (min_le_left _ _)
  have hM2 : M ≤ 1 / (2 * (d * κ)) := hMe.trans (min_le_right _ _)
  have hHS : ∀ (X : Pos d) (w : GridIdx S → Pos d), c₀ ≤ ‖X‖ → anorm ρ 0 w ≤ M →
      ∀ γ, HasSum (fun n => Kc s hq X n (fun _ => w γ)) (rieszForce s (X + w γ)) := by
    intro X w hX hw γ
    have hX0 : X ≠ 0 := fun h => by rw [h, norm_zero] at hX; linarith
    refine hasSum_Kc s hs hq X hX0 hrt1 (hρX X hX) (w γ) ?_
    have := norm_le_anorm hS hρ w γ
    linarith
  have hL' : ∀ n, ‖Kc s hq P' n‖ ≤ A * κ ^ n := by
    intro n
    refine (norm_Kc_le s hs hq P' hP'0 hrt0 (by linarith) (hρX P' hP') n).trans ?_
    have h1 : (Real.exp 1 / rt) ^ n ≤ κ ^ n := pow_le_pow_left₀ (by positivity) he1 n
    have h2 := mul_le_mul_of_nonneg_left (hMX P' hP') (norm_nonneg (reL : (Fin d → ℂ) →L[ℝ] Pos d))
    calc ‖(reL : (Fin d → ℂ) →L[ℝ] Pos d)‖ * (2 ^ ((s + 4) / 2) * ‖P'‖ ^ (-(s + 1))) * (Real.exp 1 / rt) ^ n
        ≤ ‖(reL : (Fin d → ℂ) →L[ℝ] Pos d)‖ * M₀ * κ ^ n :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ ≤ ‖(reL : (Fin d → ℂ) →L[ℝ] Pos d)‖ * M₀ * κ ^ n * κ :=
          le_mul_of_one_le_right (by positivity) hκ1
      _ = A * κ ^ n := by rw [hA]; ring
  have hLL : ∀ n, ‖Kc s hq P n - Kc s hq P' n‖ ≤ A * κ ^ n * ‖P - P'‖ := by
    intro n
    refine (norm_Kc_sub_le s hs hq P P' hP0 hP'0 hrt0 (by linarith) (hρX P hP) (hρX P' hP')
      (hMX P hP) (hMX P' hP') n).trans (le_of_eq ?_)
    rw [hA, hκ, pow_succ]; ring
  have ht : 2 * (d * κ * M) ≤ 1 := by
    have hdk : 0 < 2 * (d * κ) := by positivity
    have := (le_div_iff₀ hdk).1 hM2
    nlinarith
  have h := anorm_series_pair_le hS hρ (Kc s hq P) (Kc s hq P') u u' _ _
    (hHS P u hP hu) (hHS P' u' hP' hu') hA0 hκ0.le (norm_nonneg _) hL' hLL hu hu' ht
  simp only [Kc_zero_apply] at h
  refine h.trans ?_
  have hM0 : 0 ≤ M := (anorm_nonneg _ _ _).trans hu
  have hX : 0 ≤ A * (d * κ) * (‖P - P'‖ * M) := by positivity
  calc 2 * A * ‖P - P'‖ * (d * κ * M) + 4 * A * (d * κ) * anorm ρ 0 (fun γ => u γ - u' γ)
      = 2 * (A * (d * κ) * (‖P - P'‖ * M)) + 4 * A * (d * κ) * anorm ρ 0 (fun γ => u γ - u' γ) := by ring
    _ ≤ 4 * (A * (d * κ) * (‖P - P'‖ * M)) + 4 * A * (d * κ) * anorm ρ 0 (fun γ => u γ - u' γ) := by
        linarith
    _ = 4 * A * (d * κ) * (‖P - P'‖ * M + anorm ρ 0 (fun γ => u γ - u' γ)) := by ring

/-! ### 6. Homogeneity, oddness and the paired offsets `±α` (source l.4789-4796) -/

theorem rieszForce_smul (s : ℝ) {r : ℝ} (hr : 0 < r) (z : Pos d) :
    rieszForce s (r • z) = r ^ (-(s + 1)) • rieszForce s z := by
  unfold rieszForce
  rw [norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg _), smul_smul, smul_smul]
  congr 1
  have h : r ^ (-(s + 1)) = (r ^ (s + 2))⁻¹ * r := by
    rw [show -(s + 1) = -(s + 2) + 1 by ring, Real.rpow_add hr, Real.rpow_neg hr.le, Real.rpow_one]
  rw [h, mul_inv]; ring

theorem rieszForce_neg (s : ℝ) (z : Pos d) : rieszForce s (-z) = -rieszForce s z := by
  unfold rieszForce; rw [norm_neg, smul_neg]

/-- The pair `±α` in the original variables: with `p = rP`, `p' = -rP'`, `D₊ = ru`, `D₋ = -ru'`. -/
theorem exists_anorm_within_pair_le (s : ℝ) (hs : 0 ≤ s) (hq : 2 * q ≤ d) (hd : 0 < d) {c₀ : ℝ}
    (hc₀ : 0 < c₀) :
    ∃ Cw ε₀ : ℝ, 0 ≤ Cw ∧ 0 < ε₀ ∧ ∀ {S : Fin q → ℕ}, (∀ l, 0 < S l) → ∀ {ρ : ℝ}, 0 ≤ ρ →
      ∀ (p p' : Pos d) (Dp Dm : GridIdx S → Pos d) (r M R0 : ℝ), 0 < r → c₀ * r ≤ ‖p‖ → c₀ * r ≤ ‖p'‖ →
      ‖p + p'‖ ≤ r ^ 2 * R0 → anorm ρ 0 Dp ≤ r * M → anorm ρ 0 Dm ≤ r * M → M ≤ ε₀ →
      anorm ρ 0 (fun γ => (rieszForce s (p + Dp γ) - rieszForce s p) +
          (rieszForce s (p' + Dm γ) - rieszForce s p')) ≤
        r ^ (-(s + 1)) * (Cw * (r * R0 * M + r⁻¹ * anorm ρ 0 (fun γ => Dp γ + Dm γ))) := by
  obtain ⟨Cw, ε₀, hCw, hε₀, hK⟩ := exists_anorm_K_pair_le s hs hq hd hc₀
  refine ⟨Cw, ε₀, hCw, hε₀, ?_⟩
  intro S hS ρ hρ p p' Dp Dm r M R0 hr hp hp' hpp hDp hDm hMe
  have hri : 0 < r⁻¹ := inv_pos.2 hr
  set P : Pos d := r⁻¹ • p with hP
  set P' : Pos d := -(r⁻¹ • p') with hP'
  set u : GridIdx S → Pos d := fun γ => r⁻¹ • Dp γ with hu
  set u' : GridIdx S → Pos d := fun γ => -(r⁻¹ • Dm γ) with hu'
  have hrr : r • r⁻¹ • (1 : ℝ) = 1 := by rw [smul_eq_mul, smul_eq_mul, mul_one, mul_inv_cancel₀ hr.ne']
  have e1 : ∀ z : Pos d, r • (r⁻¹ • z) = z := fun z => by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hfun : (fun γ => (rieszForce s (p + Dp γ) - rieszForce s p) +
      (rieszForce s (p' + Dm γ) - rieszForce s p')) = fun γ => r ^ (-(s + 1)) •
        ((rieszForce s (P + u γ) - rieszForce s P) - (rieszForce s (P' + u' γ) - rieszForce s P')) := by
    funext γ
    have a1 : p + Dp γ = r • (P + u γ) := by rw [hP, hu, smul_add, e1, e1]
    have a2 : p = r • P := by rw [hP, e1]
    have a3 : p' + Dm γ = -(r • (P' + u' γ)) := by rw [hP', hu', ← neg_add, smul_neg, smul_add, e1, e1, neg_neg]
    have a4 : p' = -(r • P') := by rw [hP', smul_neg, e1, neg_neg]
    rw [a1, a3, rieszForce_neg, rieszForce_smul s hr, rieszForce_neg, rieszForce_smul s hr]
    conv_lhs => rw [a2, a4]
    rw [rieszForce_neg, rieszForce_smul s hr, rieszForce_smul s hr]
    have hK' : rieszForce s P' = -rieszForce s (r⁻¹ • p') := by rw [hP', rieszForce_neg]
    simp only [smul_sub, smul_neg, hK']
    abel
  rw [hfun, anorm_smul, abs_of_pos (Real.rpow_pos_of_pos hr _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hr _).le
  have hnP : c₀ ≤ ‖P‖ := by
    rw [hP, norm_smul, Real.norm_of_nonneg hri.le, inv_mul_eq_div, le_div_iff₀ hr]; linarith
  have hnP' : c₀ ≤ ‖P'‖ := by
    rw [hP', norm_neg, norm_smul, Real.norm_of_nonneg hri.le, inv_mul_eq_div, le_div_iff₀ hr]; linarith
  have hau : anorm ρ 0 u ≤ M := by
    rw [hu, anorm_smul, abs_of_pos hri, inv_mul_eq_div, div_le_iff₀ hr]; linarith
  have hau' : anorm ρ 0 u' ≤ M := by
    have : u' = fun γ => (-r⁻¹) • Dm γ := by funext γ; rw [hu', neg_smul]
    rw [this, anorm_smul, abs_neg, abs_of_pos hri, inv_mul_eq_div, div_le_iff₀ hr]; linarith
  refine (hK hS hρ P P' u u' M hnP hnP' hau hau' hMe).trans ?_
  have hM0 : 0 ≤ M := (anorm_nonneg _ _ _).trans hau
  have hPP : ‖P - P'‖ ≤ r * R0 := by
    have : P - P' = r⁻¹ • (p + p') := by rw [hP, hP', sub_neg_eq_add, smul_add]
    rw [this, norm_smul, Real.norm_of_nonneg hri.le, inv_mul_eq_div, div_le_iff₀ hr]; nlinarith
  have huu : (fun γ => u γ - u' γ) = fun γ => r⁻¹ • (Dp γ + Dm γ) := by
    funext γ; rw [hu, hu', sub_neg_eq_add, smul_add]
  rw [huu, anorm_smul, abs_of_pos hri]
  gcongr

end KineticRiesz.Impl.LaneA.ThClassWithin
