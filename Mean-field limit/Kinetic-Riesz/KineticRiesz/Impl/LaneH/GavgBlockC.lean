module

public import KineticRiesz.Impl.LaneH.GavgBlockA
public import KineticRiesz.Impl.LaneH.GavgBlockB
public import KineticRiesz.Impl.LaneH.GavgMeas
public import Mathlib.Analysis.Normed.Affine.MazurUlam

/-! # Lane H checked helpers: lem:gavg chain, node G8 (block average), part C: bookkeeping leaves
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidates, not anchors.
* `swapPhase_measurePreserving`: the reflection `S` preserves Lebesgue measure on phase space;
* `ae_prodBool`: a.s. statements under `π` that hold for both branch coins hold `P_L`-a.s.;
* `prod_avg_expand`: `∏_i ((1/L) Σ_j a_j(z_i)) = L^{-k} Σ_{σ} ∏_i a_{σ i}(z_i)` ("choose the component indices
  independently and uniformly", l.7839-7840);
* `lintegral_prod_ofReal`: `∫ ∏_i f_i(z_i) dz = ∏_i ∫ f_i`;
* `tendsto_rep_term`: `(k(k-1)/L) · k (a + b log L) → 0` (the repetition term of eq:blockavg, l.7866). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter Topology
open scoped ENNReal
open KineticRiesz KineticRiesz.LaneH

variable {d : ℕ}

theorem swapFirstTwo_measurePreserving (hd : 2 ≤ d) :
    MeasurePreserving (swapFirstTwo hd) (volume : Measure (Pos d)) volume := by
  have hS := swapFirstTwo_isometry hd
  have hiso : Isometry (swapFirstTwo hd) := Isometry.of_dist_eq fun a b => by
    rw [dist_eq_norm, dist_eq_norm, ← hS.2.1, hS.1]
  let e : Pos d ≃ᵢ Pos d :=
    { toFun := swapFirstTwo hd, invFun := swapFirstTwo hd, left_inv := hS.2.2.1,
      right_inv := hS.2.2.1, isometry_toFun := hiso }
  have h0 : e 0 = 0 := by
    have := hS.2.1 0 0
    simp only [sub_self] at this
    exact this
  have := (e.toRealLinearIsometryEquivOfMapZero h0).measurePreserving
  rwa [IsometryEquiv.coe_toRealLinearIsometryEquivOfMapZero] at this

theorem swapPhase_measurePreserving (hd : 2 ≤ d) :
    MeasurePreserving (swapPhase hd) (volume : Measure (Phase d)) volume := by
  have h := (swapFirstTwo_measurePreserving hd).prod (swapFirstTwo_measurePreserving hd)
  exact h

theorem ae_prodBool {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω) [SFinite π]
    {p : Ω × Bool → Prop} (h : ∀ᵐ ϖ ∂π, ∀ b, p (ϖ, b)) :
    ∀ᵐ q ∂(π.prod (ProbabilityTheory.uniformOn (Set.univ : Set Bool))), p q := by
  have := (Measure.quasiMeasurePreserving_fst (μ := π)
    (ν := ProbabilityTheory.uniformOn (Set.univ : Set Bool))).ae h
  exact this.mono fun q hq => hq q.2

theorem prod_avg_expand {k L : ℕ} (hL : 1 ≤ L) {X : Type*} (a : Fin L → X → ℝ)
    (ha : ∀ j x, 0 ≤ a j x) (Z : Fin k → X) :
    ∏ i, ENNReal.ofReal ((1 / (L : ℝ)) * ∑ j, a j (Z i)) =
      (Fintype.card (Fin k → Fin L) : ℝ≥0∞)⁻¹ *
        ∑ σ : Fin k → Fin L, ∏ i, ENNReal.ofReal (a (σ i) (Z i)) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have e1 : ∀ i, ENNReal.ofReal ((1 / (L : ℝ)) * ∑ j, a j (Z i)) =
      (L : ℝ≥0∞)⁻¹ * ∑ j, ENNReal.ofReal (a j (Z i)) := fun i => by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun j _ => ha j _,
      one_div, ENNReal.ofReal_inv_of_pos hL0, ENNReal.ofReal_natCast]
  simp_rw [e1]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_univ_sum, Fintype.piFinset_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow]

theorem lintegral_prod_ofReal {k : ℕ} {f : Fin k → Phase d → ℝ} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ Z : Fin k → Phase d, ∏ i, ENNReal.ofReal (f i (Z i)) =
      ∏ i, ∫⁻ z, ENNReal.ofReal (f i z) := by
  have : SigmaFinite (volume : Measure (Phase d)) := by
    show SigmaFinite ((volume : Measure (Pos d)).prod volume); infer_instance
  rw [volume_pi]
  exact KineticRiesz.Impl.LaneG.Failure.lintegral_pi_prod k _ (fun i z => ENNReal.ofReal (f i z))
    (fun i => (hf i).ennreal_ofReal)

theorem tendsto_rep_term (k : ℕ) (a b : ℝ) :
    Tendsto (fun L : ℕ => ((k : ℝ) * (k - 1) / L) * (k * (a + b * Real.log L))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero
  have h3 : Tendsto (fun x : ℝ => (k : ℝ) * (k - 1) * k * (a * (1 / x) + b * (Real.log x / x)))
      atTop (𝓝 0) := by
    simpa using ((h2.const_mul a).add (h1.const_mul b)).const_mul ((k : ℝ) * (k - 1) * k)
  refine (h3.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have : (L : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hL)
  simp only [Function.comp]
  field_simp

end KineticRiesz.Impl.LaneH
