module

public import KineticRiesz.Impl.LaneE.X5cApriori

/-!
# th:main approximation chain, X5c.2 input: the normalized approximants `μ_j = u_j / a_j`

Derived quantities of the bootstrap (PRD-51 seal-check note: derived from x5a_approx, never binders):
eventually `a_j ≥ 1/2`; `μ_j` is a probability density, Lipschitz, boundedly supported, `μ_j ≤ 2 g`;
`∫ |f₀ - μ_j| ≤ 2 |a_j - 1|`; slab sums of `μ_j` are controlled by those of `g` and `u_j`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5c

open MeasureTheory Set Filter Metric Topology
open scoped ENNReal NNReal

variable {d : ℕ}

theorem edist_div_const {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    edist (x / a) (y / a) = ENNReal.ofReal a⁻¹ * edist x y := by
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
    ← ENNReal.ofReal_mul (inv_nonneg.2 ha.le), ← sub_div, abs_div, abs_of_pos ha, div_eq_inv_mul]

/-- Slab-Lipschitz sum of `u / a`. -/
theorem slabLip_div {u : Phase d → ℝ} {a : ℝ} (ha : 0 < a) :
    (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν, ⨆ (_ : z ≠ z'),
      edist (u z / a) (u z' / a) / edist z z') =
    ENNReal.ofReal a⁻¹ * ∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
      ⨆ (_ : z ≠ z'), edist (u z) (u z') / edist z z' := by
  simp only [edist_div_const ha, mul_div_assoc, ← ENNReal.mul_iSup, ENNReal.tsum_mul_left]

/-- Slab-sup sum of `u / a` for `a ≥ 1/2` and `0 ≤ u ≤ g`. -/
theorem slabSup_div_le {u g : Phase d → ℝ} {a : ℝ} (ha : 1 / 2 ≤ a) (hu0 : ∀ z, 0 ≤ u z)
    (hug : ∀ z, u z ≤ g z) :
    (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (u z / a)) ≤
      ENNReal.ofReal 2 * ∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z) := by
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun ν => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun z => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun _ => ?_
  rw [← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have ha0 : 0 < a := by linarith
  rw [div_le_iff₀ ha0]
  have := hu0 z
  have := hug z
  nlinarith

/-- Derived quantities of `μ_j = u_j / a_j`, eventually in `j`. -/
theorem eventually_mu {f₀ g : Phase d → ℝ} {u : ℕ → Phase d → ℝ} (hf₀ : IsProbDensity f₀)
    (hgf : g =ᵐ[volume] f₀)
    (hu : ∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u j) ∧ HasCompactSupport (u j))
    (hu0 : ∀ j z, 0 ≤ u j z) (hug : ∀ j z, u j z ≤ g z)
    (ha : Tendsto (fun j => ∫ z, u j z) atTop (𝓝 1)) :
    ∀ᶠ j in atTop, 1 / 2 ≤ ∫ z, u j z ∧ (∀ z, u j z / (∫ z, u j z) ≤ 2 * g z) ∧
      IsProbDensity (fun z => u j z / ∫ z, u j z) ∧
      (∃ L : ℝ≥0, LipschitzWith L (fun z => u j z / ∫ z, u j z)) ∧
      (∃ R : ℝ, ∀ z, R < ‖z‖ → u j z / (∫ z, u j z) = 0) ∧
      ∫ z, |f₀ z - u j z / ∫ z, u j z| ≤ 2 * |(∫ z, u j z) - 1| := by
  filter_upwards [ha.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with j hj
  obtain ⟨hf0, hfi, hf1⟩ := hf₀
  set a := ∫ z, u j z with hadef
  have ha0 : 0 < a := by linarith
  obtain ⟨hc, hcs⟩ := hu j
  have hcont : Continuous (u j) := hc.continuous
  have hui : Integrable (u j) := hcont.integrable_of_hasCompactSupport hcs
  have hμi : Integrable (fun z => u j z / a) := hui.div_const a
  refine ⟨hj, fun z => ?_, ⟨fun z => div_nonneg (hu0 j z) ha0.le, hμi, ?_⟩, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ ha0]
    have := hu0 j z
    have := hug j z
    nlinarith
  · rw [integral_div, ← hadef, div_self ha0.ne']
  · obtain ⟨L, hL⟩ := hc.lipschitzWith_of_hasCompactSupport hcs (by simp)
    refine ⟨L * (a⁻¹).toNNReal, LipschitzWith.of_dist_le_mul fun z z' => ?_⟩
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (inv_nonneg.2 ha0.le), Real.dist_eq, ← sub_div,
      abs_div, abs_of_pos ha0, div_eq_mul_inv, ← Real.dist_eq]
    have := hL.dist_le_mul z z'
    calc dist (u j z) (u j z') * a⁻¹ ≤ (L * dist z z') * a⁻¹ :=
          mul_le_mul_of_nonneg_right this (inv_nonneg.2 ha0.le)
      _ = _ := by ring
  · obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall 0
    refine ⟨R, fun z hz => ?_⟩
    have : z ∉ tsupport (u j) := fun hm => by
      have := hR hm
      rw [mem_closedBall, dist_zero_right] at this
      linarith
    rw [image_eq_zero_of_notMem_tsupport this, zero_div]
  · -- `∫ |f₀ - μ| ≤ ∫ |f₀ - u| + ∫ |u - μ| = (1 - a) + |a - 1|`
    have h1 : ∫ z, |f₀ z - u j z| = 1 - a := by
      have hae : (fun z => |f₀ z - u j z|) =ᵐ[volume] fun z => f₀ z - u j z := by
        filter_upwards [hgf] with z hz
        rw [abs_of_nonneg (by have := hug j z; rw [hz] at this; linarith)]
      rw [integral_congr_ae hae, integral_sub hfi hui, hf1]
    have h2 : ∫ z, |u j z - u j z / a| = |a - 1| := by
      have e : (fun z => |u j z - u j z / a|) = fun z => |1 - a⁻¹| * u j z := by
        funext z
        rw [show u j z - u j z / a = (1 - a⁻¹) * u j z by field_simp, abs_mul,
          abs_of_nonneg (hu0 j z)]
      rw [e, integral_const_mul, ← hadef, ← abs_of_pos ha0, ← abs_mul, abs_of_pos ha0]
      congr 1
      field_simp
    have hA : Integrable (fun z => |f₀ z - u j z|) := (hfi.sub hui).abs
    have hB : Integrable (fun z => |u j z - u j z / a|) := (hui.sub hμi).abs
    have hC : Integrable (fun z => |f₀ z - u j z / a|) := (hfi.sub hμi).abs
    have hle : ∫ z, |f₀ z - u j z / a| ≤ ∫ z, (|f₀ z - u j z| + |u j z - u j z / a|) :=
      integral_mono hC (hA.add hB) fun z => abs_sub_le _ _ _
    rw [integral_add hA hB, h1, h2] at hle
    have : 1 - a ≤ |a - 1| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith

end KineticRiesz.Impl.LaneE.X5c
