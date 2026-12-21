module

public import KineticRiesz.Impl.LaneE.X5aConv
public import KineticRiesz.Impl.LaneE.X5aLip

/-!
# th:main approximation chain, X5a.7: export (source l.9175-9208)

For `IsRotationAdmissible` data `f₀`: an invariant lower semicontinuous nonnegative representative
`g` with finite slab sums, and smooth compactly supported invariant approximations
`0 ≤ u_j ≤ g` with `∫ (1+|v|²)(f₀ − u_j) → 0` and `∫ u_j → 1`. If `α = s+1 > d-1`, `g` has finite
slab-Lipschitz sum and the slab-Lipschitz sums of `u_j` are uniformly bounded for all large `j`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5a

open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

variable {d : ℕ}

theorem integrable_uApprox {g : Phase d → ℝ} (hg : ∀ z, 0 ≤ g z) {j : ℝ} (hj : 0 < j) :
    Integrable (uApprox g j) :=
  (contDiff_uApprox hg hj).continuous.integrable_of_hasCompactSupport (hasCompactSupport_uApprox hj)

theorem integrable_weight_uApprox {g : Phase d → ℝ} (hg : ∀ z, 0 ≤ g z) {j : ℝ} (hj : 0 < j) :
    Integrable fun z : Phase d => (1 + ‖z.2‖ ^ 2) * uApprox g j z := by
  have hc : Continuous fun z : Phase d => 1 + ‖z.2‖ ^ 2 := by fun_prop
  exact (hc.mul (contDiff_uApprox hg hj).continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.mul_left (f := fun z : Phase d => 1 + ‖z.2‖ ^ 2) (hasCompactSupport_uApprox hj))

theorem sub_uApprox_nonneg_ae {f₀ g : Phase d → ℝ} (hg : ∀ z, 0 ≤ g z) (hgf : g =ᵐ[volume] f₀)
    {j : ℝ} (hj : 0 < j) : ∀ᵐ z ∂volume, 0 ≤ f₀ z - uApprox g j z := by
  filter_upwards [hgf] with z hz
  have := uApprox_le hg hj z
  rw [hz] at this
  exact sub_nonneg.2 this

theorem integral_sub_uApprox_le {f₀ g : Phase d → ℝ} (hf₀ : Integrable f₀)
    (hf₀2 : Integrable fun z : Phase d => ‖z.2‖ ^ 2 * f₀ z) (hg : ∀ z, 0 ≤ g z)
    (hgf : g =ᵐ[volume] f₀) {j : ℝ} (hj : 0 < j) :
    ∫ z, (f₀ z - uApprox g j z) ≤ ∫ z, (1 + ‖z.2‖ ^ 2) * (f₀ z - uApprox g j z) := by
  have hw : Integrable fun z : Phase d => (1 + ‖z.2‖ ^ 2) * (f₀ z - uApprox g j z) :=
    ((hf₀.add hf₀2).sub (integrable_weight_uApprox hg hj)).congr
      (Eventually.of_forall fun z => by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  refine integral_mono_ae (hf₀.sub (integrable_uApprox hg hj)) hw ?_
  filter_upwards [sub_uApprox_nonneg_ae hg hgf hj] with z hz
  have h2 : 0 ≤ ‖z.2‖ ^ 2 * (f₀ z - uApprox g j z) := mul_nonneg (sq_nonneg _) hz
  calc f₀ z - uApprox g j z ≤ f₀ z - uApprox g j z + ‖z.2‖ ^ 2 * (f₀ z - uApprox g j z) :=
        le_add_of_nonneg_right h2
    _ = (1 + ‖z.2‖ ^ 2) * (f₀ z - uApprox g j z) := by ring

/-- `∫ u_n → ∫ f₀ = 1`: `0 ≤ f₀ − u_n` a.e., so `∫ (f₀ − u_n) ≤ ∫ (1+|v|²)(f₀ − u_n) → 0`. -/
theorem tendsto_mass {f₀ g : Phase d → ℝ} (hf₀ : Integrable f₀) (hf₀1 : ∫ z, f₀ z = 1)
    (hf₀2 : Integrable fun z : Phase d => ‖z.2‖ ^ 2 * f₀ z) (hg : ∀ z, 0 ≤ g z)
    (hlsc : LowerSemicontinuous g) {S : ℝ} (hS : ∀ z, g z ≤ S) (hgf : g =ᵐ[volume] f₀) :
    Tendsto (fun n : ℕ => ∫ z, uApprox g ((n : ℝ) + 1) z) atTop (𝓝 1) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have h0 : Tendsto (fun n : ℕ => ∫ z, (f₀ z - uApprox g ((n : ℝ) + 1) z)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_moment hf₀ hf₀2 hg hlsc hS hgf)
      (fun n => integral_nonneg_of_ae (sub_uApprox_nonneg_ae hg hgf (hpos n)))
      (fun n => integral_sub_uApprox_le hf₀ hf₀2 hg hgf (hpos n))
  have heq : ∀ n : ℕ, ∫ z, uApprox g ((n : ℝ) + 1) z =
      1 - ∫ z, (f₀ z - uApprox g ((n : ℝ) + 1) z) := fun n => by
    rw [integral_sub hf₀ (integrable_uApprox hg (hpos n)), hf₀1]; ring
  have h1 := h0.const_sub (1 : ℝ)
  rw [sub_zero] at h1
  exact h1.congr fun n => (heq n).symm

/-- X5a.7. The approximation export of sec:rough (l.9175-9208), with `u j = uApprox g (j+1)`. -/
theorem x5a_approx {q : ℕ} {s : ℝ} (hq : 2 * q ≤ d) {f₀ : Phase d → ℝ}
    (hf₀ : IsRotationAdmissible s q hq f₀) :
    ∃ (g : Phase d → ℝ) (u : ℕ → Phase d → ℝ),
      LowerSemicontinuous g ∧ g =ᵐ[volume] f₀ ∧ (∀ z, 0 ≤ g z) ∧
      (∀ α z, g (phaseRotation q hq α z) = g z) ∧
      (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤ ∧
      (∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u j) ∧ HasCompactSupport (u j) ∧
        (∀ α z, u j (phaseRotation q hq α z) = u j z) ∧ (∀ z, 0 ≤ u j z) ∧ (∀ z, u j z ≤ g z)) ∧
      Tendsto (fun j => ∫ z, (1 + ‖z.2‖ ^ 2) * (f₀ z - u j z)) atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ z, u j z) atTop (𝓝 1) ∧
      ((d : ℝ) - 2 < s →
        (∃ Lu : ℝ≥0∞, Lu < ⊤ ∧ ∀ᶠ j in atTop,
          (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν, ⨆ (_ : z ≠ z'),
            edist (u j z) (u j z') / edist z z') ≤ Lu) ∧
        (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν, ⨆ (_ : z ≠ z'),
          edist (g z) (g z') / edist z z') < ⊤) := by
  have hf₀i : Integrable f₀ := hf₀.1.2.1
  have hf₀1 : ∫ z, f₀ z = 1 := hf₀.1.2.2
  have hf₀2 : Integrable fun z : Phase d => ‖z.2‖ ^ 2 * f₀ z := hf₀.2.1
  obtain ⟨g, hlsc, hgf, hg0, hinv, hsup, ⟨S, -, hS⟩, hlip⟩ := exists_rep hf₀
  refine ⟨g, fun n => uApprox g ((n : ℝ) + 1), hlsc, hgf, hg0, hinv, hsup, fun n =>
    ⟨contDiff_uApprox hg0 (by positivity), hasCompactSupport_uApprox (by positivity),
      uApprox_phaseRotation hg0 (by positivity) hinv, uApprox_nonneg (by positivity),
      uApprox_le hg0 (by positivity)⟩,
    tendsto_moment hf₀i hf₀2 hg0 hlsc hS hgf, tendsto_mass hf₀i hf₀1 hf₀2 hg0 hlsc hS hgf,
    fun hs => ⟨exists_slabLip_uApprox_le hg0 hsup (hlip hs), hlip hs⟩⟩

end KineticRiesz.Impl.LaneE.X5a
