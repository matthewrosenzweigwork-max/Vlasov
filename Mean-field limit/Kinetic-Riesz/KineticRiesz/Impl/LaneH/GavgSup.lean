module

public import KineticRiesz.Impl.LaneH.GavgK
public import KineticRiesz.Impl.Deletion

/-! # Lane H checked helpers: lem:gavg chain, node G6 (the supremum bound, l.7791-7793)
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidates, not anchors.
"The density of a single normalized component in physical coordinates costs at most `C_{η,A} ℓ^{-d}`. Spatial
disjointness gives the second bound of eq:avgupper." Pieces:
* `ae_paramLaw_sep`: `π`-a.s. the centers are `8B`-separated (the event is carried by `π`);
* `packet_tsupport_bdd`, `packet_bdd`: `supp G_u` is bounded and `G_u` is bounded;
* `comp_loc`, `comp_le`: a component's spatial support is within `ℓ(|u| r + R + ε)` of its center, and
  `comp ≤ ℓ^{-d} (S + ε)` (from IdealMajorant's support and closeness fields);
* `sol_le_of_disjoint`: with separation, `sol = (1/L) Σ comp_j ≤ (1/L) ℓ^{-d} S`;
* `inv_mul_inv_pow_rpow`: `(1/L)(L^{-1/s})^{-d} = L^{d/s-1}`. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff
open KineticRiesz KineticRiesz.LaneH

variable {d : ℕ} {s : ℝ}

/-- `π`-a.s. the centers are `8B`-separated. -/
theorem ae_paramLaw_sep {L : ℕ} (cη pη : Pos d → ℝ) (B C₀ R₀ : ℝ) :
    ∀ᵐ ϖ ∂(paramLaw L cη pη B C₀ R₀), ∀ i j, i ≠ j → 8 * B < ‖(ϖ i).1 - (ϖ j).1‖ := by
  set T : Set (Fin L → Pos d × Pos d) := {ϖ | ∀ i j, i ≠ j → 8 * B < ‖(ϖ i).1 - (ϖ j).1‖}
  have hm : MeasurableSet T := by
    have e : T = ⋂ i, ⋂ j, {ϖ : Fin L → Pos d × Pos d | i ≠ j → 8 * B < ‖(ϖ i).1 - (ϖ j).1‖} := by
      ext ϖ; simp [T]
    rw [e]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases h : i = j
    · simp [h]
    · simp only [ne_eq, h, not_false_eq_true, forall_const]
      exact measurableSet_lt measurable_const
        ((measurable_pi_apply i).fst.sub (measurable_pi_apply j).fst).norm
  rw [ae_iff]
  change paramLaw L cη pη B C₀ R₀ Tᶜ = 0
  unfold paramLaw
  rw [ProbabilityTheory.cond_apply' hm.compl]
  have h0 : {ϖ : Fin L → Pos d × Pos d | CenterEvent B C₀ R₀ ϖ} ∩ Tᶜ = ∅ :=
    eq_empty_of_forall_notMem fun ϖ h => h.2 h.1.1
  rw [h0, measure_empty, mul_zero]

/-- `supp G_u` is bounded. -/
theorem packet_tsupport_bdd (hs : 0 < s ∧ s < d) {G : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} (hG0c : HasCompactSupport (G 0))
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ)
    (u : ℝ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ w ∈ tsupport (G u), ‖w‖ ≤ R := by
  obtain ⟨R, hR⟩ := hG0c.isCompact.exists_bound_of_continuousOn
    (packet_flow_continuous hs hG u).continuousOn
  refine ⟨max R 0, le_max_right _ _, fun w hw => ?_⟩
  obtain ⟨w0, hw0, rfl⟩ := packet_support_transport hs hG0c hG u w hw
  exact (hR w0 hw0).trans (le_max_left _ _)

/-- `G_u` is bounded. -/
theorem packet_bdd {G : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ)
    (u : ℝ) : ∃ S : ℝ, 0 ≤ S ∧ ∀ z, |G u z| ≤ S := by
  obtain ⟨C, hC⟩ := ((hG (min u 0) (max u 0) (min_le_right _ _) (le_max_right _ _)).1.1).decay 0 0
  refine ⟨max C 0, le_max_right _ _, fun z => ?_⟩
  have h := hC u ⟨min_le_left _ _, le_max_left _ _⟩ z 0 le_rfl
  rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

/-- Spatial localisation of a component (support field of IdealMajorant). -/
theorem comp_loc {ℓ u ε r R : ℝ} (hℓ : 0 < ℓ) {Gu : Phase d → ℝ} (hR : ∀ w ∈ tsupport Gu, ‖w‖ ≤ R)
    {cj pj : Pos d} (hpj : ‖pj‖ ≤ r) {f : Phase d → ℝ}
    (hsupp : ∀ (y v : Pos d), f (ℓ • y, v) ≠ 0 → ∃ w ∈ tsupport Gu,
      ‖((y - ℓ⁻¹ • cj - u • pj, v - pj) : Phase d) - w‖ ≤ ε) :
    ∀ z, f z ≠ 0 → ‖z.1 - cj‖ ≤ ℓ * (|u| * r + R + ε) := by
  intro z hz
  have hzy : z = (ℓ • (ℓ⁻¹ • z.1), z.2) := by
    rw [smul_smul, mul_inv_cancel₀ hℓ.ne', one_smul]
  rw [hzy] at hz
  obtain ⟨w, hw, hdist⟩ := hsupp _ _ hz
  have h1 : ‖(ℓ⁻¹ • z.1 - ℓ⁻¹ • cj - u • pj) - w.1‖ ≤ ε :=
    (norm_fst_le _).trans (by simpa using hdist)
  have hx : z.1 - cj = ℓ • ((ℓ⁻¹ • z.1 - ℓ⁻¹ • cj - u • pj) - w.1) + ℓ • w.1 + (ℓ * u) • pj := by
    simp only [smul_sub, smul_smul, mul_inv_cancel₀ hℓ.ne', one_smul]
    abel
  rw [hx]
  have hw1 : ‖w.1‖ ≤ R := (norm_fst_le w).trans (hR w hw)
  have hr : 0 ≤ r := (norm_nonneg _).trans hpj
  calc ‖ℓ • ((ℓ⁻¹ • z.1 - ℓ⁻¹ • cj - u • pj) - w.1) + ℓ • w.1 + (ℓ * u) • pj‖
      ≤ ‖ℓ • ((ℓ⁻¹ • z.1 - ℓ⁻¹ • cj - u • pj) - w.1)‖ + ‖ℓ • w.1‖ + ‖(ℓ * u) • pj‖ := norm_add₃_le
    _ ≤ ℓ * ε + ℓ * R + ℓ * (|u| * r) := by
        rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_pos hℓ, mul_assoc]
        gcongr
    _ = ℓ * (|u| * r + R + ε) := by ring

/-- Supremum of a component (closeness field of IdealMajorant). -/
theorem comp_le {ℓ ε S : ℝ} (hℓ : 0 < ℓ) {f : Phase d → ℝ} {g : Pos d → Pos d → ℝ}
    (hS : ∀ y v, g y v ≤ S) (hclose : ∀ (y v : Pos d), |ℓ ^ d * f (ℓ • y, v) - g y v| ≤ ε) :
    ∀ z, f z ≤ (ℓ ^ d)⁻¹ * (S + ε) := by
  intro z
  have hzy : z = (ℓ • (ℓ⁻¹ • z.1), z.2) := by
    rw [smul_smul, mul_inv_cancel₀ hℓ.ne', one_smul]
  have h := hclose (ℓ⁻¹ • z.1) z.2
  rw [← hzy] at h
  have hpow : 0 < ℓ ^ d := pow_pos hℓ d
  rw [le_inv_mul_iff₀ hpow]
  have := (abs_le.1 h).2
  linarith [hS (ℓ⁻¹ • z.1) z.2]

/-- Disjointness: with `8B`-separated centers and components localised within `ρ < 4B`,
`sol = (1/L) Σ comp_j ≤ (1/L) Smax`. -/
theorem sol_le_of_disjoint {L : ℕ} {sol : Phase d → ℝ} {comp : Fin L → Phase d → ℝ}
    (hsum : ∀ z, sol z = (1 / (L : ℝ)) * ∑ j, comp j z) (ϖ : Fin L → Pos d × Pos d) {B ρ Smax : ℝ}
    (hsep : ∀ i j, i ≠ j → 8 * B < ‖(ϖ i).1 - (ϖ j).1‖) (hρ : ρ < 4 * B)
    (hloc : ∀ j z, comp j z ≠ 0 → ‖z.1 - (ϖ j).1‖ ≤ ρ) (hsup : ∀ j z, comp j z ≤ Smax)
    (hS : 0 ≤ Smax) : ∀ z, sol z ≤ (1 / (L : ℝ)) * Smax := by
  intro z
  rw [hsum]
  have hL : 0 ≤ 1 / (L : ℝ) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hL
  by_cases h : ∃ j, comp j z ≠ 0
  · obtain ⟨j, hj⟩ := h
    rw [Finset.sum_eq_single j (fun i _ hij => by
      by_contra hi
      have h1 := hloc i z hi
      have h2 := hloc j z hj
      have h3 := hsep i j hij
      have : ‖(ϖ i).1 - (ϖ j).1‖ ≤ ρ + ρ := by
        calc ‖(ϖ i).1 - (ϖ j).1‖ = ‖(z.1 - (ϖ j).1) - (z.1 - (ϖ i).1)‖ := by congr 1; abel
          _ ≤ ‖z.1 - (ϖ j).1‖ + ‖z.1 - (ϖ i).1‖ := norm_sub_le _ _
          _ ≤ ρ + ρ := by linarith
      linarith) (fun h => absurd (Finset.mem_univ j) h)]
    exact hsup j z
  · push Not at h
    simp only [h, Finset.sum_const_zero]
    exact hS

/-- `(1/L) ((L^{-1/s})^d)⁻¹ = L^{d/s - 1}`. -/
theorem inv_mul_inv_pow_rpow {L : ℕ} (hL : 0 < L) (s : ℝ) :
    (1 / (L : ℝ)) * (((L : ℝ) ^ (-1 / s)) ^ d)⁻¹ = (L : ℝ) ^ ((d : ℝ) / s - 1) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL'.le, ← Real.rpow_neg hL'.le, one_div,
    ← Real.rpow_neg_one, ← Real.rpow_add hL']
  congr 1
  ring

end KineticRiesz.Impl.LaneH
