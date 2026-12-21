module

public import KineticRiesz.Impl.LaneE.C4ProfileLip
public import KineticRiesz.Impl.LaneE.C4Ang
public import KineticRiesz.Frozen.Shared.IsRotationAdmissible
public import KineticRiesz.Frozen.Shared.velocitySlab
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# th:main approximation chain, C4.4 (part 2): the cut and profiled approximants, easy cases

Source l.5288-5295 (domination below Coulomb), l.5403-5408 (angular cutoff) and l.5484-5508 (profiles).
For a smooth, compactly supported, invariant `u ≥ 0`, `cutU n m u = φ_{m+1}(B_{1/(n+1)} · u)`. Dominated
convergence (with the null axes of `C4Ang` and `tendsto_phi_nat`) gives `(n, m)` with weighted loss
`∫ (1 + |v|²)(u - cutU n m u) ≤ δ` (`exists_cut`). `cutU_bumpForm`: the normalized `cutU` has `BumpForm`.
`c4_cut_seq`: from the approximation bundle of `x5a_approx` for `(g, u)`, and `s ≤ d - 2 ∨ q = 0`, the same
bundle holds for `(g, u')` with `u' j = cutU (u (j + N))`, and every `u' j` has positive mass and `BumpForm`.
For `q = 0` the angular factor is one and the slab-Lipschitz bound survives by `phi_lipschitz`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.LaneF

variable {d : ℕ}

theorem continuous_wt : Continuous fun z : Phase d => 1 + ‖z.2‖ ^ 2 :=
  continuous_const.add (continuous_snd.norm.pow 2)

theorem one_le_wt (z : Phase d) : 1 ≤ 1 + ‖z.2‖ ^ 2 :=
  le_add_of_nonneg_right (sq_nonneg _)

theorem integrable_wt_mul {f : Phase d → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable fun z : Phase d => (1 + ‖z.2‖ ^ 2) * f z :=
  (continuous_wt.mul hf).integrable_of_hasCompactSupport
    (hc.mul_left (f := fun z : Phase d => 1 + ‖z.2‖ ^ 2))

theorem tendsto_integral_zero_of_dom {F : ℕ → Phase d → ℝ} {b : Phase d → ℝ}
    (hF : ∀ n, Continuous (F n)) (hb : Integrable b) (h0 : ∀ n z, 0 ≤ F n z)
    (hle : ∀ n z, F n z ≤ b z) (hlim : ∀ᵐ z, Tendsto (fun n => F n z) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, F n z) atTop (𝓝 0) := by
  have := tendsto_integral_of_dominated_convergence b (fun n => (hF n).aestronglyMeasurable) hb
    (fun n => ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 n z)]; exact hle n z)
    hlim
  simpa using this

theorem tendsto_loss_cut (q : ℕ) (hq : 2 * q ≤ d) {u : Phase d → ℝ} (hu : Continuous u)
    (hc : HasCompactSupport u) (hu0 : ∀ z, 0 ≤ u z) :
    Tendsto (fun n : ℕ => ∫ z, (1 + ‖z.2‖ ^ 2) * (u z - angCut q hq ((n : ℝ) + 1)⁻¹ z * u z))
      atTop (𝓝 0) := by
  refine tendsto_integral_zero_of_dom (b := fun z => (1 + ‖z.2‖ ^ 2) * u z) (fun n => ?_)
    (integrable_wt_mul hu hc) (fun n z => ?_) (fun n z => ?_) ?_
  · exact continuous_wt.mul (hu.sub ((contDiff_angCut q hq _).continuous.mul hu))
  · have h1 := angCut_le_one q hq ((n : ℝ) + 1)⁻¹ z
    have h2 := one_le_wt z
    have h3 : 0 ≤ u z - angCut q hq ((n : ℝ) + 1)⁻¹ z * u z := by nlinarith [hu0 z]
    exact mul_nonneg (by linarith) h3
  · have h1 := angCut_nonneg q hq ((n : ℝ) + 1)⁻¹ z
    have h2 := one_le_wt z
    exact mul_le_mul_of_nonneg_left (by nlinarith [hu0 z]) (by linarith)
  · filter_upwards [ae_tendsto_angCut q hq] with z hz
    have := ((tendsto_const_nhds (x := u z)).sub (hz.mul_const (u z))).const_mul (1 + ‖z.2‖ ^ 2)
    simpa using this

theorem tendsto_loss_phi {G : Phase d → ℝ} (hG : Continuous G) (hc : HasCompactSupport G)
    (hG0 : ∀ z, 0 ≤ G z) :
    Tendsto (fun m : ℕ => ∫ z, (1 + ‖z.2‖ ^ 2) * (G z - phi ((m : ℝ) + 1) (G z))) atTop (𝓝 0) := by
  refine tendsto_integral_zero_of_dom (b := fun z => (1 + ‖z.2‖ ^ 2) * G z) (fun m => ?_)
    (integrable_wt_mul hG hc) (fun m z => ?_) (fun m z => ?_) (ae_of_all _ fun z => ?_)
  · exact continuous_wt.mul (hG.sub ((contDiff_phi _).continuous.comp hG))
  · exact mul_nonneg (by linarith [one_le_wt z]) (sub_nonneg.2 (phi_le _ (hG0 z)))
  · exact mul_le_mul_of_nonneg_left (by linarith [phi_nonneg ((m : ℝ) + 1) (hG0 z)])
      (by linarith [one_le_wt z])
  · have := ((tendsto_const_nhds (x := G z)).sub (tendsto_phi_nat (hG0 z))).const_mul
      (1 + ‖z.2‖ ^ 2)
    simpa using this

/-- The angularly cut density `B_{1/(n+1)} · u`. -/
noncomputable def cutG (q : ℕ) (hq : 2 * q ≤ d) (n : ℕ) (u : Phase d → ℝ) (z : Phase d) : ℝ :=
  angCut q hq ((n : ℝ) + 1)⁻¹ z * u z

/-- The cut and profiled density `φ_{m+1}(B_{1/(n+1)} · u)`. -/
noncomputable def cutU (q : ℕ) (hq : 2 * q ≤ d) (n m : ℕ) (u : Phase d → ℝ) (z : Phase d) : ℝ :=
  phi ((m : ℝ) + 1) (cutG q hq n u z)

theorem exists_cut (q : ℕ) (hq : 2 * q ≤ d) {u : Phase d → ℝ} (hu : Continuous u)
    (hc : HasCompactSupport u) (hu0 : ∀ z, 0 ≤ u z) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n m : ℕ, ∫ z, (1 + ‖z.2‖ ^ 2) * (u z - cutU q hq n m u z) ≤ δ := by
  obtain ⟨n, hn⟩ :=
    ((tendsto_loss_cut q hq hu hc hu0).eventually (gt_mem_nhds (half_pos hδ))).exists
  have hGc : Continuous (cutG q hq n u) := (contDiff_angCut q hq _).continuous.mul hu
  have hGs : HasCompactSupport (cutG q hq n u) :=
    hc.mul_left (f := angCut q hq ((n : ℝ) + 1)⁻¹)
  have hG0 : ∀ z, 0 ≤ cutG q hq n u z := fun z => mul_nonneg (angCut_nonneg _ _ _ _) (hu0 z)
  obtain ⟨m, hm⟩ :=
    ((tendsto_loss_phi hGc hGs hG0).eventually (gt_mem_nhds (half_pos hδ))).exists
  refine ⟨n, m, ?_⟩
  have hsplit : ∀ z, (1 + ‖z.2‖ ^ 2) * (u z - cutU q hq n m u z) =
      (1 + ‖z.2‖ ^ 2) * (u z - angCut q hq ((n : ℝ) + 1)⁻¹ z * u z) +
      (1 + ‖z.2‖ ^ 2) * (cutG q hq n u z - phi ((m : ℝ) + 1) (cutG q hq n u z)) := fun z => by
    simp only [cutU, cutG]; ring
  rw [integral_congr_ae (ae_of_all _ hsplit), integral_add]
  · simp only [cutG] at hm ⊢
    linarith
  · exact integrable_wt_mul (hu.sub ((contDiff_angCut q hq _).continuous.mul hu)) (hc.sub hGs)
  · exact integrable_wt_mul (hGc.sub ((contDiff_phi _).continuous.comp hGc))
      (hGs.sub (hGs.comp_left (phi_zero _)))

theorem cutU_facts (q : ℕ) (hq : 2 * q ≤ d) {u : Phase d → ℝ}
    (hus : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) (hc : HasCompactSupport u)
    (hinv : ∀ α z, u (phaseRotation q hq α z) = u z) (hu0 : ∀ z, 0 ≤ u z) (n m : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cutU q hq n m u) ∧ HasCompactSupport (cutU q hq n m u) ∧
      (∀ α z, cutU q hq n m u (phaseRotation q hq α z) = cutU q hq n m u z) ∧
      (∀ z, 0 ≤ cutU q hq n m u z) ∧ (∀ z, cutU q hq n m u z ≤ u z) := by
  have hGs : HasCompactSupport (cutG q hq n u) :=
    hc.mul_left (f := angCut q hq ((n : ℝ) + 1)⁻¹)
  have hG0 : ∀ z, 0 ≤ cutG q hq n u z := fun z => mul_nonneg (angCut_nonneg _ _ _ _) (hu0 z)
  refine ⟨(contDiff_phi _).comp ((contDiff_angCut q hq _).mul hus), hGs.comp_left (phi_zero _),
    fun α z => ?_, fun z => phi_nonneg _ (hG0 z), fun z => ?_⟩
  · simp only [cutU, cutG, angCut_phaseRotation, hinv]
  · refine (phi_le _ (hG0 z)).trans ?_
    have := angCut_le_one q hq ((n : ℝ) + 1)⁻¹ z
    simp only [cutG]
    nlinarith [hu0 z]

theorem cutU_bumpForm (q : ℕ) (hq : 2 * q ≤ d) {u : Phase d → ℝ}
    (hus : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) (hc : HasCompactSupport u)
    (hinv : ∀ α z, u (phaseRotation q hq α z) = u z) (hu0 : ∀ z, 0 ≤ u z) (n m : ℕ)
    (hpos : 0 < ∫ z, cutU q hq n m u z) :
    BumpForm q hq (fun z => cutU q hq n m u z / ∫ z, cutU q hq n m u z) := by
  set M : ℝ := (m : ℝ) + 1 with hMdef
  have hM : 0 < M := by positivity
  have hGsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cutG q hq n u) :=
    (contDiff_angCut q hq _).mul hus
  have hGs : HasCompactSupport (cutG q hq n u) :=
    hc.mul_left (f := angCut q hq ((n : ℝ) + 1)⁻¹)
  have hG0 : ∀ z, 0 ≤ cutG q hq n u z := fun z => mul_nonneg (angCut_nonneg _ _ _ _) (hu0 z)
  have hGinv : ∀ α z, cutG q hq n u (phaseRotation q hq α z) = cutG q hq n u z := fun α z => by
    simp only [cutG, angCut_phaseRotation, hinv]
  obtain ⟨C0, hC0⟩ := hGs.exists_bound_of_continuous hGsm.continuous
  have hC : ∀ z, cutG q hq n u z < C0 + 1 := fun z => by
    have := hC0 z
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self (cutG q hq n u z)]
  have hne : ∃ z, 1 < M * cutG q hq n u z := by
    by_contra h
    push Not at h
    have h0 : ∀ z, cutU q hq n m u z = 0 := fun z => phi_eq_zero (h z)
    simp [h0] at hpos
  have hax : closure {z | 1 < M * cutG q hq n u z} ⊆ {z | ∀ j, angMom q hq j z ≠ 0} := by
    refine (closure_minimal (s := {z | 1 < M * cutG q hq n u z})
      (t := {z | 1 ≤ M * cutG q hq n u z}) (fun z hz => ?_)
      (isClosed_le continuous_const (continuous_const.mul hGsm.continuous))).trans ?_
    · simp only [mem_ofPred_eq] at hz ⊢
      exact hz.le
    intro z hz k
    simp only [mem_ofPred_eq] at hz
    have hGpos : 0 < cutG q hq n u z := by
      by_contra h'
      push Not at h'
      have := mul_nonpos_of_nonneg_of_nonpos hM.le h'
      linarith
    have hB : 0 < angCut q hq ((n : ℝ) + 1)⁻¹ z := by
      by_contra h'
      have h0 : angCut q hq ((n : ℝ) + 1)⁻¹ z = 0 :=
        le_antisymm (not_lt.1 h') (angCut_nonneg _ _ _ _)
      simp [cutG, h0] at hGpos
    exact angMom_ne_zero_of_angCut_pos hB k
  exact (bumpForm_of_profile hq hGsm hGs hG0 hGinv hM hC hne hax).2

/-- The slab-Lipschitz sum does not grow by more than the factor `K` under a `K`-Lipschitz map. -/
theorem slabLip_comp_le {K : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith K φ) (f : Phase d → ℝ) :
    (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν, ⨆ (_ : z ≠ z'),
        edist (φ (f z)) (φ (f z')) / edist z z') ≤
      (K : ℝ≥0∞) * ∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
        ⨆ (_ : z ≠ z'), edist (f z) (f z') / edist z z' := by
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun ν => ?_
  simp only [ENNReal.mul_iSup]
  refine iSup₂_mono fun z _ => iSup₂_mono fun z' _ => iSup_mono fun _ => ?_
  rw [← mul_div_assoc]
  exact ENNReal.div_le_div_right (hφ.edist_le_mul _ _) _

/-- C4.4 (easy cases `s ≤ d - 2 ∨ q = 0`): the cut and profiled approximants keep the approximation
bundle, have positive mass and `BumpForm`. -/
theorem c4_cut_seq {q : ℕ} {s : ℝ} (hq : 2 * q ≤ d) {f₀ : Phase d → ℝ}
    (hf₀ : IsRotationAdmissible s q hq f₀) (hsq : s ≤ (d : ℝ) - 2 ∨ q = 0)
    (g : Phase d → ℝ) (u : ℕ → Phase d → ℝ)
    (hgu :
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
          edist (g z) (g z') / edist z z') < ⊤)) :
    ∃ u' : ℕ → Phase d → ℝ,
      (LowerSemicontinuous g ∧ g =ᵐ[volume] f₀ ∧ (∀ z, 0 ≤ g z) ∧
      (∀ α z, g (phaseRotation q hq α z) = g z) ∧
      (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤ ∧
      (∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u' j) ∧ HasCompactSupport (u' j) ∧
        (∀ α z, u' j (phaseRotation q hq α z) = u' j z) ∧ (∀ z, 0 ≤ u' j z) ∧ (∀ z, u' j z ≤ g z)) ∧
      Tendsto (fun j => ∫ z, (1 + ‖z.2‖ ^ 2) * (f₀ z - u' j z)) atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ z, u' j z) atTop (𝓝 1) ∧
      ((d : ℝ) - 2 < s →
        (∃ Lu : ℝ≥0∞, Lu < ⊤ ∧ ∀ᶠ j in atTop,
          (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν, ⨆ (_ : z ≠ z'),
            edist (u' j z) (u' j z') / edist z z') ≤ Lu) ∧
        (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν, ⨆ (_ : z ≠ z'),
          edist (g z) (g z') / edist z z') < ⊤)) ∧
      ∀ j, 0 < ∫ z, u' j z ∧ BumpForm q hq (fun z => u' j z / ∫ z, u' j z) := by
  obtain ⟨hlsc, hgf, hg0, hginv, hsup, hu, hmom, hmass, hlip⟩ := hgu
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hmass.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  have hch : ∀ j : ℕ, ∃ n m : ℕ,
      ∫ z, (1 + ‖z.2‖ ^ 2) * (u (j + N) z - cutU q hq n m (u (j + N)) z) ≤ 1 / ((j : ℝ) + 3) :=
    fun j => exists_cut q hq (hu (j + N)).1.continuous (hu (j + N)).2.1 (hu (j + N)).2.2.2.1
      (by positivity)
  choose nn mm hnm using hch
  set u' : ℕ → Phase d → ℝ := fun j => cutU q hq (nn j) (mm j) (u (j + N)) with hu'def
  have hf : ∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u' j) ∧ HasCompactSupport (u' j) ∧
      (∀ α z, u' j (phaseRotation q hq α z) = u' j z) ∧ (∀ z, 0 ≤ u' j z) ∧
      (∀ z, u' j z ≤ u (j + N) z) := fun j =>
    cutU_facts q hq (hu (j + N)).1 (hu (j + N)).2.1 (hu (j + N)).2.2.1 (hu (j + N)).2.2.2.1 _ _
  have hint_u : ∀ j, Integrable (u (j + N)) := fun j =>
    (hu (j + N)).1.continuous.integrable_of_hasCompactSupport (hu (j + N)).2.1
  have hint_u' : ∀ j, Integrable (u' j) := fun j =>
    (hf j).1.continuous.integrable_of_hasCompactSupport (hf j).2.1
  -- the mass loss is bounded by the weighted loss
  have hloss0 : ∀ j, 0 ≤ ∫ z, (u (j + N) z - u' j z) := fun j =>
    integral_nonneg fun z => sub_nonneg.2 ((hf j).2.2.2.2 z)
  have hloss : ∀ j, ∫ z, (u (j + N) z - u' j z) ≤ 1 / ((j : ℝ) + 3) := fun j => by
    refine le_trans ?_ (hnm j)
    refine integral_mono ((hint_u j).sub (hint_u' j))
      (integrable_wt_mul ((hu (j + N)).1.continuous.sub (hf j).1.continuous)
        ((hu (j + N)).2.1.sub (hf j).2.1)) fun z => ?_
    exact le_mul_of_one_le_left (sub_nonneg.2 ((hf j).2.2.2.2 z)) (one_le_wt z)
  have hwloss0 : ∀ j, 0 ≤ ∫ z, (1 + ‖z.2‖ ^ 2) * (u (j + N) z - u' j z) := fun j =>
    integral_nonneg fun z => mul_nonneg (by linarith [one_le_wt z]) (sub_nonneg.2 ((hf j).2.2.2.2 z))
  have hsmall : ∀ j : ℕ, 1 / ((j : ℝ) + 3) ≤ 1 / ((j : ℝ) + 1) := fun j =>
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hδ : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hmass_eq : ∀ j, ∫ z, u' j z = (∫ z, u (j + N) z) - ∫ z, (u (j + N) z - u' j z) := fun j => by
    rw [integral_sub (hint_u j) (hint_u' j)]; ring
  have hpos : ∀ j, 0 < ∫ z, u' j z := fun j => by
    rw [hmass_eq j]
    have h1 := hN (j + N) (by omega)
    have h2 := hloss j
    have h3 : 1 / ((j : ℝ) + 3) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    linarith
  refine ⟨u', ⟨hlsc, hgf, hg0, hginv, hsup, fun j => ⟨(hf j).1, (hf j).2.1, (hf j).2.2.1,
    (hf j).2.2.2.1, fun z => ((hf j).2.2.2.2 z).trans ((hu (j + N)).2.2.2.2 z)⟩, ?_, ?_, ?_⟩,
    fun j => ⟨hpos j, ?_⟩⟩
  · -- moment clause
    have hwf : Integrable fun z : Phase d => (1 + ‖z.2‖ ^ 2) * f₀ z := by
      have := hf₀.1.2.1.add hf₀.2.1
      refine this.congr (ae_of_all _ fun z => ?_)
      simp only [Pi.add_apply]; ring
    have hsplit : ∀ j, ∫ z, (1 + ‖z.2‖ ^ 2) * (f₀ z - u' j z) =
        (∫ z, (1 + ‖z.2‖ ^ 2) * (f₀ z - u (j + N) z)) +
          ∫ z, (1 + ‖z.2‖ ^ 2) * (u (j + N) z - u' j z) := fun j => by
      rw [← integral_add]
      · exact integral_congr_ae (ae_of_all _ fun z => by ring)
      · refine (hwf.sub (integrable_wt_mul (hu (j + N)).1.continuous (hu (j + N)).2.1)).congr
          (ae_of_all _ fun z => ?_)
        simp only [Pi.sub_apply]; ring
      · exact integrable_wt_mul ((hu (j + N)).1.continuous.sub (hf j).1.continuous)
          ((hu (j + N)).2.1.sub (hf j).2.1)
    have h1 : Tendsto (fun j => ∫ z, (1 + ‖z.2‖ ^ 2) * (f₀ z - u (j + N) z)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat N).2 hmom
    have h2 : Tendsto (fun j : ℕ => ∫ z, (1 + ‖z.2‖ ^ 2) * (u (j + N) z - u' j z)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ hwloss0
        fun j => (hnm j).trans (hsmall j)
    have := h1.add h2
    rw [add_zero] at this
    exact this.congr fun j => (hsplit j).symm
  · -- mass clause
    have h1 : Tendsto (fun j => ∫ z, u (j + N) z) atTop (𝓝 1) := (tendsto_add_atTop_iff_nat N).2 hmass
    have h2 : Tendsto (fun j : ℕ => ∫ z, (u (j + N) z - u' j z)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ hloss0
        fun j => (hloss j).trans (hsmall j)
    have := h1.sub h2
    rw [sub_zero] at this
    exact this.congr fun j => (hmass_eq j).symm
  · -- slab-Lipschitz clause: above Coulomb only `q = 0` occurs
    intro hs
    obtain rfl : q = 0 := hsq.resolve_left (not_le.2 hs)
    obtain ⟨⟨Lu, hLu, hev⟩, hgl⟩ := hlip hs
    obtain ⟨K, hK⟩ := phi_lipschitz
    refine ⟨⟨(K : ℝ≥0∞) * Lu, ENNReal.mul_lt_top ENNReal.coe_lt_top hLu, ?_⟩, hgl⟩
    filter_upwards [(tendsto_add_atTop_nat N).eventually hev] with j hj
    have heq : u' j = fun z => phi ((mm j : ℝ) + 1) (u (j + N) z) := funext fun z => by
      simp [hu'def, cutU, cutG, angCut]
    rw [heq]
    refine (slabLip_comp_le (hK _ (by positivity)) _).trans ?_
    gcongr
  · exact cutU_bumpForm q hq (hu (j + N)).1 (hu (j + N)).2.1 (hu (j + N)).2.2.1
      (hu (j + N)).2.2.2.1 _ _ (hpos j)

end KineticRiesz.Impl.LaneE.C4
