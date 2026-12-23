module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod
public import KineticRiesz.Frozen.LaneF.BumpForm

/-!
# th:main approximation chain, C4.4 (part 1): the angular cutoff factor

Source l.5403-5408 and l.5484-5508. `ψ(t) = smoothTransition (t - 1)` (zero up to one, one from two on) and
`B_ε(z) = ∏_k ψ(ℓ_k(z)² / ε²)`. The angular momenta are invariant under the phase rotations
(`angMom_phaseRotation`), so `B_ε` is invariant; `B_ε > 0` forces `ℓ_k ≠ 0` for all `k`; the sets
`{ℓ_k = 0}` are Lebesgue-null (`volume_angMom_eq_zero`), so `B_{1/(n+1)} → 1` almost everywhere.
`planeRotation_even'`/`planeRotation_odd'` repeat the proofs of the staged `LaneF.GridJ` lemmas
`planeRotation_even`/`planeRotation_odd` (same statements) to avoid importing GridJ.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open Set MeasureTheory Filter Topology
open KineticRiesz KineticRiesz.LaneF

variable {d : ℕ}

theorem planeRotation_even' (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (x : Pos d) (j : Fin q) :
    (planeRotation q hq α x).ofLp ⟨2 * j.val, by omega⟩ =
      Real.cos (α j) * x.ofLp ⟨2 * j.val, by omega⟩ - Real.sin (α j) * x.ofLp ⟨2 * j.val + 1, by omega⟩ := by
  have h1 : (2 * j.val) / 2 < q := by omega
  have h2 : (2 * j.val) % 2 = 0 := by omega
  have hj : (⟨2 * j.val / 2, h1⟩ : Fin q) = j := Fin.ext (by simp)
  simp only [planeRotation, h1, h2, dite_true, hj]

theorem planeRotation_odd' (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (x : Pos d) (j : Fin q) :
    (planeRotation q hq α x).ofLp ⟨2 * j.val + 1, by omega⟩ =
      Real.sin (α j) * x.ofLp ⟨2 * j.val, by omega⟩ + Real.cos (α j) * x.ofLp ⟨2 * j.val + 1, by omega⟩ := by
  have h1 : (2 * j.val + 1) / 2 < q := by omega
  have h2 : ¬ (2 * j.val + 1) % 2 = 0 := by omega
  have hj : (⟨(2 * j.val + 1) / 2, h1⟩ : Fin q) = j := Fin.ext (by simp; omega)
  have hc : (⟨2 * j.val + 1 - 1, by omega⟩ : Fin d) = ⟨2 * j.val, by omega⟩ := Fin.ext (by simp)
  simp only [planeRotation, h1, h2, dite_true, dite_false, hj, hc]

/-- The angular momenta are invariant under the simultaneous plane rotations. -/
theorem angMom_phaseRotation (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (k : Fin q) (z : Phase d) :
    angMom q hq k (phaseRotation q hq α z) = angMom q hq k z := by
  unfold angMom phaseRotation
  simp only
  rw [planeRotation_even', planeRotation_odd', planeRotation_even', planeRotation_odd']
  linear_combination
    (z.1.ofLp ⟨2 * k.val, by omega⟩ * z.2.ofLp ⟨2 * k.val + 1, by omega⟩ -
      z.1.ofLp ⟨2 * k.val + 1, by omega⟩ * z.2.ofLp ⟨2 * k.val, by omega⟩) *
      Real.sin_sq_add_cos_sq (α k)

theorem contDiff_coord_fst (i : Fin d) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z : Phase d => z.1.ofLp i := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) |>.comp
    (contDiff_fst (𝕜 := ℝ) (E := Pos d) (F := Pos d))
  convert h using 1
  funext z
  simp

theorem contDiff_coord_snd (i : Fin d) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z : Phase d => z.2.ofLp i := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) |>.comp
    (contDiff_snd (𝕜 := ℝ) (E := Pos d) (F := Pos d))
  convert h using 1
  funext z
  simp

theorem contDiff_angMom (q : ℕ) (hq : 2 * q ≤ d) (k : Fin q) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (angMom q hq k) :=
  ((contDiff_coord_fst _).mul (contDiff_coord_snd _)).sub
    ((contDiff_coord_fst _).mul (contDiff_coord_snd _))

/-- `ψ(t) = smoothTransition (t - 1)`. -/
noncomputable def psi (t : ℝ) : ℝ := Real.smoothTransition (t - 1)

theorem contDiff_psi : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) psi :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem psi_nonneg (t : ℝ) : 0 ≤ psi t := Real.smoothTransition.nonneg _

theorem psi_le_one (t : ℝ) : psi t ≤ 1 := Real.smoothTransition.le_one _

theorem psi_eq_one {t : ℝ} (ht : 2 ≤ t) : psi t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem psi_pos_iff {t : ℝ} : 0 < psi t ↔ 1 < t := by
  refine ⟨fun h => ?_, fun h => Real.smoothTransition.pos_of_pos (by linarith)⟩
  by_contra h'
  have : psi t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [not_lt.1 h'])
  linarith

/-- The angular cutoff factor `B_ε(z) = ∏_k ψ(ℓ_k(z)² / ε²)`. -/
noncomputable def angCut (q : ℕ) (hq : 2 * q ≤ d) (ε : ℝ) (z : Phase d) : ℝ :=
  ∏ k : Fin q, psi (angMom q hq k z ^ 2 / ε ^ 2)

theorem contDiff_angCut (q : ℕ) (hq : 2 * q ≤ d) (ε : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (angCut q hq ε) := by
  unfold angCut
  refine contDiff_prod fun k _ => contDiff_psi.comp ?_
  exact ((contDiff_angMom q hq k).pow 2).div_const _

theorem angCut_nonneg (q : ℕ) (hq : 2 * q ≤ d) (ε : ℝ) (z : Phase d) : 0 ≤ angCut q hq ε z :=
  Finset.prod_nonneg fun _ _ => psi_nonneg _

theorem angCut_le_one (q : ℕ) (hq : 2 * q ≤ d) (ε : ℝ) (z : Phase d) : angCut q hq ε z ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => psi_nonneg _) fun _ _ => psi_le_one _

theorem angCut_phaseRotation (q : ℕ) (hq : 2 * q ≤ d) (ε : ℝ) (α : Fin q → ℝ) (z : Phase d) :
    angCut q hq ε (phaseRotation q hq α z) = angCut q hq ε z := by
  simp only [angCut, angMom_phaseRotation]

theorem angMom_ne_zero_of_angCut_pos {q : ℕ} {hq : 2 * q ≤ d} {ε : ℝ} {z : Phase d}
    (h : 0 < angCut q hq ε z) (k : Fin q) : angMom q hq k z ≠ 0 := by
  intro h0
  have hk : psi (angMom q hq k z ^ 2 / ε ^ 2) = 0 := by
    rw [h0]; simp [psi]
  have : angCut q hq ε z = 0 := Finset.prod_eq_zero (Finset.mem_univ k) hk
  linarith

theorem angCut_eventually_one {q : ℕ} {hq : 2 * q ≤ d} {z : Phase d} (hz : ∀ k, angMom q hq k z ≠ 0) :
    ∀ᶠ n : ℕ in atTop, angCut q hq ((n : ℝ) + 1)⁻¹ z = 1 := by
  have hk : ∀ k : Fin q, ∀ᶠ n : ℕ in atTop, psi (angMom q hq k z ^ 2 / (((n : ℝ) + 1)⁻¹) ^ 2) = 1 := by
    intro k
    have hl : 0 < angMom q hq k z ^ 2 := by positivity [hz k]
    obtain ⟨N, hN⟩ := exists_nat_ge (2 / angMom q hq k z ^ 2)
    filter_upwards [eventually_ge_atTop N] with n hn
    refine psi_eq_one ?_
    have hn' : 2 / angMom q hq k z ^ 2 ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
    rw [div_le_iff₀ hl] at hn'
    rw [inv_pow, div_inv_eq_mul]
    nlinarith [sq_nonneg ((n : ℝ)), (by positivity : (0 : ℝ) ≤ n)]
  filter_upwards [eventually_all.2 hk] with n hn
  unfold angCut
  exact Finset.prod_eq_one fun k _ => hn k

/-- A hyperplane `{ℓ = 0}` of a nonzero linear functional is null. -/
theorem volume_ker_eq_zero (ℓ : Pos d →L[ℝ] ℝ) {w : Pos d} (hw : ℓ w ≠ 0) :
    volume {x : Pos d | ℓ x = 0} = 0 := by
  have hset : {x : Pos d | ℓ x = 0} = (LinearMap.ker (ℓ : Pos d →ₗ[ℝ] ℝ) : Set (Pos d)) := by
    ext x; simp
  rw [hset]
  refine Measure.addHaar_submodule _ _ fun htop => hw ?_
  have : w ∈ LinearMap.ker (ℓ : Pos d →ₗ[ℝ] ℝ) := htop ▸ Submodule.mem_top
  simpa using this

/-- The zero sets of the angular momenta are Lebesgue-null. -/
theorem volume_angMom_eq_zero (q : ℕ) (hq : 2 * q ≤ d) (k : Fin q) :
    volume {z : Phase d | angMom q hq k z = 0} = 0 := by
  set i0 : Fin d := ⟨2 * k.val, by omega⟩
  set i1 : Fin d := ⟨2 * k.val + 1, by omega⟩
  have hi : i1 ≠ i0 := fun h => by
    have := congrArg Fin.val h
    simp [i0, i1] at this
  have hmeas : MeasurableSet {z : Phase d | angMom q hq k z = 0} :=
    (isClosed_eq (contDiff_angMom q hq k).continuous continuous_const).measurableSet
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hmeas]
  have hx : ∀ᵐ x : Pos d, x.ofLp i0 ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    exact volume_ker_eq_zero (EuclideanSpace.proj i0) (w := EuclideanSpace.single i0 1) (by simp)
  filter_upwards [hx] with x hx0
  have hslice : Prod.mk x ⁻¹' {z : Phase d | angMom q hq k z = 0} =
      {v : Pos d | (x.ofLp i0 • EuclideanSpace.proj (𝕜 := ℝ) i1 -
        x.ofLp i1 • EuclideanSpace.proj (𝕜 := ℝ) i0) v = 0} := by
    ext v
    simp [angMom, i0, i1]
  rw [hslice]
  exact volume_ker_eq_zero _ (w := EuclideanSpace.single i1 1) (by simp [hi, hx0])

/-- Almost every phase point has all angular momenta nonzero. -/
theorem ae_angMom_ne_zero (q : ℕ) (hq : 2 * q ≤ d) :
    ∀ᵐ z : Phase d, ∀ k, angMom q hq k z ≠ 0 := by
  rw [ae_all_iff]
  intro k
  rw [ae_iff]
  simpa using volume_angMom_eq_zero q hq k

/-- `B_{1/(n+1)} → 1` almost everywhere. -/
theorem ae_tendsto_angCut (q : ℕ) (hq : 2 * q ≤ d) :
    ∀ᵐ z : Phase d, Tendsto (fun n : ℕ => angCut q hq ((n : ℝ) + 1)⁻¹ z) atTop (𝓝 1) := by
  filter_upwards [ae_angMom_ne_zero q hq] with z hz
  exact tendsto_const_nhds.congr' (EventuallyEq.symm (angCut_eventually_one hz))

end KineticRiesz.Impl.LaneE.C4
