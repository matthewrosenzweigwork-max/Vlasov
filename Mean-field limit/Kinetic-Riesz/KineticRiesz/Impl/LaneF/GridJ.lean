module

public import KineticRiesz.Frozen.LaneF.OrbitExcess
public import KineticRiesz.Frozen.LaneF.PlaneRadius
public import KineticRiesz.Frozen.LaneF.GridDist
public import KineticRiesz.Frozen.LaneF.AngAvgForce
public import KineticRiesz.Frozen.Shared.rieszForce
public import KineticRiesz.Frozen.Shared.planeRotation
public import KineticRiesz.Frozen.Shared.Pos
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Lane F helper `gridJ_bound` (eq:gridJ, l.3917-3919; proof l.3922-3936)

Bounds on the angular average `J(x,x') = ∫_{𝕋^q} K_s(x - O_α x') dα/(2π)^q` on a compact set with radii
bounded below: `|J| ≲ D^{-a}` and `|∇_{x,x'} J| ≲ D^{-a-1}` for `D = D(x,x') > 0`, `a = p/2 + e`.

The definitions `orbitExcess`, `planeRadius`, `gridDist`, `angAvgForce` are imported from the sealed definition anchors
`KineticRiesz.Frozen.LaneF.*` (namespace `KineticRiesz.LaneF`).
-/

set_option autoImplicit false

public section

open MeasureTheory Set

namespace KineticRiesz.Impl.LaneF

open KineticRiesz KineticRiesz.LaneF Real

/-! ### 1. Geometry: `|x - O_α x'|² = D² + ∑_j 2 r_j r'_j (1 - cos(α_j - φ_j))` -/

theorem sum_split_planes {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (f : Fin d → ℝ) :
    ∑ i, f i = ∑ j : Fin q, (f ⟨2 * j.val, by omega⟩ + f ⟨2 * j.val + 1, by omega⟩) +
      ∑ c ∈ Finset.univ.filter (fun c : Fin d => 2 * q ≤ c.val), f c := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin d => c.val < 2 * q)]
  congr 1
  · have h2 : ∀ j : Fin q, f ⟨2 * j.val, by omega⟩ + f ⟨2 * j.val + 1, by omega⟩ =
        ∑ b : Fin 2, f ⟨2 * j.val + b.val, by omega⟩ := by
      intro j; rw [Fin.sum_univ_two]; rfl
    rw [Finset.sum_congr rfl (fun j _ => h2 j), ← Fintype.sum_prod_type']
    refine Finset.sum_bij' (fun c hc => ((⟨c.val / 2, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc; omega⟩ : Fin q),
        (⟨c.val % 2, by omega⟩ : Fin 2)))
      (fun p _ => (⟨2 * p.1.val + p.2.val, by omega⟩ : Fin d)) ?_ ?_ ?_ ?_ ?_
    · intro c _; simp
    · intro p _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro c _; ext; simp only; omega
    · intro p _; ext <;> simp only <;> omega
    · intro c _; congr 1; ext; simp only; omega
  · exact Finset.sum_congr (by ext c; simp) (fun _ _ => rfl)

/-- Plane identity: `|a - R_θ b|² = (|a| - |b|)² + 2|a||b|(1 - cos(θ - φ))` with `φ = arg a - arg b`. -/
theorem plane_dist_sq (a0 a1 b0 b1 θ : ℝ) :
    (a0 - (Real.cos θ * b0 - Real.sin θ * b1)) ^ 2 + (a1 - (Real.sin θ * b0 + Real.cos θ * b1)) ^ 2 =
      (Real.sqrt (a0 ^ 2 + a1 ^ 2) - Real.sqrt (b0 ^ 2 + b1 ^ 2)) ^ 2 +
        2 * Real.sqrt (a0 ^ 2 + a1 ^ 2) * Real.sqrt (b0 ^ 2 + b1 ^ 2) *
          (1 - Real.cos (θ - (Complex.arg ⟨a0, a1⟩ - Complex.arg ⟨b0, b1⟩))) := by
  set za : ℂ := ⟨a0, a1⟩
  set zb : ℂ := ⟨b0, b1⟩
  have hra : ‖za‖ = Real.sqrt (a0 ^ 2 + a1 ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]; ring_nf
  have hrb : ‖zb‖ = Real.sqrt (b0 ^ 2 + b1 ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]; ring_nf
  have ha0 : ‖za‖ * Real.cos (Complex.arg za) = a0 := Complex.norm_mul_cos_arg za
  have ha1 : ‖za‖ * Real.sin (Complex.arg za) = a1 := Complex.norm_mul_sin_arg za
  have hb0 : ‖zb‖ * Real.cos (Complex.arg zb) = b0 := Complex.norm_mul_cos_arg zb
  have hb1 : ‖zb‖ * Real.sin (Complex.arg zb) = b1 := Complex.norm_mul_sin_arg zb
  rw [← hra, ← hrb, ← ha0, ← ha1, ← hb0, ← hb1]
  set r := ‖za‖
  set ρ := ‖zb‖
  set A := Complex.arg za
  set B := Complex.arg zb
  have hA := Real.sin_sq_add_cos_sq A
  have hB := Real.sin_sq_add_cos_sq B
  have hθ := Real.sin_sq_add_cos_sq θ
  rw [Real.cos_sub θ (A - B), Real.cos_sub A B, Real.sin_sub A B]
  linear_combination r ^ 2 * hA + ρ ^ 2 * ((Real.cos θ ^ 2 + Real.sin θ ^ 2) * hB + hθ)

theorem planeRotation_even {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (x : Pos d) (j : Fin q) :
    (planeRotation q hq α x).ofLp ⟨2 * j.val, by omega⟩ =
      Real.cos (α j) * x.ofLp ⟨2 * j.val, by omega⟩ - Real.sin (α j) * x.ofLp ⟨2 * j.val + 1, by omega⟩ := by
  have h1 : (2 * j.val) / 2 < q := by omega
  have h2 : (2 * j.val) % 2 = 0 := by omega
  have hj : (⟨2 * j.val / 2, h1⟩ : Fin q) = j := Fin.ext (by simp)
  simp only [planeRotation, h1, h2, dite_true, hj]

theorem planeRotation_odd {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (x : Pos d) (j : Fin q) :
    (planeRotation q hq α x).ofLp ⟨2 * j.val + 1, by omega⟩ =
      Real.sin (α j) * x.ofLp ⟨2 * j.val, by omega⟩ + Real.cos (α j) * x.ofLp ⟨2 * j.val + 1, by omega⟩ := by
  have h1 : (2 * j.val + 1) / 2 < q := by omega
  have h2 : ¬ (2 * j.val + 1) % 2 = 0 := by omega
  have hj : (⟨(2 * j.val + 1) / 2, h1⟩ : Fin q) = j := Fin.ext (by simp; omega)
  have hc : (⟨2 * j.val + 1 - 1, by omega⟩ : Fin d) = ⟨2 * j.val, by omega⟩ := Fin.ext (by simp)
  simp only [planeRotation, h1, h2, dite_true, dite_false, hj, hc]

theorem planeRotation_rest {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (x : Pos d) (c : Fin d)
    (hc : 2 * q ≤ c.val) : (planeRotation q hq α x).ofLp c = x.ofLp c := by
  have h1 : ¬ c.val / 2 < q := by omega
  simp only [planeRotation, h1, dite_false]

/-- The phase `φ_j = arg(x^{(j)}) - arg(x'^{(j)})`. -/
noncomputable def rotPhase {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) (j : Fin q) : ℝ :=
  Complex.arg ⟨x.ofLp ⟨2 * j.val, by omega⟩, x.ofLp ⟨2 * j.val + 1, by omega⟩⟩ -
    Complex.arg ⟨x'.ofLp ⟨2 * j.val, by omega⟩, x'.ofLp ⟨2 * j.val + 1, by omega⟩⟩

theorem rotPhase_mem {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) (j : Fin q) :
    -(2 * π) < rotPhase q hq x x' j ∧ rotPhase q hq x x' j < 2 * π := by
  unfold rotPhase
  constructor <;>
  linarith [Complex.neg_pi_lt_arg (⟨x.ofLp ⟨2 * j.val, by omega⟩, x.ofLp ⟨2 * j.val + 1, by omega⟩⟩ : ℂ),
    Complex.arg_le_pi (⟨x.ofLp ⟨2 * j.val, by omega⟩, x.ofLp ⟨2 * j.val + 1, by omega⟩⟩ : ℂ),
    Complex.neg_pi_lt_arg (⟨x'.ofLp ⟨2 * j.val, by omega⟩, x'.ofLp ⟨2 * j.val + 1, by omega⟩⟩ : ℂ),
    Complex.arg_le_pi (⟨x'.ofLp ⟨2 * j.val, by omega⟩, x'.ofLp ⟨2 * j.val + 1, by omega⟩⟩ : ℂ)]

theorem gridDist_sq {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) :
    gridDist q hq x x' ^ 2 = ∑ j : Fin q, (planeRadius q hq j x - planeRadius q hq j x') ^ 2 +
      ∑ c ∈ Finset.univ.filter (fun c : Fin d => 2 * q ≤ c.val), (x.ofLp c - x'.ofLp c) ^ 2 := by
  unfold gridDist
  rw [Real.sq_sqrt (by positivity)]

/-- `|x - O_α x'|² = D(x,x')² + ∑_j 2 r_j(x) r_j(x') (1 - cos(α_j - φ_j))`. -/
theorem dist_rot_sq {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) (α : Fin q → ℝ) :
    ‖x - planeRotation q hq α x'‖ ^ 2 = gridDist q hq x x' ^ 2 +
      ∑ j : Fin q, 2 * planeRadius q hq j x * planeRadius q hq j x' *
        (1 - Real.cos (α j - rotPhase q hq x x' j)) := by
  rw [EuclideanSpace.real_norm_sq_eq, sum_split_planes q hq, gridDist_sq, add_comm (∑ j : Fin q, _ ^ 2),
    add_assoc, ← Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl (fun c hc => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp only [PiLp.sub_apply, planeRotation_rest q hq α x' c hc]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [PiLp.sub_apply, planeRotation_even, planeRotation_odd]
    rw [plane_dist_sq]
    simp only [planeRadius, rotPhase]

theorem gridDist_nonneg {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) : 0 ≤ gridDist q hq x x' :=
  Real.sqrt_nonneg _

theorem planeRadius_nonneg {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (j : Fin q) (x : Pos d) :
    0 ≤ planeRadius q hq j x := Real.sqrt_nonneg _

/-- `D(x,x') ≤ |x - O_α x'|` for every `α`. -/
theorem gridDist_le_dist_rot {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) (α : Fin q → ℝ) :
    gridDist q hq x x' ≤ ‖x - planeRotation q hq α x'‖ := by
  have h := dist_rot_sq q hq x x' α
  have hs : 0 ≤ ∑ j : Fin q, 2 * planeRadius q hq j x * planeRadius q hq j x' *
      (1 - Real.cos (α j - rotPhase q hq x x' j)) := by
    apply Finset.sum_nonneg; intro j _
    have := Real.cos_le_one (α j - rotPhase q hq x x' j)
    have := planeRadius_nonneg q hq j x
    have := planeRadius_nonneg q hq j x'
    have : 0 ≤ 1 - Real.cos (α j - rotPhase q hq x x' j) := by linarith
    positivity
  exact (pow_le_pow_iff_left₀ (gridDist_nonneg q hq x x') (norm_nonneg _) two_ne_zero).1
    (by rw [h]; linarith)

theorem one_sub_cos_ge {t : ℝ} (ht : |t| ≤ π) : 2 / π ^ 2 * t ^ 2 ≤ 1 - Real.cos t := by
  set u := |t| / 2 with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ π / 2 := by rw [hu]; linarith
  have hs := Real.mul_le_sin hu0 hu1
  have h2 : Real.cos (2 * u) = 2 * Real.cos u ^ 2 - 1 := Real.cos_two_mul u
  have h3 : 2 * u = |t| := by rw [hu]; ring
  rw [h3, Real.cos_abs] at h2
  have hsc := Real.sin_sq_add_cos_sq u
  have hpos : 0 ≤ 2 / π * u := by positivity
  have hsq : (2 / π * u) ^ 2 ≤ Real.sin u ^ 2 := pow_le_pow_left₀ hpos hs 2
  have hut : u ^ 2 = t ^ 2 / 4 := by rw [hu, div_pow, sq_abs]; ring
  have hpi : 0 < π := Real.pi_pos
  have e : (2 / π * u) ^ 2 = 4 / π ^ 2 * u ^ 2 := by field_simp; ring
  rw [h2]
  rw [e, hut] at hsq
  have e2 : 2 / π ^ 2 * t ^ 2 = 2 * (4 / π ^ 2 * (t ^ 2 / 4)) := by ring
  rw [e2]
  linarith

theorem exists_shift (t : ℝ) (h1 : -(3 * π) ≤ t) (h2 : t ≤ 5 * π) :
    ∃ k : Fin 4, |t - ((k : ℝ) - 1) * (2 * π)| ≤ π := by
  have hpi := Real.pi_pos
  by_cases a : t ≤ -π
  · exact ⟨0, by rw [abs_le]; constructor <;> simp <;> linarith⟩
  by_cases b : t ≤ π
  · exact ⟨1, by rw [abs_le]; constructor <;> simp <;> linarith⟩
  by_cases c : t ≤ 3 * π
  · exact ⟨2, by rw [abs_le]; constructor <;> norm_num <;> linarith⟩
  · exact ⟨3, by rw [abs_le]; constructor <;> norm_num <;> linarith⟩

/-- The translates `φ_j + 2π(k_j - 1)`, `k_j ∈ {0,1,2,3}`. -/
noncomputable def shiftVec {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) (κ : Fin q → Fin 4) :
    Fin q → ℝ :=
  fun j => rotPhase q hq x x' j + ((κ j : ℝ) - 1) * (2 * π)

theorem sup_norm_sq_le_sum {q : ℕ} (u : Fin q → ℝ) : ‖u‖ ^ 2 ≤ ∑ j, u j ^ 2 := by
  have hS : 0 ≤ ∑ j, u j ^ 2 := by positivity
  have h : ‖u‖ ≤ Real.sqrt (∑ j, u j ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 (fun j => ?_)
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => u j ^ 2)
      (fun j _ => sq_nonneg (u j)) (Finset.mem_univ j))
  calc ‖u‖ ^ 2 ≤ Real.sqrt (∑ j, u j ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = ∑ j, u j ^ 2 := Real.sq_sqrt hS

/-- On the box `[0,2π]^q`, with radii `≥ δ`: `D² + (4δ²/π²)|α - ψ_κ|_∞² ≤ |x - O_α x'|²` for some `κ`. -/
theorem dist_rot_sq_ge {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) (δ : ℝ) (hδ : 0 ≤ δ)
    (hx : ∀ j, δ ≤ planeRadius q hq j x) (hx' : ∀ j, δ ≤ planeRadius q hq j x')
    (α : Fin q → ℝ) (hα : α ∈ Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * π))) :
    ∃ κ : Fin q → Fin 4, gridDist q hq x x' ^ 2 + 4 * δ ^ 2 / π ^ 2 * ‖α - shiftVec q hq x x' κ‖ ^ 2 ≤
      ‖x - planeRotation q hq α x'‖ ^ 2 := by
  have hpi := Real.pi_pos
  have hmem : ∀ j, -(3 * π) ≤ α j - rotPhase q hq x x' j ∧ α j - rotPhase q hq x x' j ≤ 5 * π := by
    intro j
    have h1 := hα j (Set.mem_univ j)
    have h2 := rotPhase_mem q hq x x' j
    constructor <;> linarith [h1.1, h1.2]
  choose κ hκ using fun j => exists_shift _ (hmem j).1 (hmem j).2
  refine ⟨κ, ?_⟩
  rw [dist_rot_sq]
  have hterm : ∀ j : Fin q, 4 * δ ^ 2 / π ^ 2 * (α - shiftVec q hq x x' κ) j ^ 2 ≤
      2 * planeRadius q hq j x * planeRadius q hq j x' * (1 - Real.cos (α j - rotPhase q hq x x' j)) := by
    intro j
    have hu : (α - shiftVec q hq x x' κ) j =
        α j - rotPhase q hq x x' j - ((κ j : ℝ) - 1) * (2 * π) := by
      simp only [Pi.sub_apply, shiftVec]; ring
    have hcos : Real.cos (α j - rotPhase q hq x x' j) = Real.cos ((α - shiftVec q hq x x' κ) j) := by
      rw [hu]
      have := Real.cos_sub_int_mul_two_pi (α j - rotPhase q hq x x' j) ((κ j : ℤ) - 1)
      push_cast at this
      rw [this]
    rw [hcos]
    have hc := one_sub_cos_ge (t := (α - shiftVec q hq x x' κ) j) (by rw [hu]; exact hκ j)
    have hr : δ * δ ≤ planeRadius q hq j x * planeRadius q hq j x' :=
      mul_le_mul (hx j) (hx' j) hδ (planeRadius_nonneg q hq j x)
    have h1c : 0 ≤ 1 - Real.cos ((α - shiftVec q hq x x' κ) j) := by
      linarith [Real.cos_le_one ((α - shiftVec q hq x x' κ) j)]
    have hsq : 0 ≤ (α - shiftVec q hq x x' κ) j ^ 2 := sq_nonneg _
    calc 4 * δ ^ 2 / π ^ 2 * (α - shiftVec q hq x x' κ) j ^ 2
        = 2 * (δ * δ) * (2 / π ^ 2 * (α - shiftVec q hq x x' κ) j ^ 2) := by ring
      _ ≤ 2 * (planeRadius q hq j x * planeRadius q hq j x') *
          (1 - Real.cos ((α - shiftVec q hq x x' κ) j)) := by
        apply mul_le_mul (by linarith) hc (by positivity) (by nlinarith [mul_self_nonneg δ])
      _ = _ := by ring
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hterm j)
  rw [← Finset.mul_sum] at hsum
  have hn := sup_norm_sq_le_sum (α - shiftVec q hq x x' κ)
  have hc0 : 0 ≤ 4 * δ ^ 2 / π ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hn hc0
  linarith

/-! ### 2. The model integral on `ℝ^q` (sup norm) -/

theorem kernel_eq {q : ℕ} {D c γ : ℝ} (hD : 0 < D) (hc : 0 < c) (u : Fin q → ℝ) :
    (D ^ 2 + c * ‖u‖ ^ 2) ^ (-γ / 2) =
      D ^ (-γ) * (1 + ‖(Real.sqrt c / D) • u‖ ^ 2) ^ (-γ / 2) := by
  have hR : 0 < Real.sqrt c / D := by positivity
  have h1 : D ^ 2 + c * ‖u‖ ^ 2 = D ^ 2 * (1 + ‖(Real.sqrt c / D) • u‖ ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, mul_pow, div_pow, Real.sq_sqrt hc.le]
    field_simp
  rw [h1, Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hD.le]
  congr 1; push_cast; ring

theorem kernel_integrable {q : ℕ} {D c γ : ℝ} (hD : 0 < D) (hc : 0 < c) (hγ : (q : ℝ) < γ) :
    Integrable (fun u : Fin q → ℝ => (D ^ 2 + c * ‖u‖ ^ 2) ^ (-γ / 2)) := by
  have hR : Real.sqrt c / D ≠ 0 := by positivity
  have hg : Integrable (fun w : Fin q → ℝ => ((1 : ℝ) + ‖w‖ ^ 2) ^ (-γ / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by rw [Module.finrank_fin_fun]; exact hγ)
  have := (hg.comp_smul hR).const_mul (D ^ (-γ))
  refine this.congr (Filter.Eventually.of_forall fun u => ?_)
  simp only
  rw [kernel_eq hD hc]

theorem kernel_integral {q : ℕ} {D c γ : ℝ} (hD : 0 < D) (hc : 0 < c) :
    ∫ u : Fin q → ℝ, (D ^ 2 + c * ‖u‖ ^ 2) ^ (-γ / 2) =
      D ^ ((q : ℝ) - γ) * (Real.sqrt c)⁻¹ ^ q * ∫ w : Fin q → ℝ, ((1 : ℝ) + ‖w‖ ^ 2) ^ (-γ / 2) := by
  simp_rw [kernel_eq hD hc]
  rw [integral_const_mul, Measure.integral_comp_smul volume (fun w : Fin q → ℝ => ((1 : ℝ) + ‖w‖ ^ 2) ^ (-γ / 2)),
    Module.finrank_fin_fun, smul_eq_mul]
  have hc' : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  rw [abs_of_pos (by positivity), ← inv_pow, inv_div, div_pow,
    Real.rpow_sub hD, Real.rpow_natCast, Real.rpow_neg hD.le]
  have hp : Real.sqrt c ^ q ≠ 0 := pow_ne_zero _ hc'.ne'
  rw [inv_pow]
  field_simp

/-! ### 3. The box integral `∫_{[0,2π]^q} |x - O_α x'|^{-γ} dα ≲ D^{q - max(γ, q+1)}` -/

theorem continuous_planeRotation {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (x : Pos d) :
    Continuous (fun α : Fin q → ℝ => planeRotation q hq α x) := by
  unfold planeRotation
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  split_ifs <;> fun_prop

/-- The box `[0,2π]^q`. -/
abbrev torusBox (q : ℕ) : Set (Fin q → ℝ) := Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * π))

theorem box_integral_le {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) (δ : ℝ) (hδ : 0 < δ)
    (hx : ∀ j, δ ≤ planeRadius q hq j x) (hx' : ∀ j, δ ≤ planeRadius q hq j x')
    (M : ℝ) (hM : ∀ α, ‖x - planeRotation q hq α x'‖ ≤ M) (hD : 0 < gridDist q hq x x')
    (γ : ℝ) :
    IntegrableOn (fun α => ‖x - planeRotation q hq α x'‖ ^ (-γ)) (torusBox q) ∧
    ∫ α in torusBox q, ‖x - planeRotation q hq α x'‖ ^ (-γ) ≤
      M ^ (max γ (q + 1) - γ) * 4 ^ q * (Real.sqrt (4 * δ ^ 2 / π ^ 2))⁻¹ ^ q *
        (∫ w : Fin q → ℝ, ((1 : ℝ) + ‖w‖ ^ 2) ^ (-(max γ (q + 1)) / 2)) *
        gridDist q hq x x' ^ ((q : ℝ) - max γ (q + 1)) := by
  set D := gridDist q hq x x'
  set c : ℝ := 4 * δ ^ 2 / π ^ 2 with hcdef
  set γ' : ℝ := max γ (q + 1) with hγ'def
  have hc : 0 < c := by positivity
  have hγγ' : γ ≤ γ' := le_max_left _ _
  have hqγ' : (q : ℝ) < γ' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hv : ∀ α, D ≤ ‖x - planeRotation q hq α x'‖ := gridDist_le_dist_rot q hq x x'
  have hvpos : ∀ α, 0 < ‖x - planeRotation q hq α x'‖ := fun α => lt_of_lt_of_le hD (hv α)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set G : (Fin q → ℝ) → ℝ := fun u => (D ^ 2 + c * ‖u‖ ^ 2) ^ (-γ' / 2) with hG
  have hGint : Integrable G := kernel_integrable hD hc hqγ'
  have hGnn : ∀ u, 0 ≤ G u := fun u => Real.rpow_nonneg (by positivity) _
  set S : (Fin q → ℝ) → ℝ := fun α =>
    M ^ (γ' - γ) * ∑ κ : Fin q → Fin 4, G (α - shiftVec q hq x x' κ) with hS
  have hSint : Integrable S :=
    (integrable_finsetSum _ (fun κ _ => hGint.comp_sub_right (shiftVec q hq x x' κ))).const_mul _
  have hcont : Continuous (fun α => ‖x - planeRotation q hq α x'‖ ^ (-γ)) :=
    (continuous_const.sub (continuous_planeRotation q hq x')).norm.rpow_const
      (fun α => Or.inl (hvpos α).ne')
  have hcpt : IsCompact (torusBox q) := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hfint : IntegrableOn (fun α => ‖x - planeRotation q hq α x'‖ ^ (-γ)) (torusBox q) :=
    hcont.continuousOn.integrableOn_compact hcpt
  refine ⟨hfint, ?_⟩
  have hpt : ∀ α ∈ torusBox q, ‖x - planeRotation q hq α x'‖ ^ (-γ) ≤ S α := by
    intro α hα
    obtain ⟨κ, hκ⟩ := dist_rot_sq_ge q hq x x' δ hδ.le hx hx' α hα
    set v := ‖x - planeRotation q hq α x'‖
    have h1 : v ^ (-γ) = v ^ (γ' - γ) * v ^ (-γ') := by
      rw [← Real.rpow_add (hvpos α)]; congr 1; ring
    have h2 : v ^ (γ' - γ) ≤ M ^ (γ' - γ) :=
      Real.rpow_le_rpow (norm_nonneg _) (hM α) (by linarith)
    have h3 : v ^ (-γ') = (v ^ 2) ^ (-γ' / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
    have h4 : (v ^ 2) ^ (-γ' / 2) ≤ G (α - shiftVec q hq x x' κ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hκ (by linarith)
    have h5 : G (α - shiftVec q hq x x' κ) ≤ ∑ κ' : Fin q → Fin 4, G (α - shiftVec q hq x x' κ') :=
      Finset.single_le_sum (f := fun κ' => G (α - shiftVec q hq x x' κ')) (fun κ' _ => hGnn _)
        (Finset.mem_univ κ)
    have h6 : 0 ≤ v ^ (-γ') := Real.rpow_nonneg (norm_nonneg _) _
    rw [h1]
    calc v ^ (γ' - γ) * v ^ (-γ') ≤ M ^ (γ' - γ) * v ^ (-γ') := mul_le_mul_of_nonneg_right h2 h6
      _ ≤ S α := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hM0 _)
        rw [h3]; exact h4.trans h5
  have hbox : MeasurableSet (torusBox q) := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hSnn : ∀ α, 0 ≤ S α := fun α =>
    mul_nonneg (Real.rpow_nonneg hM0 _) (Finset.sum_nonneg (fun κ _ => hGnn _))
  calc ∫ α in torusBox q, ‖x - planeRotation q hq α x'‖ ^ (-γ)
      ≤ ∫ α in torusBox q, S α := setIntegral_mono_on hfint hSint.integrableOn hbox hpt
    _ ≤ ∫ α, S α := setIntegral_le_integral hSint (Filter.Eventually.of_forall hSnn)
    _ = M ^ (γ' - γ) * ∑ κ : Fin q → Fin 4, ∫ α, G (α - shiftVec q hq x x' κ) := by
        rw [integral_const_mul, integral_finsetSum _ (fun κ _ => hGint.comp_sub_right _)]
    _ = M ^ (γ' - γ) * (4 ^ q * ∫ u, G u) := by
        congr 1
        simp_rw [integral_sub_right_eq_self]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring
    _ = _ := by
        rw [hG, kernel_integral hD hc]
        ring

/-! ### 4. The force kernel and the rotation as linear maps -/

theorem norm_rieszForce {d : ℕ} (s : ℝ) {v : Pos d} (hv : v ≠ 0) :
    ‖rieszForce s v‖ = ‖v‖ ^ (-(s + 1)) := by
  have hr : 0 < ‖v‖ := norm_pos_iff.2 hv
  unfold rieszForce
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr _),
    ← Real.rpow_neg hr.le]
  calc ‖v‖ ^ (-(s + 2)) * ‖v‖ = ‖v‖ ^ (-(s + 2)) * ‖v‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = ‖v‖ ^ (-(s + 1)) := by rw [← Real.rpow_add hr]; congr 1; ring

theorem contDiffAt_rieszForce {d : ℕ} (s : ℝ) {v : Pos d} (hv : v ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (rieszForce s) v := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have h1 : ContDiffAt ℝ n (fun x : Pos d => ‖x‖) v := contDiffAt_norm ℝ hv
  have h2 := h1.rpow_const_of_ne (p := s + 2) hn
  have h3 := h2.inv (Real.rpow_pos_of_pos (norm_pos_iff.2 hv) _).ne'
  exact h3.smul contDiffAt_id

theorem norm_fderiv_rieszForce_le {d : ℕ} (s : ℝ) (hs : 0 ≤ s) {v : Pos d} (hv : v ≠ 0) :
    ‖fderiv ℝ (rieszForce s) v‖ ≤ (s + 3) * ‖v‖ ^ (-(s + 2)) := by
  set r := ‖v‖ with hrdef
  have hr : 0 < r := norm_pos_iff.2 hv
  have hN : DifferentiableAt ℝ (fun x : Pos d => ‖x‖) v :=
    (contDiffAt_norm ℝ hv (n := 1)).differentiableAt one_ne_zero
  have hNb : ‖fderiv ℝ (fun x : Pos d => ‖x‖) v‖ ≤ 1 := by
    have := norm_fderiv_le_of_lipschitz ℝ (x₀ := v) (lipschitzWith_one_norm (E := Pos d))
    simpa using this
  have hP : HasDerivAt (fun t : ℝ => t ^ (s + 2)) ((s + 2) * r ^ (s + 2 - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hPr : 0 < r ^ (s + 2) := Real.rpow_pos_of_pos hr _
  have hg : HasDerivAt (fun t : ℝ => (t ^ (s + 2))⁻¹)
      (-((s + 2) * r ^ (s + 2 - 1)) / (r ^ (s + 2)) ^ 2) r := hP.inv hPr.ne'
  have hh := hg.comp_hasFDerivAt v hN.hasFDerivAt
  have hF : HasFDerivAt (fun x : Pos d => ((fun t : ℝ => (t ^ (s + 2))⁻¹) ∘ (fun x : Pos d => ‖x‖)) x • id x)
      _ v := hh.smul (hasFDerivAt_id v)
  have heq : rieszForce s =
      fun x : Pos d => ((fun t : ℝ => (t ^ (s + 2))⁻¹) ∘ (fun x : Pos d => ‖x‖)) x • id x := rfl
  rw [heq, hF.fderiv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, norm_smul]
  simp only [Function.comp, id]
  rw [← hrdef]
  have hid : ‖ContinuousLinearMap.id ℝ (Pos d)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have e1 : ‖(r ^ (s + 2))⁻¹‖ = r ^ (-(s + 2)) := by
    rw [norm_inv, Real.norm_eq_abs, abs_of_pos hPr, Real.rpow_neg hr.le]
  have e2 : ‖-((s + 2) * r ^ (s + 2 - 1)) / (r ^ (s + 2)) ^ 2‖ * r = (s + 2) * r ^ (-(s + 2)) := by
    rw [norm_div, norm_neg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by linarith : (0 : ℝ) < s + 2), abs_of_pos (Real.rpow_pos_of_pos hr _),
      abs_of_pos (by positivity : (0 : ℝ) < (r ^ (s + 2)) ^ 2), Real.rpow_neg hr.le,
      Real.rpow_sub_one hr.ne']
    field_simp
  have e1n : 0 ≤ r ^ (-(s + 2)) := Real.rpow_nonneg hr.le _
  rw [e1]
  calc r ^ (-(s + 2)) * ‖ContinuousLinearMap.id ℝ (Pos d)‖ +
        ‖-((s + 2) * r ^ (s + 2 - 1)) / (r ^ (s + 2)) ^ 2‖ * ‖fderiv ℝ (fun x : Pos d => ‖x‖) v‖ * r
      ≤ r ^ (-(s + 2)) * 1 +
        ‖-((s + 2) * r ^ (s + 2 - 1)) / (r ^ (s + 2)) ^ 2‖ * 1 * r := by
        gcongr
    _ = (s + 3) * r ^ (-(s + 2)) := by rw [mul_one, mul_one, e2]; ring

/-- `O_α` as a continuous linear map. -/
@[expose] noncomputable def rotCLM {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) : Pos d →L[ℝ] Pos d :=
  LinearMap.toContinuousLinearMap
  { toFun := planeRotation q hq α
    map_add' := by
      intro x y; ext i; simp only [planeRotation, PiLp.add_apply]; split_ifs <;> ring
    map_smul' := by
      intro c x; ext i
      simp only [planeRotation, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }

theorem rotCLM_apply {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (x : Pos d) :
    rotCLM q hq α x = planeRotation q hq α x := rfl

theorem norm_planeRotation {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (x : Pos d) :
    ‖planeRotation q hq α x‖ = ‖x‖ := by
  have h : ‖planeRotation q hq α x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, sum_split_planes q hq,
      sum_split_planes q hq (fun i => x.ofLp i ^ 2)]
    congr 1
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [planeRotation_even, planeRotation_odd]
      linear_combination (x.ofLp ⟨2 * j.val, by omega⟩ ^ 2 + x.ofLp ⟨2 * j.val + 1, by omega⟩ ^ 2) *
        Real.sin_sq_add_cos_sq (α j)
    · refine Finset.sum_congr rfl (fun c hc => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      rw [planeRotation_rest q hq α x c hc]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- `L_α (y, y') = y - O_α y'`. -/
@[expose] noncomputable def diffCLM {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) :
    Pos d × Pos d →L[ℝ] Pos d :=
  ContinuousLinearMap.fst ℝ (Pos d) (Pos d) - (rotCLM q hq α).comp (ContinuousLinearMap.snd ℝ (Pos d) (Pos d))

theorem diffCLM_apply {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (y : Pos d × Pos d) :
    diffCLM q hq α y = y.1 - planeRotation q hq α y.2 := rfl

theorem norm_diffCLM_le {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) : ‖diffCLM q hq α‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun y => ?_)
  rw [diffCLM_apply]
  calc ‖y.1 - planeRotation q hq α y.2‖ ≤ ‖y.1‖ + ‖planeRotation q hq α y.2‖ := norm_sub_le _ _
    _ = ‖y.1‖ + ‖y.2‖ := by rw [norm_planeRotation]
    _ ≤ ‖y‖ + ‖y‖ := add_le_add (norm_fst_le y) (norm_snd_le y)
    _ = 2 * ‖y‖ := by ring

theorem continuous_gridDist {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) :
    Continuous (fun y : Pos d × Pos d => gridDist q hq y.1 y.2) := by
  unfold gridDist planeRadius
  fun_prop

/-! ### 5. Assembly -/

theorem rpow_shift_le {D M e f : ℝ} (hD : 0 < D) (hDM : D ≤ M) (hfe : f ≤ e) :
    D ^ e ≤ M ^ (e - f) * D ^ f := by
  have h1 : D ^ e = D ^ (e - f) * D ^ f := by rw [← Real.rpow_add hD]; congr 1; ring
  rw [h1]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hD.le hDM (by linarith)) (Real.rpow_nonneg hD.le _)

theorem continuous_integrand {d : ℕ} (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (y : Pos d × Pos d)
    (hy : 0 < gridDist q hq y.1 y.2) :
    Continuous (fun α : Fin q → ℝ => rieszForce s (y.1 - planeRotation q hq α y.2)) := by
  refine continuous_iff_continuousAt.2 (fun α => ?_)
  have hne : y.1 - planeRotation q hq α y.2 ≠ 0 :=
    norm_pos_iff.1 (lt_of_lt_of_le hy (gridDist_le_dist_rot q hq y.1 y.2 α))
  have h2 : ContinuousAt (fun α : Fin q → ℝ => y.1 - planeRotation q hq α y.2) α :=
    (continuous_const.sub (continuous_planeRotation q hq y.2)).continuousAt
  exact ContinuousAt.comp (f := fun α : Fin q → ℝ => y.1 - planeRotation q hq α y.2)
    (contDiffAt_rieszForce s hne (n := 0)).continuousAt h2

theorem gridJ_bound (d q : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hq : 2 * q ≤ d) (hp : 2 ≤ d - q)
    (K : Set (Pos d)) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ x ∈ K, ∀ x' ∈ K, (∀ j, δ ≤ planeRadius q hq j x) → (∀ j, δ ≤ planeRadius q hq j x') →
      0 < gridDist q hq x x' →
      IntegrableOn (fun α : Fin q → ℝ => rieszForce s (x - planeRotation q hq α x'))
          (Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi))) ∧
        DifferentiableAt ℝ (fun y : Pos d × Pos d => angAvgForce s q hq y.1 y.2) (x, x') ∧
        ‖angAvgForce s q hq x x'‖ ≤
          C * gridDist q hq x x' ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) ∧
        ‖fderiv ℝ (fun y : Pos d × Pos d => angAvgForce s q hq y.1 y.2) (x, x')‖ ≤
          C * gridDist q hq x x' ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s) - 1) := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  set M : ℝ := max (2 * R) 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  set a : ℝ := ((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s with hadef
  set c : ℝ := 4 * δ ^ 2 / π ^ 2 with hcdef
  set B : ℝ → ℝ := fun γ => M ^ (max γ (q + 1) - γ) * 4 ^ q * (Real.sqrt c)⁻¹ ^ q *
    (∫ w : Fin q → ℝ, ((1 : ℝ) + ‖w‖ ^ 2) ^ (-(max γ (q + 1)) / 2)) with hBdef
  set C0 : ℝ := ((2 * π) ^ q)⁻¹ * B (s + 1) * M ^ ((q - max (s + 1) (q + 1)) - -a) with hC0
  set C1 : ℝ := ((2 * π) ^ q)⁻¹ * (2 * (s + 3)) * B (s + 2) *
    M ^ ((q - max (s + 2) (q + 1)) - (-a - 1)) with hC1
  refine ⟨max C0 C1, ?_⟩
  intro x hx x' hx' hrx hrx' hD
  -- notation
  set D := gridDist q hq x x' with hDdef
  set box : Set (Fin q → ℝ) := Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi)) with hbox
  have hpi := Real.pi_pos
  have hcpt : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have : IsFiniteMeasure (volume.restrict box) := isFiniteMeasure_restrict.2 hcpt.measure_lt_top.ne
  have hMb : ∀ α, ‖x - planeRotation q hq α x'‖ ≤ M := by
    intro α
    calc ‖x - planeRotation q hq α x'‖ ≤ ‖x‖ + ‖planeRotation q hq α x'‖ := norm_sub_le _ _
      _ = ‖x‖ + ‖x'‖ := by rw [norm_planeRotation]
      _ ≤ R + R := add_le_add (hR x hx) (hR x' hx')
      _ = 2 * R := by ring
      _ ≤ M := le_max_left _ _
  have hDM : D ≤ M := (gridDist_le_dist_rot q hq x x' 0).trans (hMb 0)
  have hvpos : ∀ α, 0 < ‖x - planeRotation q hq α x'‖ :=
    fun α => lt_of_lt_of_le hD (gridDist_le_dist_rot q hq x x' α)
  -- exponent arithmetic
  have hpq : ((d - q : ℕ) : ℝ) = (d : ℝ) - q := by rw [Nat.cast_sub (by omega)]
  have hp2 : (2 : ℝ) ≤ ((d - q : ℕ) : ℝ) := by exact_mod_cast hp
  have he1 : s + 1 - ((d : ℝ) + q) / 2 ≤ orbitExcess d q s := le_max_left _ _
  have he0 : 0 ≤ orbitExcess d q s := le_max_right _ _
  have hex0 : -a ≤ (q : ℝ) - max (s + 1) (q + 1) := by
    have : max (s + 1) ((q : ℝ) + 1) ≤ q + a :=
      max_le (by rw [hadef]; linarith) (by rw [hadef]; linarith)
    linarith
  have hex1 : -a - 1 ≤ (q : ℝ) - max (s + 2) (q + 1) := by
    have : max (s + 2) ((q : ℝ) + 1) ≤ q + a + 1 :=
      max_le (by rw [hadef]; linarith) (by rw [hadef]; linarith)
    linarith
  -- integrability and value bound
  have hcont0 := continuous_integrand s q hq (x, x') hD
  have hint : IntegrableOn (fun α : Fin q → ℝ => rieszForce s (x - planeRotation q hq α x')) box :=
    hcont0.continuousOn.integrableOn_compact hcpt
  obtain ⟨hgi1, hgb1⟩ := box_integral_le q hq x x' δ hδ hrx hrx' M hMb hD (s + 1)
  obtain ⟨hgi2, hgb2⟩ := box_integral_le q hq x x' δ hδ hrx hrx' M hMb hD (s + 2)
  have hBnn : ∀ γ, 0 ≤ B γ := by
    intro γ
    simp only [hBdef]
    refine mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hM0 _) (by positivity))
      (by positivity)) (integral_nonneg (fun w => Real.rpow_nonneg (by positivity) _))
  have hcq : 0 < ((2 * π) ^ q)⁻¹ := by positivity
  have hval : ‖angAvgForce s q hq x x'‖ ≤ C0 * D ^ (-a) := by
    unfold angAvgForce
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcq]
    have h1 : ‖∫ α in box, rieszForce s (x - planeRotation q hq α x')‖ ≤
        ∫ α in box, ‖x - planeRotation q hq α x'‖ ^ (-(s + 1)) :=
      norm_integral_le_of_norm_le hgi1 (Filter.Eventually.of_forall fun α =>
        (norm_rieszForce s (norm_pos_iff.1 (hvpos α))).le)
    have h2 := rpow_shift_le hD hDM hex0
    calc ((2 * π) ^ q)⁻¹ * ‖∫ α in box, rieszForce s (x - planeRotation q hq α x')‖
        ≤ ((2 * π) ^ q)⁻¹ * (B (s + 1) * D ^ ((q : ℝ) - max (s + 1) (q + 1))) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) hcq.le
          simpa only [hBdef] using hgb1
      _ ≤ ((2 * π) ^ q)⁻¹ * (B (s + 1) * (M ^ ((q - max (s + 1) (q + 1)) - -a) * D ^ (-a))) := by
          gcongr
      _ = C0 * D ^ (-a) := by rw [hC0]; ring
  -- derivative
  set F : Pos d × Pos d → (Fin q → ℝ) → Pos d :=
    fun y α => rieszForce s (y.1 - planeRotation q hq α y.2) with hFdef
  set F' : Pos d × Pos d → (Fin q → ℝ) → (Pos d × Pos d →L[ℝ] Pos d) :=
    fun y α => (fderiv ℝ (rieszForce s) (diffCLM q hq α y)).comp (diffCLM q hq α) with hF'def
  set S : Set (Pos d × Pos d) := {y | D / 2 < gridDist q hq y.1 y.2} with hSdef
  have hSo : IsOpen S := isOpen_lt continuous_const (continuous_gridDist q hq)
  have hS : S ∈ nhds (x, x') := hSo.mem_nhds (show D / 2 < D by linarith)
  have hSv : ∀ y ∈ S, ∀ α, D / 2 < ‖diffCLM q hq α y‖ := fun y hy α =>
    lt_of_lt_of_le hy (gridDist_le_dist_rot q hq y.1 y.2 α)
  have hSne : ∀ y ∈ S, ∀ α, diffCLM q hq α y ≠ 0 := fun y hy α =>
    norm_pos_iff.1 (lt_trans (by linarith) (hSv y hy α))
  have hF'bd : ∀ y ∈ S, ∀ α, ‖F' y α‖ ≤ (s + 3) * ‖diffCLM q hq α y‖ ^ (-(s + 2)) * 2 := by
    intro y hy α
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul (norm_fderiv_rieszForce_le s hs0 (hSne y hy α)) (norm_diffCLM_le q hq α)
      (norm_nonneg _) (mul_nonneg (by linarith) (Real.rpow_nonneg (norm_nonneg _) _))
  have hx0S : (x, x') ∈ S := show D / 2 < D by linarith
  have hF'cont : Continuous (F' (x, x')) := by
    refine continuous_clm_apply.2 (fun e => ?_)
    simp only [hF'def, ContinuousLinearMap.coe_comp, Function.comp_apply, diffCLM_apply]
    have hfd : Continuous (fun α => fderiv ℝ (rieszForce s) (x - planeRotation q hq α x')) := by
      refine continuous_iff_continuousAt.2 (fun α => ?_)
      have h2 : ContinuousAt (fun α : Fin q → ℝ => x - planeRotation q hq α x') α :=
        (continuous_const.sub (continuous_planeRotation q hq x')).continuousAt
      exact ContinuousAt.comp (f := fun α : Fin q → ℝ => x - planeRotation q hq α x')
        ((contDiffAt_rieszForce s (norm_pos_iff.1 (hvpos α)) (n := 1)).fderiv_right
        (m := 0) (by norm_num)).continuousAt h2
    exact hfd.clm_apply (continuous_const.sub (continuous_planeRotation q hq e.2))
  have hJ : HasFDerivAt (fun y => ∫ α in box, F y α) (∫ α in box, F' (x, x') α) (x, x') := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => (s + 3) * (D / 2) ^ (-(s + 2)) * 2)
      hS ?_ ?_ hF'cont.aestronglyMeasurable ?_ (integrable_const _) ?_
    · filter_upwards [hS] with y hy
      exact (continuous_integrand s q hq y (lt_trans (by linarith) hy)).aestronglyMeasurable
    · exact hint
    · refine Filter.Eventually.of_forall (fun α y hy => (hF'bd y hy α).trans ?_)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by linarith) (hSv y hy α).le (by linarith)) (by linarith))
        (by norm_num)
    · refine Filter.Eventually.of_forall (fun α y hy => ?_)
      exact ((contDiffAt_rieszForce s (hSne y hy α) (n := 1)).differentiableAt one_ne_zero).hasFDerivAt.comp
        y (diffCLM q hq α).hasFDerivAt
  have hfun : (fun y : Pos d × Pos d => angAvgForce s q hq y.1 y.2) =
      fun y => ((2 * π) ^ q)⁻¹ • ∫ α in box, F y α := rfl
  have hJ' : HasFDerivAt (fun y : Pos d × Pos d => angAvgForce s q hq y.1 y.2)
      (((2 * π) ^ q)⁻¹ • ∫ α in box, F' (x, x') α) (x, x') := by
    rw [hfun]; exact hJ.const_smul ((2 * π) ^ q)⁻¹
  have hder : ‖fderiv ℝ (fun y : Pos d × Pos d => angAvgForce s q hq y.1 y.2) (x, x')‖ ≤ C1 * D ^ (-a - 1) := by
    rw [hJ'.fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos hcq]
    have hgi : Integrable (fun α => (s + 3) * ‖x - planeRotation q hq α x'‖ ^ (-(s + 2)) * 2)
        (volume.restrict box) := (hgi2.const_mul (s + 3)).mul_const 2
    have h1 : ‖∫ α in box, F' (x, x') α‖ ≤
        ∫ α in box, (s + 3) * ‖x - planeRotation q hq α x'‖ ^ (-(s + 2)) * 2 :=
      norm_integral_le_of_norm_le hgi (Filter.Eventually.of_forall fun α => hF'bd (x, x') hx0S α)
    have h1' : ∫ α in box, (s + 3) * ‖x - planeRotation q hq α x'‖ ^ (-(s + 2)) * 2 =
        2 * (s + 3) * ∫ α in box, ‖x - planeRotation q hq α x'‖ ^ (-(s + 2)) := by
      rw [integral_mul_const, integral_const_mul]; ring
    have h2 := rpow_shift_le hD hDM hex1
    calc ((2 * π) ^ q)⁻¹ * ‖∫ α in box, F' (x, x') α‖
        ≤ ((2 * π) ^ q)⁻¹ * (2 * (s + 3) * (B (s + 2) * D ^ ((q : ℝ) - max (s + 2) (q + 1)))) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) hcq.le
          rw [h1']
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          simpa only [hBdef] using hgb2
      _ ≤ ((2 * π) ^ q)⁻¹ * (2 * (s + 3) *
            (B (s + 2) * (M ^ ((q - max (s + 2) (q + 1)) - (-a - 1)) * D ^ (-a - 1)))) := by
          gcongr
      _ = C1 * D ^ (-a - 1) := by rw [hC1]; ring
  refine ⟨hint, hJ'.differentiableAt, ?_, ?_⟩
  · exact hval.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hD.le _))
  · exact hder.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hD.le _))

end KineticRiesz.Impl.LaneF
