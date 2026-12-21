module

public import KineticRiesz.Pro.EstAvgArith
public import KineticRiesz.Impl.LaneT.LemEst.KernelBounds
public import KineticRiesz.Impl.LaneP.LemEst.LE10Diff

/-! LE-18d to the two weighted majorants, including the local uniform derivative bound
needed for the derivative formula. Only positive-density pairs enter the bounds. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Est
open KineticRiesz.Impl.LaneF

open KineticRiesz.LaneF KineticRiesz.Impl.LaneP.LemEst

variable {d q n N : ℕ} {hq : 2 * q ≤ d} {s c H Tst t b : ℝ} {f₀ h : Phase d → ℝ}
    {ζ : Pos d → ℝ} {χ φ : ℝ → ℝ} {side : Fin n → Fin q → ℕ}
    {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} {i j : Fin n}
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν]


def profile (hq : 2 * q ≤ d) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (i j : Fin n)
    (M b t u : ℝ) (z z' : Phase d) : ℝ :=
  (if gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * b then (1 : ℝ) else 0) +
    M * b ^ (((d - q : ℕ) : ℝ))

def weight (h : Phase d → ℝ) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (i j : Fin n)
    (t : ℝ) (z z' : Phase d) : ℝ :=
  ((h (Ψ i t 0 z))⁻¹) ^ 2 + ((h (Ψ i t 0 z))⁻¹) ^ 4 + ((h (Ψ j t 0 z'))⁻¹) ^ 2

def velDer (s : ℝ) (hq : 2 * q ≤ d) (f₀ h : Phase d → ℝ) (χ : ℝ → ℝ)
    (H : ℝ) (φ : ℝ → ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (b : ℝ) (i j : Fin n)
    (t u : ℝ) (z z' : Phase d) : Pos d →L[ℝ] ℝ :=
  fderiv ℝ (fun v => transKernel s hq f₀ h χ H φ N side Ψ b i j t u (z.1,v) z') z.2

variable {C M : ℝ}

def PointBounds (s : ℝ) (hq : 2 * q ≤ d) (f₀ h : Phase d → ℝ) (χ : ℝ → ℝ)
    (H : ℝ) (φ : ℝ → ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (b : ℝ) (i j : Fin n)
    (t C M : ℝ) : Prop :=
  ∀ u : ℝ, 0 ≤ u → u ≤ Real.sqrt b →
    ∀ z z' : Phase d, 0 < compDens f₀ Ψ i t z → 0 < compDens f₀ Ψ j t z' →
      let E := b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s))
      let L := 2 * (H * Real.log n)
      let x := (h (Ψ i t 0 z))⁻¹
      let y := (h (Ψ j t 0 z'))⁻¹
      let I := profile hq Ψ i j M b t u z z'
      let V := transKernel s hq f₀ h χ H φ N side Ψ b i j t u z z'
      let D := velDer s hq f₀ h χ H φ N side Ψ b i j t u z z'
      (|V| ≤ C * (x^2 + y^2) * E * I ∧ |V| ≤ C * L^2 * E * I) ∧
      (DifferentiableAt ℝ (fun v => transKernel s hq f₀ h χ H φ N side Ψ b i j t u (z.1,v) z') z.2 ∧
        ‖D‖ ≤ C * E * (1 + u / b) * I * ((x^2 + y^2) + (x^2 + x^3))) ∧
        ‖D‖ ≤ C * E * (1 + u / b) * I * (L^2 + (L^2 + L^3))

theorem profile_bounds (hq : 2 * q ≤ d) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d)
    (i j : Fin n) (hM : 0 ≤ M) (hb : 0 < b) (t u : ℝ) (z z' : Phase d) :
    0 ≤ profile hq Ψ i j M b t u z z' ∧
    profile hq Ψ i j M b t u z z' ≤ 1 + M * b ^ (((d - q : ℕ) : ℝ)) := by
  unfold profile
  split_ifs <;> constructor <;> first | positivity | simp


theorem scalar_dom {E I x y V D u w B : ℝ} (hC : 0 ≤ C)
    (hE : 0 ≤ E) (hI : 0 ≤ I) (hb : 0 < b) (hb1 : b ≤ 1) (hu : u ≤ Real.sqrt b)
    (hV : V ≤ C * x * E * I) (hD : D ≤ C * E * (1 + u / b) * I * y)
    (hxy : x ≤ y) (hy : 0 ≤ y) (hB : 2 * C * y ≤ B * w) :
    V ≤ B * E * w * I ∧ Real.sqrt b * D ≤ B * E * w * I := by
  have hv : C * x ≤ B * w :=
    (mul_le_mul_of_nonneg_left hxy hC).trans ((show C * y ≤ 2 * C * y by
      nlinarith [mul_nonneg hC hy]).trans hB)
  constructor
  · refine hV.trans ?_
    rw [mul_right_comm B E w]
    gcongr
  · calc
      _ ≤ Real.sqrt b * (C * E * (1 + u / b) * I * y) :=
        mul_le_mul_of_nonneg_left hD (Real.sqrt_nonneg _)
      _ = (Real.sqrt b * (1 + u / b)) * C * y * E * I := by ring
      _ ≤ 2 * C * y * E * I := by gcongr; exact sqrt_scale hb hb1 hu
      _ ≤ B * w * E * I := by gcongr
      _ = _ := by ring

def DomAt (s : ℝ) (hq : 2 * q ≤ d) (f₀ h : Phase d → ℝ) (χ : ℝ → ℝ)
    (H : ℝ) (φ : ℝ → ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (b : ℝ) (i j : Fin n)
    (t M B w : ℝ) (z z' : Phase d) : Prop :=
  ∀ u ∈ Ioc 0 (Real.sqrt b),
    let X := B * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) * w * profile hq Ψ i j M b t u z z'
    |transKernel s hq f₀ h χ H φ N side Ψ b i j t u z z'| ≤ X ∧
    Real.sqrt b * ‖velDer s hq f₀ h χ H φ N side Ψ b i j t u z z'‖ ≤ X

theorem dominate (hbump : BumpWith q hq c h f₀) (hC : 0 ≤ C) (hM : 0 ≤ M) (hH : 0 ≤ H) (hb : 0 < b) (hb1 : b ≤ 1)
    (hpt : PointBounds s hq f₀ h χ H φ N side Ψ b i j t C M)
    {z z' : Phase d} (hz : 0 < compDens f₀ Ψ i t z) (hz' : 0 < compDens f₀ Ψ j t z') :
    DomAt s hq f₀ h χ H φ N side Ψ b i j t M (6 * C) (weight h Ψ i j t z z') z z' ∧
    DomAt s hq f₀ h χ H φ N side Ψ b i j t M (logCoeff C H * (1 + Real.log n)^3) 1 z z' := by
  have hL := Real.log_natCast_nonneg n
  constructor
  · intro u hu
    obtain ⟨⟨hv, -⟩, ⟨-, hd⟩, -⟩ := hpt u hu.1.le hu.2 z z' hz hz'
    let x := (h (Ψ i t 0 z))⁻¹
    let y := (h (Ψ j t 0 z'))⁻¹
    have hx : 0 ≤ x ^ 2 + x ^ 3 := by
      have hxy : 0 ≤ x := by
        exact inv_nonneg.mpr (hpos_of_compDens_pos hbump hz).le
      positivity
    refine scalar_dom hC (by positivity) (profile_bounds hq Ψ i j hM hb t u z z').1
      hb hb1 hu.2 hv hd (le_add_of_nonneg_right hx) (add_nonneg (by positivity) hx) ?_
    change 2 * C * ((x^2 + y^2) + (x^2 + x^3)) ≤ 6 * C * (x^2 + x^4 + y^2)
    rw [show (6 : ℝ) * C = 2 * C * 3 by ring, mul_assoc (2*C) 3]
    exact mul_le_mul_of_nonneg_left (by
      nlinarith [sq_nonneg (x^2-x), sq_nonneg (x^2), sq_nonneg x, sq_nonneg y]) (by positivity)
  · intro u hu
    obtain ⟨⟨-, hv⟩, -, hd⟩ := hpt u hu.1.le hu.2 z z' hz hz'
    refine scalar_dom hC (by positivity) (profile_bounds hq Ψ i j hM hb t u z z').1
      hb hb1 hu.2 hv hd (le_add_of_nonneg_right (by positivity)) (by positivity) ?_
    rw [mul_one]
    exact logCoeff_le hC hH hL


end KineticRiesz.Pro.Est
