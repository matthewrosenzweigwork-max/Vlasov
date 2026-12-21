module

public import KineticRiesz.Pro.EstAvgDom
public import KineticRiesz.Pro.EstAvgMeas
public import KineticRiesz.Pro.EstAvgNorm

/-! Apply the time estimates simultaneously for any measurable pair of input maps.
The derivative formula follows on a neighborhood where the comparison density is positive.
The grid profile is clamped only outside the integration window. -/
set_option autoImplicit false
@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Est
open KineticRiesz.Impl.LaneF

open KineticRiesz.LaneF KineticRiesz.Impl.LaneP.LemEst KineticRiesz.Impl.LaneZ.LemEst

variable {d q n N : ℕ} {hq : 2 * q ≤ d} {s c H Tst t b : ℝ} {f₀ h : Phase d → ℝ}
    {ζ : Pos d → ℝ} {χ φ : ℝ → ℝ} {side : Fin n → Fin q → ℕ}
    {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} {i j : Fin n}
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν]

variable {C M : ℝ}

def TimeInt (s : ℝ) (hq : 2 * q ≤ d) (f₀ h : Phase d → ℝ) (χ : ℝ → ℝ)
    (H : ℝ) (φ : ℝ → ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (b : ℝ) (i j : Fin n)
    (t : ℝ) : Prop :=
  ∀ z z' : Phase d, 0 < compDens f₀ Ψ i t z → 0 < compDens f₀ Ψ j t z' →
    IntervalIntegrable (fun u => transKernel s hq f₀ h χ H φ N side Ψ b i j t u z z')
      volume 0 (Real.sqrt b)

theorem grad_formula (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    (ht : t ∈ Icc (0 : ℝ) Tst) (hb : 0 < b) (hb1 : b ≤ 1)
    (hbump : BumpWith q hq c h f₀) (hC : 0 ≤ C) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hpt : PointBounds s hq f₀ h χ H φ N side Ψ b i j t C M)
    (hint : TimeInt s hq f₀ h χ H φ N side Ψ b i j t)
    {z z' : Phase d} (hz : 0 < compDens f₀ Ψ i t z) (hz' : 0 < compDens f₀ Ψ j t z') :
    DifferentiableAt ℝ (fun v => avgU s hq f₀ h χ H φ N side Ψ b i j t (z.1, v) z') z.2 ∧
    gradL s hq f₀ h χ H φ N side Ψ b i j t z z' =
      ∫ u in (0 : ℝ)..Real.sqrt b, (1 - u / Real.sqrt b) •
        velDer s hq f₀ h χ H φ N side Ψ b i j t u z z' := by
  obtain ⟨_, _, hreg⟩ := hΨ.regular
  have hopen : IsOpen {v : Pos d | 0 < compDens f₀ Ψ i t (z.1, v)} :=
    isOpen_lt continuous_const ((hreg i t ht).1.continuous.comp (Continuous.prodMk continuous_const continuous_id))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen z.2 (show 0 < compDens f₀ Ψ i t (z.1, z.2) from hz)
  let A := logCoeff C H * (1 + Real.log n)^3 *
    b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) * 1
  have hA : 0 ≤ A := by
    have hL := Real.log_natCast_nonneg n
    have := logCoeff_nonneg hC hH
    unfold A
    positivity
  have hfd := hasFDerivAt_avgU_of_uniform s hq f₀ h χ H φ N side Ψ hb i j t z z' hε
    (fun v hv => (hint (z.1, v) z' (hball hv) hz').1.aestronglyMeasurable)
    (hint z z' hz hz') (fun u hu v hv => (hpt u hu.1.le hu.2 (z.1,v) z' (hball hv) hz').2.1.1)
    (Cb := (A * (1 + M * b ^ (((d - q : ℕ) : ℝ)))) / Real.sqrt b)
    (by
      intro u hu v hv
      rw [le_div_iff₀ (Real.sqrt_pos.2 hb), mul_comm]
      have hdom := (dominate hbump hC hM hH hb hb1 hpt
        (z := (z.1,v)) (hball hv) hz').2 u hu
      exact hdom.2.trans (mul_le_mul_of_nonneg_left
        (profile_bounds hq Ψ i j hM hb t u (z.1,v) z').2 hA))
  exact ⟨hfd.1.differentiableAt, hfd.2⟩


def Xcl (hq : 2 * q ≤ d) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d)
    (i j : Fin n) (t Tst b M Λ : ℝ) (a a' : Ω → Phase d) (w : Ω → ℝ)
    (u : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Λ * w ω *
    ((if gridDist q hq (Ψ i t (max t (min (t + u) Tst)) (a ω)).1
      (Ψ j t (max t (min (t + u) Tst)) (a' ω)).1 ≤ 2 * b then (1 : ℝ) else 0) +
        M * b ^ (((d - q : ℕ) : ℝ))))

theorem measurable_Xcl (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    (ht : t ∈ Icc (0 : ℝ) Tst) (i j : Fin n) (b M Λ : ℝ)
    {a a' : Ω → Phase d} {w : Ω → ℝ} (ha : Measurable a) (ha' : Measurable a') (hw : Measurable w) :
    Measurable (Function.uncurry (Xcl hq Ψ i j t Tst b M Λ a a' w)) := by
  have hD : Continuous (fun p : Pos d × Pos d => gridDist q hq p.1 p.2) :=
    (lipschitzWith_gridDist q hq).continuous
  have hi : Measurable (fun r : ℝ × Ω => Ψ i t (max t (min (t+r.1) Tst)) (a r.2)) :=
    (measurable_flow_uncurry hΨ i ht).comp (measurable_fst.prodMk (ha.comp measurable_snd))
  have hj : Measurable (fun r : ℝ × Ω => Ψ j t (max t (min (t+r.1) Tst)) (a' r.2)) :=
    (measurable_flow_uncurry hΨ j ht).comp (measurable_fst.prodMk (ha'.comp measurable_snd))
  have hD' := hD.measurable.comp (hi.fst.prodMk hj.fst)
  exact ENNReal.measurable_ofReal.comp ((measurable_const.mul (hw.comp measurable_snd)).mul
    ((Measurable.ite (measurableSet_le hD' measurable_const) measurable_const
      measurable_const).add measurable_const))

theorem Xcl_eq {u : ℝ} (hwin : t + Real.sqrt b ≤ Tst) (hu : u ∈ Ioc 0 (Real.sqrt b))
    (hq : 2 * q ≤ d) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d)
    (i j : Fin n) (M Λ : ℝ) (a a' : Ω → Phase d) (w : Ω → ℝ) :
    Xcl hq Ψ i j t Tst b M Λ a a' w u = fun ω =>
      ENNReal.ofReal (Λ * w ω * profile hq Ψ i j M b t u (a ω) (a' ω)) := by
  funext ω
  unfold Xcl profile
  rw [min_eq_left (by linarith [hu.2]), max_eq_right (by linarith [hu.1])]


end KineticRiesz.Pro.Est

