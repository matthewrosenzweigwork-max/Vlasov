module
public import KRStatements10
public import KineticRiesz.Frozen.LaneF.LemEst
public import KineticRiesz.Frozen.LaneF.ExistsSmoothStep
public import KineticRiesz.Frozen.LaneF.ExistsDyadicPartition
public import KineticRiesz.Frozen.LemMom.LemMom

section
set_option autoImplicit false
public section
namespace PalomarKR10
open MeasureTheory Set
open scoped ENNReal NNReal
private theorem riesz_iff {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (T : ℝ) (Φ : ℝ → Phase d → Phase d) :
    IsRieszCharSol s f₀ T Φ ↔ KineticRiesz.IsRieszCharSol s f₀ T Φ := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩; exact ⟨h0,h1,h2,h3,h4,h5⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩; exact ⟨h0,h1,h2,h3,h4,h5⟩

end PalomarKR10
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
open Classical in
private theorem cutoff_iff {d : ℕ} (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (f₀ : Phase d → ℝ) (Tst : ℝ) (ζ : Pos d → ℝ) :
    IsCompCutoff s q hq f₀ Tst ζ ↔ KineticRiesz.LaneF.IsCompCutoff s q hq f₀ Tst ζ := by
  simp only [IsCompCutoff, KineticRiesz.LaneF.IsCompCutoff, PalomarKR10.riesz_iff] <;> rfl

end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
open Classical in
private theorem compflow_iff {d n : ℕ} (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (f₀ : Phase d → ℝ) (ζ : Pos d → ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ) (Tst : ℝ) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) :
    IsCompFlow s q hq f₀ ζ N side Tst Ψ ↔ KineticRiesz.LaneF.IsCompFlow s q hq f₀ ζ N side Tst Ψ := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4⟩; exact ⟨h0,h1,h2,h3,h4⟩
  · rintro ⟨h0,h1,h2,h3,h4⟩; exact ⟨h0,h1,h2,h3,h4⟩

end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR10
open MeasureTheory Set
open scoped ENNReal NNReal
private theorem tmax_eq {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) :
    rieszTMax s f₀ = KineticRiesz.rieszTMax s f₀ := by
  simp only [rieszTMax, KineticRiesz.rieszTMax, PalomarKR10.riesz_iff]

end PalomarKR10
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
open Classical in
/-- Lemma 4.3 (lem:est, l.4109-4121). Here `e = orbitExcess`, `p = d - q`, `a = p/2 + e`, `κ = 1/4 - e` (eq:a,
l.3797), and `C_n = C(1 + log n)^C`. Norms are in `L²(μ_{i,t} ⊗ μ_{j,t})` (l.4056); `‖·‖_∞` is taken over the
positivity sets ("uniformly on the reference supports"). The pairs are `i ≠ j`, `t ∈ [0,T]`, and the dyadic
scales are `b = b_*/2^k`. -/
theorem lem_est (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    (∃ Tst : ℝ, T < Tst ∧ ENNReal.ofReal Tst < rieszTMax s f₀ ∧
      ∃ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ) ∧
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∀ χ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → (∀ r : ℝ, r ≤ 1 / 2 → χ r = 0) →
      (∀ r : ℝ, 1 ≤ r → χ r = 1) →
    ∃ H₀ b₀ : ℝ, 0 < b₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
    ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∃ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ) ∧
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      -- D-E1 (v2.2, R-4): the Bochner integrals and derivatives inside the defs are genuine
      (∀ l : Fin (nG N), ∀ t' ∈ Icc (0 : ℝ) Tst, ∀ x : Pos d,
        Integrable (fun y : Phase d => rieszForce s (x - y.1)) (densMeas (compDens f₀ Ψ l t')) ∧
        (∀ k : ℕ, Integrable (fun y : Phase d => dyadicPiece s q hq φ (bst / 2 ^ k) x y.1)
          (densMeas (compDens f₀ Ψ l t'))) ∧
        ∀ z : Phase d, 0 < compDens f₀ Ψ l t' z →
          DifferentiableAt ℝ (fun v : Pos d => Real.log (compDens f₀ Ψ l t' (z.1, v))) z.2) ∧
      (∀ x x' : Pos d, 0 < gridDist q hq x x' →
        IntegrableOn (fun α : Fin q → ℝ => rieszForce s (x - planeRotation q hq α x'))
          (Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi)))) ∧
      ∀ i j : Fin (nG N), i ≠ j → ∀ t ∈ Icc (0 : ℝ) T, ∀ k : ℕ,
        -- D-E1 (v2.2, R-4), at this pair, time and scale
        (∀ z z' : Phase d, 0 < compDens f₀ Ψ i t z → 0 < compDens f₀ Ψ j t z' →
          IntervalIntegrable (fun u => transKernel s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t u z z')
            volume 0 (Real.sqrt (bst / 2 ^ k)) ∧
          DifferentiableAt ℝ (fun v : Pos d =>
            avgU s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t (z.1, v) z') z.2) ∧
        (∀ z : Phase d, 0 < compDens f₀ Ψ i t z →
          Integrable (fun y : Phase d => angAvgForce s q hq z.1 y.1) (densMeas (compDens f₀ Ψ j t))) ∧
        -- eq:avg
        eLpNorm (fun p : Phase d × Phase d =>
            avgV s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t p.1 p.2) 2
            ((densMeas (compDens f₀ Ψ i t)).prod (densMeas (compDens f₀ Ψ j t))) +
          eLpNorm (fun p : Phase d × Phase d =>
            gradL s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t p.1 p.2) 2
            ((densMeas (compDens f₀ Ψ i t)).prod (densMeas (compDens f₀ Ψ j t))) ≤
          ENNReal.ofReal (C * (bst / 2 ^ k) ^ (1 / 4 - orbitExcess d q s)) ∧
        eLpNorm (fun p : Phase d × Phase d =>
            avgU s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t p.1 p.2) 2
            ((densMeas (compDens f₀ Ψ i t)).prod (densMeas (compDens f₀ Ψ j t))) ≤
          ENNReal.ofReal (C * (bst / 2 ^ k) ^ (1 / 2 + (1 / 4 - orbitExcess d q s))) ∧
        -- eq:linfty
        (∀ z z' : Phase d, 0 < compDens f₀ Ψ i t z → 0 < compDens f₀ Ψ j t z' →
          |avgU s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t z z'| ≤
            C * (1 + Real.log (nG N)) ^ C *
              (bst / 2 ^ k) ^ (1 / 2 - (((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) ∧
          ‖gradL s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t z z'‖ ≤
            C * (1 + Real.log (nG N)) ^ C *
              (bst / 2 ^ k) ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s))) ∧
        -- eq:same
        ∫⁻ p : Phase d × Phase d,
            ENNReal.ofReal (‖centeredKernel f₀ N (side N) Ψ (angAvgForce s q hq) j t p.1 p.2‖ *
              ‖gradL s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t p.1 p.2‖)
            ∂((densMeas (compDens f₀ Ψ i t)).prod (densMeas (compDens f₀ Ψ j t))) ≤
          ENNReal.ofReal (C * (bst / 2 ^ k) ^ (1 / 2 - 2 * orbitExcess d q s)) ∧
        -- eq:avg with one argument fixed, at cost C_n
        (∀ z' : Phase d, 0 < compDens f₀ Ψ j t z' →
          eLpNorm (fun z => avgV s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t z z') 2
              (densMeas (compDens f₀ Ψ i t)) +
            eLpNorm (fun z => gradL s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t z z') 2
              (densMeas (compDens f₀ Ψ i t)) ≤
            ENNReal.ofReal (C * (1 + Real.log (nG N)) ^ C *
              (bst / 2 ^ k) ^ (1 / 4 - orbitExcess d q s)) ∧
          eLpNorm (fun z => avgU s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t z z') 2
              (densMeas (compDens f₀ Ψ i t)) ≤
            ENNReal.ofReal (C * (1 + Real.log (nG N)) ^ C *
              (bst / 2 ^ k) ^ (1 / 2 + (1 / 4 - orbitExcess d q s)))) ∧
        (∀ z : Phase d, 0 < compDens f₀ Ψ i t z →
          eLpNorm (fun z' => avgV s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t z z') 2
              (densMeas (compDens f₀ Ψ j t)) +
            eLpNorm (fun z' => gradL s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t z z') 2
              (densMeas (compDens f₀ Ψ j t)) ≤
            ENNReal.ofReal (C * (1 + Real.log (nG N)) ^ C *
              (bst / 2 ^ k) ^ (1 / 4 - orbitExcess d q s)) ∧
          eLpNorm (fun z' => avgU s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t z z') 2
              (densMeas (compDens f₀ Ψ j t)) ≤
            ENNReal.ofReal (C * (1 + Real.log (nG N)) ^ C *
              (bst / 2 ^ k) ^ (1 / 2 + (1 / 4 - orbitExcess d q s)))) :=
  by
    first | exact KineticRiesz.LaneF.lem_est | (apply KineticRiesz.LaneF.lem_est <;> assumption) | (simp only [PalomarKR10.riesz_iff, PalomarKR10.LaneF.compflow_iff, PalomarKR10.tmax_eq, PalomarKR10.LaneF.cutoff_iff] at *; apply KineticRiesz.LaneF.lem_est <;> assumption)
end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
open Classical in
/-- A smooth step `χ`: `0` on `(-∞,1/2]`, `1` on `[1,∞)` (the `χ` of eq:pair, l.4071-4072). -/
theorem exists_smooth_step :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ (∀ r : ℝ, r ≤ 1 / 2 → χ r = 0) ∧
      ∀ r : ℝ, 1 ≤ r → χ r = 1 :=
  by
    first | exact KineticRiesz.LaneF.exists_smooth_step | (apply KineticRiesz.LaneF.exists_smooth_step <;> assumption) | (simp only [PalomarKR10.riesz_iff, PalomarKR10.LaneF.compflow_iff, PalomarKR10.tmax_eq, PalomarKR10.LaneF.cutoff_iff] at *; apply KineticRiesz.LaneF.exists_smooth_step <;> assumption)
end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR10.LaneF
open Classical in
/-- A smooth dyadic partition at every top scale `b_* > 0` (l.4063-4066). -/
theorem exists_dyadicPartition (bst : ℝ) (hb : 0 < bst) :
    ∃ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar :=
  by
    first | exact KineticRiesz.LaneF.exists_dyadicPartition | (apply KineticRiesz.LaneF.exists_dyadicPartition <;> assumption) | (simp only [PalomarKR10.riesz_iff, PalomarKR10.LaneF.compflow_iff, PalomarKR10.tmax_eq, PalomarKR10.LaneF.cutoff_iff] at *; apply KineticRiesz.LaneF.exists_dyadicPartition <;> assumption)
end PalomarKR10.LaneF
end
end
section
set_option autoImplicit false
public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace PalomarKR10
/-- lem:mom (l.701-711): eq:nonident, eq:tailgrid and the restricted exponential moment. -/
theorem lem_mom :
    ∃ C : ℝ, 0 < C ∧
    (∀ {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (probMeasure : Measure Ω)
      [IsProbabilityMeasure probMeasure] (n : ℕ) (Z : Fin n → Ω → E) (μ : Fin n → Measure E)
      (b : Fin n → Fin n → E → E → ℝ),
      (∀ i, Measurable (Z i)) → iIndepFun Z probMeasure → (∀ i, probMeasure.map (Z i) = μ i) →
      (∀ i k, i < k → IsCentered (μ i) (μ k) (b i k)) →
      ∀ j : ℕ, Even j → 2 ≤ j →
        eLpNorm (ustatNonident b Z) j probMeasure ≤
          ENNReal.ofReal (C * j) *
            (kernelB μ b ^ 2 + 2 * j * kernelL μ b ^ 2 / n + (j : ℝ≥0∞) ^ 2 * kernelM μ b ^ 2 / n ^ 2)
              ^ (1 / 2 : ℝ)) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ B₀ : ℝ, 0 < B₀ → ∀ C_L c₀ : ℝ, 0 < c₀ → ∃ n₀ : ℕ, ∃ K₀ : ℝ,
      ∀ {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (probMeasure : Measure Ω)
        [IsProbabilityMeasure probMeasure] (n : ℕ) (Z : Fin n → Ω → E) (μ : Fin n → Measure E)
        (b : Fin n → Fin n → E → E → ℝ),
        n₀ ≤ n →
        (∀ i, Measurable (Z i)) → iIndepFun Z probMeasure → (∀ i, probMeasure.map (Z i) = μ i) →
        (∀ i k, i < k → IsCentered (μ i) (μ k) (b i k)) →
        kernelB μ b ≤ ENNReal.ofReal B₀ →
        kernelL μ b ≤ ENNReal.ofReal (C_L * (1 + Real.log n) ^ C_L) →
        kernelM μ b ≤ ENNReal.ofReal ((n : ℝ) ^ (1 - c₀)) →
        (∀ u : ℝ, 1 ≤ u → u ≤ Real.log n ^ 2 →
          probMeasure {ω | u < |ustatNonident b Z ω|} ≤ ENNReal.ofReal (C * Real.exp (-c * u / B₀))) ∧
        ∫⁻ ω, ENNReal.ofReal (Real.exp (c / (2 * B₀) * |ustatNonident b Z ω|)) *
            {ω | |ustatNonident b Z ω| ≤ Real.log n ^ 2}.indicator 1 ω ∂probMeasure ≤ ENNReal.ofReal K₀ :=
  by
    first | exact KineticRiesz.lem_mom | (apply KineticRiesz.lem_mom <;> assumption) | (simp only [PalomarKR10.riesz_iff, PalomarKR10.LaneF.compflow_iff, PalomarKR10.tmax_eq, PalomarKR10.LaneF.cutoff_iff] at *; apply KineticRiesz.lem_mom <;> assumption)
end PalomarKR10
end
end
