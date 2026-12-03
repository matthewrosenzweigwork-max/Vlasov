import Mathlib
import TerminalFieldCoulomb.Cube.CubeInitialMk

/-!
# The cube level norms of one `N`-particle system at every level (5c item ii1)

For one `N`-particle system (density `G(s)` on `PS N`, mark `w(s)`), the level-`k` marked marginal of
the cube identity (`cubeHc`, on the `k + m`-particle carrier) is read through the particle-number
cast `castPS : PS (k + m) → PS N`, `k + m = N`.

* `cubeHc_levelNormQ_eq_all`: `∫ (e^{φ} H_k(s))^q = levelNormQ N G_p q (G s) (w s) k` for every
  level `k ≤ N` (`m = N − k`) and every `s ∈ [0,T]`, `φ = logWeight N G_p` (`e^{φ} = P_k`).
* `cube_levelNormQ_eq_all`: the same at the concrete cube density `cubeDens` and mark
  `cubeExpMark` (nonnegativity discharged).
* `cube_levelNormQ_of_lt`: `levelNormQ N … k = 0` for `k > N`.
-/


namespace TerminalFieldCoulomb.Cube

open Set MeasureTheory Filter
open scoped NNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence
  TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Prep

universe u

/-- **ii1, generic form**: for one `N`-particle density `G` and mark `w`, nonnegative on `[0,T]`, at
every level `k` with `k + m = N` and every `s ∈ [0,T]`, the `L^q` integrand of the cube identity at
the cast density integrates to the level norm `levelNormQ N G_p q (G s) (w s) k`. -/
theorem cubeHc_levelNormQ_eq_all {N : ℕ} {Gp : Space → ℝ} (hGp0 : ∀ x, 0 ≤ Gp x) {q T : ℝ}
    {G : ℝ → PS N → ℝ} (hG0 : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ G s z) {w : ℝ → Phase1 → ℝ}
    (hw0 : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ w s z) (k m : ℕ) (hkm : k + m = N) :
    ∀ s ∈ Icc 0 T, ∫ Z, (Real.exp (logWeight N Gp Z) *
        cubeHc k m T (fun r z => G r (castPS hkm z)) w s Z) ^ q =
      levelNormQ N Gp q (G s) (w s) k := by
  subst hkm
  intro s hs
  simp only [castPS_rfl]
  rw [levelNormQ_eq_integral_exp_logWeight hGp0 (hG0 s hs) (hw0 s hs)]
  simp only [cubeHc, tclamp_eq hs]

/-- Levels above the particle number carry no norm. -/
theorem cube_levelNormQ_of_lt {N : ℕ} {Gp : Space → ℝ} {q : ℝ} {G : PS N → ℝ}
    {w : Phase1 → ℝ} {k : ℕ} (hk : N < k) : levelNormQ N Gp q G w k = 0 :=
  levelNormQ_of_lt hk

/-- **ii1 at the concrete cube data**: one `N`-particle cube system (density `cubeDens`, mark
`cubeExpMark d m0 u`), `G_L = Φ_ζ − Φ_a`, `0 < ζ < a`; at every level `k + m = N` and every
`s ∈ [0,T]`, `∫ (e^{φ} H_k(s))^q = levelNormQ N G_L q (F_N(s)) (w(s)) k`. -/
theorem cube_levelNormQ_eq_all {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) {N : ℕ}
    {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) (ξ : ℝ → ℝ) {ζ a : ℝ} (hζ : 0 < ζ) (hζa : ζ < a)
    (b : ℝ → ℝ) (ρ : Space → ℝ) (E : ℝ → Space → Space) (ν : ℝ) {χ η : ℝ → ℝ} {R p : ℝ}
    {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) (hχ : IsAcceptCut χ) (hp : 0 ≤ p)
    {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) (Bm : NNReal → Ω₂ → Space)
    (x : Space) (ℓ : Fin 3) (d m0 T : ℝ) (W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ)
    (Ψ : ℝ → Ω → PS N ≃ₜ PS N) {q : ℝ} (k m : ℕ) (hkm : k + m = N) :
    ∀ s ∈ Icc 0 T, ∫ Z, (Real.exp (logWeight N
        (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) Z) *
        cubeHc k m T (fun r z => cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ r
          (castPS hkm z)) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)) s Z) ^ q =
      levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
        (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s)
        (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) s) k := by
  obtain ⟨-, -, hGp0, -⟩ := zetaPotential_weight_hyp hψ hζ hζa
  exact cubeHc_levelNormQ_eq_all hGp0
    (fun s _ y => pathWeightedDens_nonneg P (preparedDensityPS_nonneg hf₀ hχ hp) _ _ _ _ _ _ _ y)
    (fun s _ z => (Real.exp_pos _).le) k m hkm

end TerminalFieldCoulomb.Cube
