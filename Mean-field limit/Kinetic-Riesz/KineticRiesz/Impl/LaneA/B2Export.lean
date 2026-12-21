module

public import KineticRiesz.Impl.LaneE.B2Cond
public import KineticRiesz.Impl.LaneA.LemLocal

/-!
# B2 export: `rieszCharSol_bump_smooth` (unconditional)

The statement is Workers/A/shared/statement_rieszCharSol_bump_smooth.lean.txt (sha256 9841edfd…, PRD-17 C3),
byte for byte. Proof: E's staged conditional assembly `rieszCharSol_bump_smooth_of_lemLocal` (Impl/LaneE/B2Cond),
its `hLL` discharged by the staged proof `KineticRiesz.Impl.LaneA.lem_local` of the sealed lem:local.
Consumer: lem:est (B2 input) and th:class TC-2.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneA

open Set MeasureTheory KineticRiesz.LaneF

/-- **B2** (`rieszCharSol_bump_smooth`, accepted text 9841edfd). -/
theorem rieszCharSol_bump_smooth {d : ℕ} (hd : 2 ≤ d) (s : ℝ) (hs0 : 0 ≤ s)
    (hsd : s < (d : ℝ) - 1) (q : ℕ) (hq : 2 * q ≤ d) (f₀ : Phase d → ℝ) (c : ℝ)
    (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀) (Tst : ℝ)
    (hTst : ENNReal.ofReal Tst < rieszTMax s f₀) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsRieszCharSol s f₀ Tst Φ) :
    ∃ (f : ℝ → Phase d → ℝ) (B R : ℝ), ∀ t ∈ Icc (0 : ℝ) Tst,
      pushDensity f₀ Φ t = volume.withDensity (ENNReal.ofReal ∘ f t) ∧
      (∀ z, f t (Φ t z) = f₀ z) ∧ ContDiff ℝ 3 (f t) ∧
      (∀ k ≤ 3, ∀ z, ‖iteratedFDeriv ℝ k (f t) z‖ ≤ B) ∧ ∀ z, f t z ≠ 0 → ‖z‖ ≤ R :=
  Impl.LaneE.B2.rieszCharSol_bump_smooth_of_lemLocal hd s hs0 hsd q hq f₀ c h hbump Tst hTst hΦ
    (fun hs hf₀ hreg => lem_local s hs f₀ hf₀ hreg)

end KineticRiesz.Impl.LaneA
