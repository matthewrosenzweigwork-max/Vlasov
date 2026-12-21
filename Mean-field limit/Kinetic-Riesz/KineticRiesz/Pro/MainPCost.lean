module
public import KineticRiesz.Pro.MainPPoint
public import KineticRiesz.Pro.MainPBound
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Exponents
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ α r b h t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

namespace Fine

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {G H : X → ℝ} {A B : ℝ}

structure Cost (μ : Measure X) (G : X → ℝ) (A : ℝ) : Prop where
  meas : Measurable G
  nn : ∀ x, 0 ≤ G x
  cn : 0 ≤ A
  bd : ∫⁻ x, ENNReal.ofReal (G x) ∂μ ≤ ENNReal.ofReal A

theorem Cost.add (hG : Cost μ G A) (hH : Cost μ H B) :
    Cost μ (fun x => G x + H x) (A+B) := by
  refine ⟨hG.meas.add hH.meas,fun x => add_nonneg (hG.nn x) (hH.nn x),add_nonneg hG.cn hH.cn,?_⟩
  simp only [ENNReal.ofReal_add (hG.nn _) (hH.nn _),ENNReal.ofReal_add hG.cn hH.cn]
  rw [lintegral_add_left hG.meas.ennreal_ofReal]
  exact add_le_add hG.bd hH.bd

theorem Cost.scale (k : ℝ) (hk : 0 ≤ k) (hG : Cost μ G A) :
    Cost μ (fun x => k*G x) (k*A) := by
  refine ⟨measurable_const.mul hG.meas,fun x => mul_nonneg hk (hG.nn x),mul_nonneg hk hG.cn,?_⟩
  simp only [ENNReal.ofReal_mul hk]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right hG.bd _

def coarseCost (d : ℕ) (p C r α n τ : ℝ) :=
  C * r^d * (n ^ (-(1-p⁻¹)) + 1/n * (r+τ)^(-α))

def devCost (d : ℕ) (e M C r α n τ : ℝ) :=
  C * r^d * (M ^ rho d e + 1/n * (r+τ)^(-α))

def pushCost (d : ℕ) (h C r α n τ : ℝ) :=
  C * r^d * (h^2 * n ^ (-etaStar d) + h^2/n * (r+τ)^(-α) + 1/n)

structure HitCosts (K : Pos d → Pos d) (χ : Pos d → ℝ)
    (r₀ M δ α r b h : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) (t u : ℝ) (A B D : ℝ) (N : ℕ) : Prop where
  bounds : ∀ i j : Fin N, i ≠ j → ∀ l m : ℕ, l ≤ 2 → m ≤ 2 →
    let W := charge K χ r₀ M δ α r b h f a₀ Zf i j t u l m
    (∫⁻ z, ENNReal.ofReal (W z * ‖DeltaK K (f t) z i‖) ∂prodLaw (f t) N ≤ ENNReal.ofReal A) ∧
    (∫⁻ z, ENNReal.ofReal (W z * ‖dev K χ r₀ M δ α h f Zf i j t z‖) ∂prodLaw (f t) N ≤ ENNReal.ofReal B) ∧
    (∫⁻ z, ENNReal.ofReal (W z * ‖push K χ r₀ M δ α h f Zf i j t u z‖) ∂prodLaw (f t) N ≤ ENNReal.ofReal D)

def fullCost (r α τ C Cq A B D : ℝ) : ℝ :=
  C * (r^(-α) * A + r^(-(α+1)) * τ * ((Cq*B + D) + (Cq*B + D)))

#print axioms Cost.add
#print axioms Cost.scale
end Fine
end KineticRiesz.Pro.MainC
