module
public import KineticRiesz.Impl.LaneA.GlobalBalance
public import KineticRiesz.Impl.LaneI.X7gGP6u
public import KineticRiesz.Impl.LaneD.X7gCut
public import KineticRiesz.Impl.LaneA.WeakLengthDeriv
public import KineticRiesz.Impl.LaneA.WeakTimeRoll
public import KineticRiesz.Impl.LaneA.WeakControl
public import KineticRiesz.Impl.LaneA.LemEstPicFlow
public import KineticRiesz.LaneE.FlowC1
public import KineticRiesz.Impl.LaneA.LemEstPicClass
public import KineticRiesz.Impl.LaneA.LemEstPicFix
public import KineticRiesz.Impl.LaneA.CharFlow
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import KineticRiesz.Impl.LaneA.KernelGradBound
public import KineticRiesz.Impl.LaneA.WeightedConsequencesTypes
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ENNReal ContDiff
namespace KineticRiesz.Impl.LaneA.WeakEnvelope
open KineticRiesz.Impl.LaneA.Attractive
variable {d : ℕ} {T : ℝ}

variable {μ ν : ℝ → ProbabilityMeasure (Z d)} {G F : ℝ → E d → E d}
variable {t L : ℝ}

open KineticRiesz.LaneA
open scoped NNReal

variable {s CK : ℝ} {K : E d → E d} {w f₀ : Z d → ℝ}
variable {f : ℝ → Z d → ℝ} {Φ : ℝ → Z d → Z d}

variable {R : ℝ} {e : Z d → Z d}

variable {S : ℝ} {b a₁ : ℝ → ℝ}


open LemEstPicClass
variable {B M : ℝ}


open KineticRiesz.LaneE
variable {Y Y' : ℝ → ℝ → Z d → Z d}

variable {C D J : ℝ} {g : Z d → ℝ}
open KineticRiesz.Impl.LaneA.ForceC1

variable {H : ℝ}

variable {N : ℝ}

variable {c r : ℝ}

variable {μ₀ : Measure (Z d)} {A P : ℝ}

open KineticRiesz.Impl.LaneE.SingIBP
open KineticRiesz.Impl.LaneD.X7g

variable {q : ℝ}

variable {u Δ W : ℝ}
open KineticRiesz.Impl.LaneK.X7gGP4c
open KineticRiesz.Impl.LaneI.X7gGP5b
open KineticRiesz.Impl.LaneI.X7gGP5d


variable {G₀ : Set (Z d)} {v : E d} {z₀ : Z d}
def lowCoef (d : ℕ) (s M C : ℝ) := ballCoef d s M C * 2^d + 1

def stepCoef (d : ℕ) (s c M C D J : ℝ) :=
  |c| * (lowCoef d s M C + highCoef d s M C D * J)

theorem FlowData.sweep_sum (h : FlowData s c S μ₀ Φ M C)
    (hs : 0 < s) (hd : s+1 < (d:ℝ)) (hI : Icc u (u+Δ) ⊆ Icc 0 S)
    (hΔ : 0 < Δ) (hA : 2 ≤ A) (hD : (∫ z, ‖V Φ u z‖ ^ 2 ∂μ₀) ≤ D)
    (hstop : ∀ t ∈ Icc u (u+Δ), ∀ z, ‖V Φ t z - V Φ u z‖ ≤ 1)
    (ha : ∀ z, ‖V Φ u z-z.2‖ ≤ A-2) (z₀ : Z d)
    {σ : ℝ} (hσ : σ = s / ((d:ℝ)-1))
    (hJ : Summable (fun k : ℕ => (Δ * (min (4 * 2 ^ k) A) ^ d) ^ σ * (4 * 2 ^ k : ℝ) ^ (-3 + 3 * σ)) ∧
      ∑' k : ℕ, (Δ * (min (4 * 2 ^ k) A) ^ d) ^ σ * (4 * 2 ^ k : ℝ) ^ (-3 + 3 * σ) ≤
        J * Δ ^ σ * A ^ σ) :
    (∫⁻ z,sweep s Φ u Δ z₀ z ∂μ₀) ≤
      ENNReal.ofReal (lowCoef d s M C * Δ + highCoef d s M C D * (J * Δ ^ σ * A ^ σ)) := by
  let m (z : Z d) := min ‖V Φ u z‖ ‖V Φ u z - V Φ u z₀‖
  have hv : Measurable (V Φ u) := (h.mp _ (hI (left_mem_Icc.mpr (by linarith)))).measurable.snd
  have hm : Measurable m := hv.norm.min (hv.sub measurable_const).norm
  let low := {z | m z < 4}
  let G (k : ℕ) := {z | 4 * 2 ^ k ≤ m z ∧ m z < 2*(4*2^k)}
  let x (k : ℕ) := (Δ * (min (4 * 2 ^ k) A) ^ d) ^ σ * (4 * 2 ^ k : ℝ) ^ (-3 + 3 * σ)
  have hsub : univ ⊆ low ∪ ⋃ k, G k := by
    intro z _
    rcases cover_aux (le_min (norm_nonneg _) (norm_nonneg _) : 0 ≤ m z) with h'|⟨k,hk₁,hk₂⟩
    · exact Or.inl h'
    · exact Or.inr (mem_iUnion.2 ⟨k,hk₁,hk₂⟩)
  have hc (k : ℕ) : MeasurableSet (G k) := hm measurableSet_Ico
  have hl := h.sweep_low hs hd hI hΔ.le hA hstop ha (v:=V Φ u z₀)
    (G₀:=low) (fun _ hz => hz) z₀
  have hh (k : ℕ) : (∫⁻ z in G k,sweep s Φ u Δ z₀ z ∂μ₀) ≤
      ENNReal.ofReal (highCoef d s M C D * x k) := by
    have hw : (4:ℝ) ≤ 4*2^k := by
      have := one_le_pow₀ (n:=k) (by norm_num : (1:ℝ) ≤ 2)
      linarith
    unfold x
    rw [hσ,←mul_assoc]
    exact h.sweep_high hs hd hI hΔ hA hw hD hstop ha (hc k)
      (fun _ hz => hz.1) (fun _ hz => hz.2)
  have hp := coef_pos d s M C h.cc
  have hC : 0 ≤ highCoef d s M C D := by unfold highCoef; positivity
  have hL : 0 ≤ lowCoef d s M C := by unfold lowCoef; positivity
  have hA' : 0 < A := by linarith
  have hx (k) : 0 ≤ x k := by unfold x; positivity
  have hnn : 0 ≤ J * Δ ^ σ * A ^ σ := (tsum_nonneg hx).trans hJ.2
  have hsum : ∑' k, ∫⁻ z in G k,sweep s Φ u Δ z₀ z ∂μ₀ ≤
      ENNReal.ofReal (highCoef d s M C D * (J * Δ ^ σ * A ^ σ)) := by
    apply (ENNReal.tsum_le_tsum hh).trans
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hC (hx k))
      (hJ.1.mul_left _),tsum_mul_left]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hJ.2 hC)
  rw [ENNReal.ofReal_add (mul_nonneg hL hΔ.le) (mul_nonneg hC hnn)]
  calc
    _ = ∫⁻ z in univ,sweep s Φ u Δ z₀ z ∂μ₀ := (setLIntegral_univ _).symm
    _ ≤ ∫⁻ z in low ∪ ⋃ k,G k,sweep s Φ u Δ z₀ z ∂μ₀ := lintegral_mono_set hsub
    _ ≤ _ := (lintegral_union_le _ _ _).trans
      (add_le_add hl ((lintegral_iUnion_le _ _).trans hsum))

end KineticRiesz.Impl.LaneA.WeakEnvelope
