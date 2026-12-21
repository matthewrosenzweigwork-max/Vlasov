module

public import KineticRiesz.Pro.ThMainGridRate
public import KineticRiesz.Pro.ThMainGridSum
public import KineticRiesz.Impl.LaneA.LemEstSelf
public import KineticRiesz.Pro.ClassLaw
public import KineticRiesz.Pro.ThMainCompare
public import KineticRiesz.Pro.ThMainTrack
public import KineticRiesz.LaneG.FailureInteractE5b
public import KineticRiesz.LaneG.FailureSmoothN
public import KineticRiesz.Frozen.Shared.ContiguousTo
public import KineticRiesz.Impl.LaneE.CriterionHellinger
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

variable {q : ℕ} {hq : 2*q ≤ d} {f : Phase d → ℝ}

open KineticRiesz.Impl.LaneG.Failure
variable {r L R ε : ℝ} {Φ : ℝ → Phase d → Phase d}

variable {P : (N : ℕ) → Measure (Config d N)} [∀ N, IsProbabilityMeasure (P N)]

open KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneA.LemEstSelf
open KineticRiesz.Impl.LaneA.ThClass KineticRiesz.Impl.LaneA.ThClassWithinGrid
open KineticRiesz.Impl.LaneA.ThClassStab KineticRiesz.Impl.LaneA.ThClassSubmult
variable {β η lam A A' A'' θ : ℝ} {nG m : ℕ → ℕ}
    {side : (N : ℕ) → Fin (nG N) → Fin q → ℕ}

variable {δ : ℝ}

theorem noise_anorm {n : ℕ} {sd : Fin n → Fin q → ℕ} {ξ : DataSp d q n sd}
    (hξ : NoiseOK θ ξ.2.1 ξ.2.2) (i : Fin n) :
    anorm 1 1 (ξ.2.1 i) ≤ Real.exp (-(n:ℝ)^θ) := by
  rw [anorm_one_eq]
  simp only [one_mul, mul_assoc]
  exact le_trans (Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (Real.exp_pos _).le) (hξ i)

theorem own_rate (hq0 : 0 < q) (hs : 0 < s) (hδ : 0 < δ)
    (hP : PowersCond (d-q) q s (orbitExcess d q s) β η lam A A' A'' R θ)
    (hG : IsGridFamily q β η lam nG m side) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ N in atTop, ∀ ξ : DataSp d q (nG N) (side N), NoiseOK θ ξ.2.1 ξ.2.2 →
      (∀ i j, δ ≤ planeRadius q hq j (ξ.1 i).1) →
      ∀ (i : Fin (nG N)) (γ : GridIdx (side N i)),
        (N:ℝ)⁻¹ * ∑ α, rieszPotential s
          ((arrayMap hq ξ ⟨i,γ⟩).1 - (arrayMap hq ξ ⟨i,α⟩).1) ≤ e N := by
  obtain ⟨Cd,hCd,hsep⟩ := exists_within_lower hq hq0
  let c := δ / Real.pi
  have hc : 0 < c := by unfold c; positivity
  have hC : 0 ≤ gridCoeff q s c := by unfold gridCoeff; positivity
  obtain ⟨e,he,hbound⟩ := grid_rate hP hG hs hC
  obtain ⟨hβ, -, -, hlam0, -, -, -, -, hR, hRθ, -⟩ := hP
  have hn := ThClassFbGrowth.tendsto_nG hG hβ hlam0
  have hex : Tendsto (fun N => Cd * Real.exp (-(nG N:ℝ)^θ)) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_atTop (hR.trans hRθ)).comp hn
    have hh : Tendsto (fun N => -((nG N:ℝ)^θ)) atTop atBot := by
      refine tendsto_atBot.mpr fun b => ?_
      filter_upwards [ht.eventually (eventually_ge_atTop (-b))] with N hN
      exact neg_le.mpr hN
    simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp hh).const_mul Cd
  refine ⟨e,he,?_⟩
  filter_upwards [hbound,hex.eventually_lt_const hc] with N hN hsmall
  obtain ⟨M,hS,hM,hB⟩ := hN
  intro ξ hξ hrad i γ
  let X := fun α : GridIdx (side N i) => (arrayMap hq ξ ⟨i,α⟩).1
  have hlow (α : GridIdx (side N i)) : c * oscAngle α ≤ ‖X γ - X (γ + α)‖ := by
    have h := hsep _ (hS i) α γ 1 zero_le_one (ξ.2.1 i) (ξ.1 i).1 δ hδ (hrad i)
    refine le_trans ?_ h
    have ha := mul_le_mul_of_nonneg_left (noise_anorm (ξ:=ξ) hξ i) hCd.le
    have hz := mul_le_mul_of_nonneg_right (ha.trans hsmall.le) (show 0 ≤ oscAngle α from norm_nonneg _)
    change c * oscAngle α ≤ (2*δ/Real.pi)*oscAngle α - Cd*oscAngle α * anorm 1 1 (ξ.2.1 i)
    rw [mul_div_assoc, mul_right_comm Cd]
    change c * oscAngle α ≤ (2*c)*oscAngle α - Cd*anorm 1 1 (ξ.2.1 i)*oscAngle α
    linarith only [hz]
  refine le_trans (mul_le_mul_of_nonneg_left (own_sum (X:=X) hq0 hs hc (hS i) (hM i) γ hlow)
      (by positivity : 0 ≤ (N:ℝ)⁻¹)) ?_
  exact le_trans (le_of_eq (by ring)) hB

#print axioms own_rate

