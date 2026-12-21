module
public import KineticRiesz.Ext.KRRec.Near
set_option autoImplicit false
public section
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Recovery
variable {d N : ℕ}

open KineticRiesz.Impl.LaneG.Perturb KineticRiesz.LaneG
variable {s h ℓ c S δ lam : ℝ} {n : ℕ}

open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.Round
open InformationTheory ProbabilityTheory Real
variable {a b η R r : ℝ} {D : FailData d}
variable {B K F L U V : ℝ} {Q : Fin n → Param d} {W : Fin n → ℝ → Config d 2}
    {x : ℝ → Config d (2*n)}
    {X : (Fin n → Param d) → Config d (2*n)}
    {j : ℕ}


variable {u W₀ : ℝ} {E : ℕ → ℕ → ℝ}
    {Y : ℕ → (n : ℕ) → (Fin n → Param d) → Config d (2*n)}
    {P : ℕ → (n : ℕ) → Measure (Config d (2*n))}

theorem Setup.hE_out (T : Setup D s lam a b c η u E V W₀ R r K U Y)
    (hI4K : ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      ∀ hk : k ≤ 2 * n, InformationTheory.klDiv (margLE k hk (raw D s lam a b c u E V W₀ Y j n))
        (prodLaw (failF D s) k) ≤ ENNReal.ofReal ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      ∫⁻ Z, ENNReal.ofReal |(2 * ((2 * n : ℕ) : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 -
          (kineticPart (failF D s)).toReal / 2| ∂(raw D s lam a b c u E V W₀ Y j n) ≤ ENNReal.ofReal ε ∧
      ∫⁻ Z, ENNReal.ofReal |(((2 * n : ℕ) : ℝ) ^ 2)⁻¹ *
            ∑ p ∈ (Finset.univ : Finset (Fin (2 * n) × Fin (2 * n))).filter (fun p => p.1 < p.2),
              rieszPotential s ((Z p.1).1 - (Z p.2).1) -
            ((interactionPos s (failF D s)).toReal - (interactionNeg s (failF D s)).toReal) / 2|
          ∂(raw D s lam a b c u E V W₀ Y j n) ≤ ENNReal.ofReal ε := by

  obtain ⟨M,_,hM⟩ := broken_le T.H.hd T.hD
  have ha : s * a < 1 := by
    have := (lt_div_iff₀ T.H.hs).mp (T.H.hac.trans T.H.hc)
    rwa [mul_comm]
  refine energy_of_endpoints T.H.hd T.H.hs T.H.hsd ha T.hD
    (M:=ENNReal.ofReal M) ENNReal.ofReal_ne_top T.hR.le ?_ hI4K
  filter_upwards [T.near hM] with j hj
  exact ⟨r/2,half_pos T.hr,hj⟩

#print axioms Setup.hE_out

end KineticRiesz.Pro.Round.Recovery
