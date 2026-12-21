module
public import KineticRiesz.Ext.KRRec.Setup
public import KineticRiesz.Ext.KRReview.Fixed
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

theorem Setup.hDK (T : Setup D s lam a b c η u E V W₀ R r K U Y)
    (hg : GoodDom (failF D s) (fun j n => mixed D s lam (stepH a (2*n)) j (event D j a b c u (E j) V W₀ n) (Y j n))) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ hk : 1 ≤ 2 * n,
      (ENNReal.ofReal (1 - ε) • raw D s lam a b c u E V W₀ Y j n).map (fun Z => Z ⟨0, hk⟩) ≤
        densMeas (failF D s)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      ∀ hk : k ≤ 2 * n,
        klDiv (margLE k hk (raw D s lam a b c u E V W₀ Y j n)) (prodLaw (failF D s) k) ≤
          ENNReal.ofReal ε) := by
  have hf := isProbDensity_of_isCcProbDensity (isCcProbDensity_failF T.H.hd T.hD)
  refine ⟨one_of_good hg,?_⟩
  exact kl_of_good hf T.mixed_prob hg (growth d s lam r)
    (growth_nonneg T.H.hs T.hlam T.hr) T.mixed_KL

#print axioms Setup.hDK

end KineticRiesz.Pro.Round.Recovery
