module
public import KineticRiesz.Ext.KRFinal.Build
public import KineticRiesz.Ext.KRObs.Lipschitz
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.Round
open MeasureTheory Set Metric Filter Topology KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal
variable {d : ℕ}
open KineticRiesz.LaneH
open KRCycles KineticRiesz.Impl.LaneG.Round
variable {n : ℕ}

variable {δ : FailData d} {s a b c u V R lam : ℝ} {j : ℕ}
open Recovery
variable {η W r K U : ℝ} {E : ℕ → ℕ → ℝ}
    {X : ℕ → (n : ℕ) → (Fin n → Param d) → Config d (2*n)}
    {M σ : ℕ → ℝ}

theorem Population.precision (P : Population δ s lam a b c η u E V R r K U X M σ) :
    ∀ᶠ j in atTop, ∀ o, ∀ t : ℝ, 0 < t → ∀ᶠ n in atTop,
      Precise s lam a R (σ (2*n)) t o (X j n) (event δ j a b c u (E j) V R n) := by
  refine Eventually.of_forall fun j o t ht => ?_
  have T := P.toSetup
  filter_upwards [T.ht, P.hreal, P.size, error_lip T.H T.hlam P.hr T.hD R U K V ht]
    with n hn hr he hL
  have h : ∀ Q ∈ event δ j a b c u (E j) V R n, occurs δ s lam a c η R r K U V j n (X j n) Q :=
    fun Q hQ => hr j Q (event_core hQ)
  exact ⟨fun Q hQ i => occurrence_box P.hVR (h Q hQ) o i,
    fun Q hQ => he j Q (h Q hQ) o,fun Q hQ Q' hQ' hl =>
      hL hn (h Q hQ) (h Q' hQ') o hl⟩

#print axioms Population.precision
end KineticRiesz.Pro.Round
