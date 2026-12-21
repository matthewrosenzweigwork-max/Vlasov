module
public import KineticRiesz.Ext.KRFinal.Observed
public import KineticRiesz.Ext.KRObs.Absolute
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

def occurs (δ : FailData d) (s lam a c η R r K U V : ℝ) (j n : ℕ)
    (Y : (Fin n → Param d) → Config d (2*n)) (Q : Fin n → Param d) : Prop :=
  Realized δ j s lam (stepH a (2*n)) (sepB c (2*n)) R r K (stepH (1/s) (2*n))
    (acc d s η lam R c (2*n)) U V Y Q

structure Population (δ : FailData d) (s lam a b c η u : ℝ) (E : ℕ → ℕ → ℝ)
    (V R r K U : ℝ) (X : ℕ → (n : ℕ) → (Fin n → Param d) → Config d (2*n))
    (M σ : ℕ → ℝ) : Prop extends Setup δ s lam a b c η u E V R R r K U X where
  hVR : V ≤ R
  hU : 0 ≤ U
  hK : 0 ≤ K
  hmeas : ∀ j n, Measurable (X j n)
  hreal : ∀ᶠ n in atTop, ∀ j Q, admitR (stepH a (2*n)) (sepB c (2*n)) V (core δ j) Q →
    occurs δ s lam a c η R r K U V j n (X j n) Q
  bar : ∀ j : ℕ, 1 ≤ j → ∀ o V I, ∃ K η, Barrier δ s j o V I (M j) K η
  bound : ∀ j N, E j N = M j * σ N
  zero : Tendsto σ atTop (𝓝 0)
  pos : ∀ᶠ N in atTop, 0 < σ N
  size : ∀ᶠ n in atTop, ∀ j Q, occurs δ s lam a c η R r K U V j n (X j n) Q →
    ∀ o i, ‖deviation s lam a o (X j n) Q i‖ ≤ σ (2*n)

theorem event_core {n : ℕ} {Q : Fin n → Param d}
    (hQ : Q ∈ event δ j a b c u (E j) V R n) :
    admitR (stepH a (2*n)) (sepB c (2*n)) V (core δ j) Q :=
  ⟨fun i => (hQ.1 i).1,hQ.2⟩

theorem occurrence_box {n : ℕ} {Y : (Fin n → Param d) → Config d (2*n)} {Q : Fin n → Param d}
    (hVR : V ≤ R) (h : occurs δ s lam a c η R r K U V j n Y Q) (o : Bool) (i : Fin n) :
    within (Q i) o (stepH a (2*n)) R := by
  obtain ⟨_,W,x,F,I,_⟩ := h
  intro k
  have hh : 0 ≤ stepH a (2*n) := by unfold stepH; positivity
  have hB : 0 ≤ sepB c (2*n) := by unfold sepB; positivity
  have hV := F.hV
  refine ⟨?_,(F.hv i k o).trans hVR⟩
  have hm : |side o * stepH a (2*n) - stepH a (2*n) * (Q i).2.2| ≤ 2 * stepH a (2*n) := by
    have he : |side o| = 1 := by cases o <;> simp [side]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,he,abs_of_nonneg hh]
    nlinarith [F.hq i]
  unfold broken
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  have hu := mul_le_mul hm (F.hv i k (decide (stepH a (2*n) * (Q i).2.2 ≤ side o * stepH a (2*n))))
    (norm_nonneg _) (by positivity)
  linarith [F.hC i]
end KineticRiesz.Pro.Round
