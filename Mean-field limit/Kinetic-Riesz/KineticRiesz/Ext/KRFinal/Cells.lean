module
public import KineticRiesz.Ext.KRFinal.Barrier
public import KineticRiesz.Ext.KRCycles.Branch
public import KineticRiesz.Ext.KRLaw.Vary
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

def approxPhase (o : Bool) (h : ℝ) (q : Param d) (i : Fin 2) : Phase d :=
  (turned o (broken h q i (side o * h)), turned o (velocity q i o))

theorem approx_phase {h : ℝ} (hh : 0 < h) {q : Param d} (hq : |q.2.2| ≤ 1/4) (o : Bool) :
    KRObs.broken h (coord o q).1 = (approxPhase o h q 0,approxPhase o h q 1) := by
  have e : decide (h*q.2.2 ≤ side o*h) = o := by
    cases o
    · exact decide_eq_false (not_le.mpr (by simp only [side, Bool.false_eq_true, ↓reduceIte];
                                             nlinarith [(abs_le.mp hq).1]))
    exact decide_eq_true (by simp only [side,↓reduceIte]; nlinarith [(abs_le.mp hq).2])
  have t : h * (side o - q.2.2) = side o*h - h*q.2.2 := by ring
  simp only [KRObs.broken,coord,approxPhase,broken,e,t]
  cases o <;> simp [pick,turned,velocity,sub_eq_add_neg, map_smul]

def output (s lam a : ℝ) (o : Bool) (X : (Fin n → Param d) → Config d (2*n))
    (q : Fin n → Param d) (i : Fin n) : KRObs.Duo d :=
  let y := endpoint s lam a o (X q)
  (y (finProdFinEquiv (0,i)), y (finProdFinEquiv (1,i)))

theorem output_pack (s lam a : ℝ) (o : Bool) (X : (Fin n → Param d) → Config d (2*n))
    (q : Fin n → Param d) : endpoint s lam a o (X q) = pack (output s lam a o X q) := by
  funext i
  obtain ⟨⟨k,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  fin_cases k <;> simp [output]

theorem output_meas {s lam : ℝ} (hs : 0 < s ∧ s < d) (hl : 0 < lam) (a : ℝ)
    (o : Bool) {X : (Fin n → Param d) → Config d (2*n)} (hX : Measurable X) :
    Measurable (output s lam a o X) := by
  have he := (endpoint_meas (n := n) a hs hl o).comp hX
  exact measurable_pi_iff.mpr fun i => ((measurable_pi_apply _).comp he).prodMk
    ((measurable_pi_apply _).comp he)

def within (q : Param d) (o : Bool) (h R : ℝ) : Prop :=
  ∀ i, ‖broken h q i (side o * h)‖ ≤ R ∧ ‖velocity q i o‖ ≤ R

theorem cleared {N j : ℕ} {δ : FailData d} {a b u R : ℝ} {E : ℕ → ℝ} {q : Param d}
    (hq : q ∈ screen δ j a b u E R N) {o : Bool}
    (hR : within q o (stepH a N) R) (V : Bool) (hh : 0 < stepH a N) :
    KRObs.free V (width u a b N V) (KRObs.side V (stepH a N) * E N)
      (KRObs.broken (stepH a N) (coord o q).1) := by
  have ht : |q.2.2| ≤ 1/4 := le_trans hq.1.2.2 (sub_le_self _ (by positivity))
  rw [approx_phase hh ht]
  intro k _
  have h : ∀ i, KRObs.clear (width u a b N V) (KRObs.side V (stepH a N) * E N)
      (KRObs.select V (approxPhase o (stepH a N) q i) k) := by
    intro i l
    have h' := good_far hq i o (hR i).1 (hR i).2 k l
    cases V
    · exact h'.1
    simpa only [KRObs.side,↓reduceIte,one_mul] using! h'.2
  exact ⟨h _,h _⟩
end KineticRiesz.Pro.Round
