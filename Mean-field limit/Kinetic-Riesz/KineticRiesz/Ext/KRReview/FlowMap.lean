module
public import KineticRiesz.Ext.KRReview.Admissible
public import KineticRiesz.LaneG.FailureTimeGen
public import KineticRiesz.Impl.LaneG.FailEntLower
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Pro.Round

open MeasureTheory Set Filter Topology ProbabilityTheory KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.Perturb Metric
open scoped ENNReal

variable {d n : ℕ}

open KineticRiesz.Impl.LaneG.FailEnt Traj
variable {s lam h B R η c K ℓ A L U V : ℝ} {τ : Fin n → ℝ}
  {g x y : ℝ → Config d (2*n)} {δ : FailData d} {j : ℕ}
local notation "J" => Fin (2*n)
local notation "Conf" => Config d (2*n)
local notation "Ω" => (Fin n → Param d)


local notation "I" => (Set.Icc (-h) h)

theorem flow_eq (H : Params d n s lam h B R η c K ℓ A L)
    {X : Conf} (hx : IsCFSolutionIcc (odeField s lam) (-h) h X x)
    {t : ℝ} (ht : t ∈ Icc (-h) h) : exactFlowAt (odeField s lam) (-h) h t X = x t := by
  have hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨H.hs,by linarith [H.het,H.hd]⟩
  obtain ⟨Φ,_,_,hΦ,_⟩ := failure_I2_iface d (2*n) s lam h hs H.hlam H.hh.le
  exact (hΦ X _ (exactFlowAt_spec ⟨x,hx⟩) t ht).symm.trans (hΦ X x hx t ht)

theorem motion_map (H : Params d n s lam h B R η c K ℓ A L) :
    ∃ φ : Conf → C(I,Conf), Measurable φ ∧
      ∀ X : Conf, NoCollision X → ∃ x : ℝ → Conf, x 0 = X ∧
        (∀ t, NoCollision (x t) ∧ HasDerivAt x (odeField s lam (x t)) t) ∧
        (∀ t : I, φ X t = x t) := by
  classical
  have hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨H.hs,by linarith [H.het,H.hd]⟩
  let f : Conf → I → Conf := fun X t =>
    if NoCollision X then exactFlowAt (odeField s lam) (-h) h t X else X
  have hx (X : Conf) (hX : NoCollision X) : ∃ x : ℝ → Conf, x 0 = X ∧
        (∀ t, NoCollision (x t) ∧ HasDerivAt x (odeField s lam (x t)) t) ∧
        (∀ t : I, f X t = x t) := by
    obtain ⟨x,h0,hx⟩ := exists_global_flow H.hs.le H.hlam hX
    exact ⟨x,h0,hx,fun t => (ite_eq_left hX).trans (exactFlowAt_eq H.hs.le H.hh.le h0 hx t.2)⟩
  have hc (X : Conf) : Continuous (f X) := by
    by_cases hX : NoCollision X
    · obtain ⟨x,_,hx,he⟩ := hx X hX
      rw [show f X = x ∘ Subtype.val from funext he]
      exact (continuous_iff_continuousAt.mpr fun t => (hx t).2.continuousAt).comp continuous_subtype_val
    · simp [f,hX,continuous_const]
  refine ⟨fun X => ⟨f X,hc X⟩,?_,hx⟩
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  exact (measurable_exactFlowAt hs H.hlam H.hh.le t.2).ite
    (isOpen_noCollision d (2*n)).measurableSet measurable_id

theorem all_tube_closed :
    IsClosed {p : (Fin n → ℝ) × C(I,Conf) | ∀ t : I, Tube h B R c ℓ p.1 t (p.2 t)} := by
  have ht (p : (Fin n → ℝ) × C(I,Conf)) (t : I) :
      Tube h B R c ℓ p.1 t (p.2 t) ↔
      (∀ i k : J, i ≠ k → grpOf k = grpOf i →
        c*(ℓ + |t.val-p.1 (grpOf i)|) ≤ ‖(p.2 t i).1 - (p.2 t k).1‖) ∧
      (∀ i k : J, grpOf i ≠ grpOf k → 2*B ≤ ‖(p.2 t i).1 - (p.2 t k).1‖) ∧
      (∀ i, ‖(p.2 t i).1‖ ≤ R / 2) :=
    ⟨fun q => ⟨q.hsep,q.hext,q.hb⟩,fun q => ⟨q.1,q.2.1,q.2.2⟩⟩
  simp only [ht,Set.setOf_forall,Set.setOf_and]
  repeat' first | (apply isClosed_iInter; intro) | apply IsClosed.inter
  all_goals apply isClosed_le <;> fun_prop

#print axioms motion_map
#print axioms all_tube_closed
end KineticRiesz.Pro.Round
