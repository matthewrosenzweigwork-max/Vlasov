module
public import KineticRiesz.Ext.KRReview.Selection
public import KineticRiesz.Ext.KRRec.Admissible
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

variable {a b : ℝ}
theorem packaged (H : Powers d s a b c η) (hlam : 0 < lam) (hδ : IsFailData d s δ) :
 ∃ (V R r U K : ℝ) (Y : ℕ → (n : ℕ) → (Fin n → Param d) → Config d (2*n)),
  0 < V ∧ V ≤ R ∧ 0 < r ∧ 0 ≤ U ∧ 0 ≤ K ∧
  (∀ᶠ n : ℕ in atTop, Traj.Params d n s lam (stepH a (2*n)) (sepB c (2*n)) R η r K
    (stepH (1/s) (2*n)) (acc d s η lam R c (2*n)) (grad d s η lam R c (2*n))) ∧
  (∀ j n, Measurable (Y j n)) ∧
  ∀ᶠ n in atTop, ∀ j, ∀ Q, admitR (stepH a (2*n)) (sepB c (2*n)) V (core δ j) Q →
    Recovery.Realized δ j s lam (stepH a (2*n)) (sepB c (2*n)) R r K (stepH (1/s) (2*n))
      (acc d s η lam R c (2*n)) U V (Y j n) Q := by
  classical
  obtain ⟨V,R,r,U,hV,hVR,hr,hU,hJ⟩ := setup_admissible H hlam hδ
  obtain ⟨K,hK,hT⟩ := H.numeric hlam (hV.trans_le hVR) hr
  obtain ⟨D,_,hD⟩ := pair_lipschitz H.hd H.hs hlam hδ
  let Z := fun n : ℕ => (Fin n → Param d) → Config d (2*n)
  let S := fun j n (X : Z n) => ∀ Q,
    admitR (stepH a (2*n)) (sepB c (2*n)) V (core δ j) Q →
    Recovery.Realized δ j s lam (stepH a (2*n)) (sepB c (2*n)) R r K (stepH (1/s) (2*n))
      (acc d s η lam R c (2*n)) U V X Q
  let P := fun n => ∀ j, ∃ X : Z n, Measurable X ∧ S j n X
  have hp : ∀ᶠ n in atTop, P n := by
    filter_upwards [hJ,hT,eventually_gt_atTop 0] with n hJ' hT' hn j
    obtain ⟨X,hm,hX⟩ := select_motion hT' H.hsd (hJ' j)
      (core_meas H.hd hδ j) (hD (2*n) (by omega))
    exact ⟨X,hm,fun Q hQ => ⟨hQ.1,hX Q hQ⟩⟩
  have hx : ∀ j n, ∃ X : Z n, Measurable X ∧ (P n → S j n X) := by
    intro j n
    by_cases hn : P n
    · obtain ⟨X,hm,hX⟩ := hn j
      exact ⟨X,hm,fun _ => hX⟩
    exact ⟨fun _ => 0,measurable_const, fun p => False.elim (hn p)⟩
  choose Y hY using hx
  refine ⟨V,R,r,U,K,Y,hV,hVR,hr,hU,hK,hT,fun j n => (hY j n).1,?_⟩
  filter_upwards [hp] with n hn j
  exact (hY j n).2 hn

#print axioms packaged
end KineticRiesz.Pro.Round
