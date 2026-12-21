module
public import KineticRiesz.LaneG.FailureTimeFlow
public import KineticRiesz.Impl.LaneG.FailEntLower

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
variable {d N : ℕ}

def endFlow (d N : ℕ) (s t : ℝ) : Config d N → Config d N :=
  exactFlowAt (odeField s 1) (-|t|) |t| t

theorem mem_endFlow_window (t : ℝ) : t ∈ Icc (-|t|) |t| :=
  ⟨(by linarith [neg_le_abs t]), le_abs_self t⟩

theorem endFlow_of_global {s : ℝ} (hs : 0 ≤ s) {w : ℝ → Config d N}
    (hw : ∀ t, NoCollision (w t) ∧ HasDerivAt w (odeField s 1 (w t)) t) (t u : ℝ) :
    endFlow d N s t (w u) = w (t+u) := by
  unfold endFlow
  have hder (r : ℝ) : HasDerivAt (fun t => w (t+u)) (odeField s 1 (w (r+u))) r := by
    have h := (hw (r+u)).2.scomp r ((hasDerivAt_id r).add_const u)
    simp only [id,one_smul] at h
    exact h
  exact exactFlowAt_eq hs (abs_nonneg t) (by rw [zero_add])
    (fun r => ⟨(hw _).1,hder r⟩) (mem_endFlow_window t)

theorem endFlow_eq_self_of_collision {s t : ℝ} {Z : Config d N} (hZ : ¬ NoCollision Z) :
    endFlow d N s t Z = Z := by
  have hn : ¬ ∃ w, IsCFSolutionIcc (odeField s 1) (-|t|) |t| Z w := by
    rintro ⟨w,hw⟩
    apply hZ
    rw [← hw.1]
    exact hw.2.1 0 ⟨neg_nonpos.mpr (abs_nonneg t),abs_nonneg t⟩
  simp only [endFlow,exactFlowAt,dite_eq_right hn]

theorem endFlow_noCollision {s : ℝ} (hs : 0 ≤ s) (t : ℝ) {Z : Config d N} :
    NoCollision (endFlow d N s t Z) ↔ NoCollision Z := by
  by_cases hZ : NoCollision Z
  · obtain ⟨w,h0,hw⟩ := exists_global_flow hs one_pos hZ
    rw [← h0,endFlow_of_global hs hw,add_zero]
    exact iff_of_true (hw t).1 (hw 0).1
  · rw [endFlow_eq_self_of_collision hZ]

theorem endFlow_add {s : ℝ} (hs : 0 ≤ s) (t u : ℝ) (Z : Config d N) :
    endFlow d N s t (endFlow d N s u Z) = endFlow d N s (t+u) Z := by
  by_cases hZ : NoCollision Z
  · obtain ⟨w,h0,hw⟩ := exists_global_flow hs one_pos hZ
    rw [← h0,endFlow_of_global hs hw,add_zero,endFlow_of_global hs hw,
      endFlow_of_global hs hw,add_zero]
  · rw [endFlow_eq_self_of_collision hZ, endFlow_eq_self_of_collision hZ,
      endFlow_eq_self_of_collision hZ]

theorem endFlow_zero {s : ℝ} (hs : 0 ≤ s) (Z : Config d N) : endFlow d N s 0 Z = Z := by
  by_cases hZ : NoCollision Z
  · obtain ⟨w,h0,hw⟩ := exists_global_flow hs one_pos hZ
    rw [← h0,endFlow_of_global hs hw,zero_add]
  · exact endFlow_eq_self_of_collision hZ

theorem endFlow_measurable {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (t : ℝ) :
    Measurable (endFlow d N s t) :=
  measurable_exactFlowAt hs one_pos (abs_nonneg t) (mem_endFlow_window t)

def endFlowEquiv {s : ℝ} (hs : 0 < s) (hsd : s < d) (t : ℝ) : Config d N ≃ᵐ Config d N where
  toFun := endFlow d N s t
  invFun := endFlow d N s (-t)
  left_inv Z := by rw [endFlow_add hs.le,neg_add_cancel,endFlow_zero hs.le]
  right_inv Z := by rw [endFlow_add hs.le,add_neg_cancel,endFlow_zero hs.le]
  measurable_toFun := endFlow_measurable (Or.inl ⟨hs,hsd⟩) t
  measurable_invFun := endFlow_measurable (Or.inl ⟨hs,hsd⟩) (-t)

theorem endFlow_measurePreserving {s : ℝ} (hs : 0 < s) (hsd : s < d) (t : ℝ) :
    MeasurePreserving (endFlowEquiv (N := N) hs hsd t) volume volume := by
  classical
  let E := endFlowEquiv (N := N) hs hsd t
  let U : Set (Config d N) := {Z | NoCollision Z}
  obtain ⟨F,hUmeas,hFm,hFe,hV⟩ := failure_I2_iface d N s 1 |t| (Or.inl ⟨hs,hsd⟩) one_pos (abs_nonneg t)
  have heU : {Z : Config d N | ∃ x, IsCFSolutionIcc (odeField s 1) (-|t|) |t| Z x} = U := by
    ext Z
    change (∃ x, IsCFSolutionIcc (odeField s 1) (-|t|) |t| Z x) ↔ NoCollision Z
    refine ⟨?_, fun hZ => ?_⟩
    · rintro ⟨w,hw⟩
      rw [← hw.1]
      exact hw.2.1 0 ⟨neg_nonpos.mpr (abs_nonneg t),abs_nonneg t⟩
    · obtain ⟨w,h0,hw⟩ := exists_global_flow hs.le one_pos hZ
      exact ⟨w,h0,fun r _ => (hw r).1,fun r _ => (hw r).2.hasDerivWithinAt⟩
  have hUm : MeasurableSet U := heU ▸ hUmeas
  have hAgree : EqOn E (F t) U := by
    intro Z hZ
    change NoCollision Z at hZ
    obtain ⟨w,h0,hw⟩ := exists_global_flow hs.le one_pos hZ
    have hW : IsCFSolutionIcc (odeField s 1) (-|t|) |t| Z w :=
      ⟨h0, fun r _ => (hw r).1,fun r _ => (hw r).2.hasDerivWithinAt⟩
    change endFlow d N s t Z = _
    rw [endFlow,exactFlowAt_eq hs.le (abs_nonneg t) h0 hw (mem_endFlow_window t),
      hFe Z w hW t (mem_endFlow_window t)]
  have hVol (A : Set (Config d N)) (hA : MeasurableSet A) (hAU : A ⊆ U) :
      volume (E '' A) = volume A := by
    rw [image_congr (hAgree.mono hAU)]
    apply (hV t (mem_endFlow_window t)).2 _ _ hA |>.2
    simpa only [heU] using hAU
  have hNC (Z : Config d N) : E Z ∈ U ↔ Z ∈ U := endFlow_noCollision hs.le t
  have hOut : EqOn E id Uᶜ := by
    intro Z hZ
    exact endFlow_eq_self_of_collision hZ
  refine ⟨E.measurable,Measure.ext (fun A hA => ?_)⟩
  rw [Measure.map_apply E.measurable hA]
  have hP : E ⁻¹' A = (E ⁻¹' A ∩ U) ∪ (A ∩ Uᶜ) := by
    ext Z
    by_cases hz : Z ∈ U
    · simp [hz]
    · have hI : E Z = Z := hOut hz
      simp [hI,hz]
  have hQ : A = (A ∩ U) ∪ (A ∩ Uᶜ) := by ext Z; simp
  have hEq : E '' (E ⁻¹' A ∩ U) = A ∩ U := by
    ext Z
    constructor
    · rintro ⟨Y,⟨hy,hu⟩,rfl⟩
      exact ⟨hy,(hNC Y).2 hu⟩
    · rintro ⟨hz,hu⟩
      refine ⟨E.symm Z,⟨?_,?_⟩,E.apply_symm_apply _⟩
      · change E (E.symm Z) ∈ A
        simpa using hz
      · apply (hNC (E.symm Z)).1
        simpa using hu
  have hdis (B : Set (Config d N)) : Disjoint (B ∩ U) (A ∩ Uᶜ) :=
    disjoint_left.2 fun _ hB hC => hC.2 hB.2
  rw [hP,measure_union (hdis _) (hA.inter hUm.compl),← hVol _ ((E.measurable hA).inter hUm) inter_subset_right,
      hEq]
  conv_rhs => rw [hQ,measure_union (hdis _) (hA.inter hUm.compl)]

end KineticRiesz.Impl.LaneH.SlowUltra
