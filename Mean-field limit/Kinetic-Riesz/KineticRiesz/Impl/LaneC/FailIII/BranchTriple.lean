module

public import KineticRiesz.Impl.LaneC.FailIII.SecCpMore
public import KineticRiesz.Impl.LaneC.FailIII.SplitSepAE
public import KineticRiesz.Impl.LaneC.FailIII.BranchPair
public import KineticRiesz.LaneG.FailureWithinTriple
public import KineticRiesz.LaneG.FailureE1

/-!
# th:failure (iii), node Fiii5 (5e, triples `d = 1`, both branches): the conditioned endpoint event of one selection

Triple analogue of BranchPair (FIII5E_DESIGN, 15:25 update). The internal phase of a triple is
`X = tripleInt s lam N Y` with `Y ∈ tsupport χ`; `Yinv s lam N` inverts it explicitly (for `N > 0`). The
staged `section_cp_le_triple(_plus)` quantify `Xf` before `∀ᶠ n`, so the orbit level `N = 3n` is carried in
`Θ' = ℕ × Config 1 3`, `Xf' (N, X) = Yinv s lam N X`, and the image condition is part of the event `B'`.
Generic in the internal law `θ N` (carried by `tripleInt s lam N '' tsupport χ`); `m = 3` is a binder so
that the consumer can instantiate `m := grpSize 1`.
Author C (sub-chain (iii)), reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory ProbabilityTheory Set Filter Metric KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal NNReal

/-- The mean-zero coordinates of a triple internal phase at level `N` (inverse of `tripleInt`). -/
@[expose] def Yinv (s lam : ℝ) (N : ℕ) (X : Config 1 3) : Config 1 2 :=
  fun a => ((((lam / N) ^ (1 / s))⁻¹) • (X (Fin.castSucc a)).1, (X (Fin.castSucc a)).2)

theorem continuous_Yinv (s lam : ℝ) (N : ℕ) : Continuous (Yinv s lam N) := by
  unfold Yinv
  fun_prop

theorem Yinv_tripleInt {s lam : ℝ} (hlam : 0 < lam) {N : ℕ} (hN : 0 < N) (Y : Config 1 2) :
    Yinv s lam N (tripleInt s lam N Y) = Y := by
  have hc : (lam / N) ^ (1 / s) ≠ 0 := (Real.rpow_pos_of_pos (div_pos hlam (by exact_mod_cast hN)) _).ne'
  funext a
  fin_cases a
  · change ((((lam / N) ^ (1 / s))⁻¹) • (((lam / N) ^ (1 / s)) • (Y 0).1), (Y 0).2) = Y 0
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  · change ((((lam / N) ^ (1 / s))⁻¹) • (((lam / N) ^ (1 / s)) • (Y 1).1), (Y 1).2) = Y 1
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Fiii5 (5e, triples, `-h` branch). -/
theorem branch_triple_minus {m : ℕ} (hm : m = 3) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {δ : FailData 1}
    (hδ : IsFailData 1 s δ) (hReg : IsFailData1Reg 1 s δ) (hDisp : IsFailData1Disp s δ) {lam : ℝ}
    (hlam : 0 < lam) {mm : ℝ≥0} (hmm : 1 < mm) (q j : ℕ) {ε : ℝ} (hε : 0 < ε)
    (θ : ℕ → Measure (Config 1 m)) [hθp : ∀ N, IsProbabilityMeasure (θ N)]
    (hθ : ∀ N : ℕ, ∀ᵐ X ∂(θ N), ∃ Y ∈ tsupport δ.χ, castCfg hm X = tripleInt s lam N Y) :
    ∀ᶠ n : ℕ in atTop, ∀ (g : Fin q → Fin n) (_hg : Function.Injective g) (a : Fin q → Fin 3)
      (T : Set (Fin q → Pos 1 × Pos 1)), MeasurableSet T →
      ((Measure.pi fun _ : Fin n => (cpLaw δ j).prod (θ (m * n)))[|
          sepOff (fun x : (Pos 1 × Pos 1) × Config 1 m => x.1.1) (8 * sepB δ.D (m * n))
            (fun i => ∃ l, g l = i)])
        {ω | IsAllowedCenters 1 s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ m n
            (fun i => (ω i).1.1) (fun i => (ω i).1.2) ∧
          (fun l => exactFlowAt (odeField s lam) (-stepH δ.H (m * n)) (stepH δ.H (m * n))
            (-stepH δ.H (m * n)) (grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2)
              (fun i => groupOrbitOf s (lam / (m * n : ℕ)) (ω i).2) 0)
              (secIdx g (fun l => Fin.cast hm.symm (a l)) l)) ∈ T} ≤
        ∫⁻ θs, ENNReal.ofReal (((∫ x in closedBall (0 : Pos 1) (radIn j δ.ρC), δ.rC ‖x‖) *
            (∫ x in closedBall (0 : Pos 1) (radIn j δ.ρP), δ.rP ‖x‖))⁻¹) ^ q *
          (ENNReal.ofReal (1 + ε) ^ q * (mm : ℝ≥0∞) *
            ∫⁻ y : Fin q → Pos 1 × Pos 1 in T, ∏ l, ENNReal.ofReal (δ.rC ‖(y l).1‖ *
              δ.rP ‖(y l).2 - tripleU s (meanZeroLift (Yinv s lam (m * n) (castCfg hm (θs l)))) (a l)‖))
          ∂(Measure.pi fun _ : Fin q => θ (m * n)) := by
  subst hm
  simp only [castCfg_rfl, Fin.cast_eq_self]
  have hs' : (0 < s ∧ s < ((1 : ℕ) : ℝ)) ∨ (s = 0 ∧ 2 ≤ 1) := Or.inl ⟨hs, by simpa using hs1⟩
  have hsr : (0 < s ∧ s < ((1 : ℕ) : ℝ)) ∨ s = 0 := Or.inl ⟨hs, by simpa using hs1⟩
  have : IsProbabilityMeasure (cpLaw δ j) := isProbabilityMeasure_cpLaw hδ j
  filter_upwards [section_cp_le_triple hs hs1 hδ hReg hDisp hlam hmm q j hε (Θ := ℕ × Config 1 3)
      (fun p => Yinv s lam p.1 p.2), eventually_gt_atTop 0] with n hn hn0
  intro g hg a T hT
  set h := stepH δ.H (3 * n) with hhdef
  have hh : 0 ≤ h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hEm : Measurable (exactFlowAt (odeField s lam) (-h) h (-h) : Config 1 (3 * n) → Config 1 (3 * n)) :=
    measurable_exactFlowAt hs' hlam hh ⟨le_rfl, by linarith⟩
  have hG : Measurable (fun ω : Fin n → (Pos 1 × Pos 1) × Config 1 3 =>
      grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2)
        (fun i => groupOrbitOf s (lam / (3 * n : ℕ)) (ω i).2) 0) :=
    measurable_grpConfig_zero (fun X => groupOrbitOf s (lam / (3 * n : ℕ)) X)
      (fun X => groupOrbitOf_zero _ _ X)
  set Bs : Set (Fin n → (Pos 1 × Pos 1) × Config 1 3) :=
    {ω | IsAllowedCenters 1 s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ 3 n
        (fun i => (ω i).1.1) (fun i => (ω i).1.2) ∧
      (fun l => exactFlowAt (odeField s lam) (-h) h (-h) (grpConfig (fun i => (ω i).1.1)
        (fun i => (ω i).1.2) (fun i => groupOrbitOf s (lam / (3 * n : ℕ)) (ω i).2) 0) (secIdx g a l)) ∈ T}
    with hBsdef
  have hBm : MeasurableSet Bs := by
    have hf : Measurable (fun ω : Fin n → (Pos 1 × Pos 1) × Config 1 3 => fun l =>
        exactFlowAt (odeField s lam) (-h) h (-h) (grpConfig (fun i => (ω i).1.1)
          (fun i => (ω i).1.2) (fun i => groupOrbitOf s (lam / (3 * n : ℕ)) (ω i).2) 0) (secIdx g a l)) :=
      Measurable.of_eval fun l => (measurable_pi_apply _).comp (hEm.comp hG)
    exact (measurableSet_allowed_fst (Θ := Config 1 3) hsr δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ 3 n).inter
      (hf hT)
  have hSm : MeasurableSet (sepOff (fun x : (Pos 1 × Pos 1) × Config 1 3 => x.1.1) (8 * sepB δ.D (3 * n))
      (fun i => ∃ l, g l = i)) :=
    measurableSet_sepOff (measurable_fst.comp measurable_fst) _ _
  refine cond_sepOff_le_lintegral (cpLaw δ j) (θ (3 * n)) (fun x => x.1.1) _ _ (selEquiv g hg) hBm hSm ?_
  have hθ' : ∀ᵐ X ∂(θ (3 * n)), ∃ Y ∈ tsupport δ.χ, X = tripleInt s lam (3 * n) Y :=
    (hθ (3 * n)).mono fun X hX => by
      obtain ⟨Y, hY, e⟩ := hX
      rw [castCfg_rfl] at e
      exact ⟨Y, hY, e⟩
  have hgood : ∀ᵐ x ∂((cpLaw δ j).prod (θ (3 * n))), ‖x.1.2‖ ≤ radIn j δ.ρP ∧
      ∃ Y ∈ tsupport δ.χ, x.2 = tripleInt s lam (3 * n) Y := by
    have h1 : ∀ᵐ x ∂((cpLaw δ j).prod (θ (3 * n))), ‖x.1.2‖ ≤ radIn j δ.ρP :=
      Measure.quasiMeasurePreserving_fst.ae ((ae_cpLaw_ball δ j).mono fun x hx => hx.2)
    have h2 : ∀ᵐ x ∂((cpLaw δ j).prod (θ (3 * n))), ∃ Y ∈ tsupport δ.χ, x.2 = tripleInt s lam (3 * n) Y :=
      Measure.quasiMeasurePreserving_snd.ae hθ'
    filter_upwards [h1, h2] with x hx1 hx2 using ⟨hx1, hx2⟩
  have hkf : ∀ X : Config 1 3, (∃ Y ∈ tsupport δ.χ, X = tripleInt s lam (3 * n) Y) →
      Yinv s lam (3 * n) X ∈ tsupport δ.χ ∧ tripleInt s lam (3 * n) (Yinv s lam (3 * n) X) = X := by
    rintro X ⟨Y, hY, rfl⟩
    rw [Yinv_tripleInt hlam (by omega)]
    exact ⟨hY, rfl⟩
  filter_upwards [ae_pi_forall _ hgood] with r hr
  filter_upwards [ae_pi_forall _ hθ'] with θs hθs
  set Bs' : Set (Fin n → (Pos 1 × Pos 1) × (ℕ × Config 1 3)) :=
    {ω | (fun i => ((ω i).1, (ω i).2.2)) ∈ Bs ∧
      ∀ i, (ω i).2.1 = 3 * n ∧ tripleInt s lam (3 * n) (Yinv s lam (3 * n) (ω i).2.2) = (ω i).2.2}
    with hBs'def
  have hBm' : MeasurableSet Bs' := by
    refine ((Measurable.of_eval fun i =>
      ((measurable_pi_apply i).fst).prodMk ((measurable_pi_apply i).snd.snd)) hBm).inter ?_
    refine measurableSet_setOfPred.2 (Measurable.forall fun i => ?_)
    have A : MeasurableSet {ω : Fin n → (Pos 1 × Pos 1) × (ℕ × Config 1 3) | (ω i).2.1 = 3 * n} :=
      ((measurable_pi_apply i).snd.fst) (measurableSet_singleton (3 * n))
    have B : MeasurableSet {ω : Fin n → (Pos 1 × Pos 1) × (ℕ × Config 1 3) |
        tripleInt s lam (3 * n) (Yinv s lam (3 * n) (ω i).2.2) = (ω i).2.2} :=
      measurableSet_eq_fun ((continuous_tripleInt s lam (3 * n)).measurable.comp
        ((continuous_Yinv s lam (3 * n)).measurable.comp (measurable_pi_apply i).snd.snd))
        (measurable_pi_apply i).snd.snd
    exact (measurableSet_setOfPred.1 A).and (measurableSet_setOfPred.1 B)
  have hev : ∀ ω ∈ Bs', IsAllowedCenters 1 s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ 3 n
        (fun i => (ω i).1.1) (fun i => (ω i).1.2) ∧
      (fun l => exactFlowAt (odeField s lam) (-stepH δ.H (3 * n)) (stepH δ.H (3 * n))
        (-stepH δ.H (3 * n)) (grpConfig (m := 3) (fun i => (ω i).1.1) (fun i => (ω i).1.2)
          (fun i => groupOrbitOf s (lam / (3 * n : ℕ))
            (tripleInt s lam (3 * n) (Yinv s lam (ω i).2.1 (ω i).2.2))) 0) (secIdx g a l)) ∈ T := by
    intro ω hω
    have e : (fun i => tripleInt s lam (3 * n) (Yinv s lam (ω i).2.1 (ω i).2.2)) = fun i => (ω i).2.2 :=
      funext fun i => by rw [(hω.2 i).1]; exact (hω.2 i).2
    have e' : ∀ i, tripleInt s lam (3 * n) (Yinv s lam (ω i).2.1 (ω i).2.2) = (ω i).2.2 :=
      fun i => congrFun e i
    simp only [e']
    exact hω.1
  have key := hn g hg a T hT Bs' hBm' hev (fun i => ((r i).1, (3 * n, (r i).2))) (fun l => (3 * n, θs l))
    (fun i => (hr i).1) (fun i => (hkf _ (hr i).2).1) (fun l => (hkf _ (hθs l)).1)
  refine le_trans (measure_mono ?_) key
  intro z hz
  simp only [Set.mem_ofPred_eq] at hz ⊢
  have hfill : (fun i => (((MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : Fin n => (Pos 1 × Pos 1) × (ℕ × Config 1 3)) (fun i => ∃ l, g l = i)).symm
        (MeasurableEquiv.piCongrLeft (fun _ : {i // ∃ l, g l = i} => (Pos 1 × Pos 1) × (ℕ × Config 1 3))
          (selEquiv g hg) (fun l => (z l, (3 * n, θs l))), fun i => ((r i).1, (3 * n, (r i).2))) i).1,
        ((MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : Fin n => (Pos 1 × Pos 1) × (ℕ × Config 1 3)) (fun i => ∃ l, g l = i)).symm
        (MeasurableEquiv.piCongrLeft (fun _ : {i // ∃ l, g l = i} => (Pos 1 × Pos 1) × (ℕ × Config 1 3))
          (selEquiv g hg) (fun l => (z l, (3 * n, θs l))), fun i => ((r i).1, (3 * n, (r i).2))) i).2.2)) =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => (Pos 1 × Pos 1) × Config 1 3)
        (fun i => ∃ l, g l = i)).symm
        (MeasurableEquiv.piCongrLeft (fun _ : {i // ∃ l, g l = i} => (Pos 1 × Pos 1) × Config 1 3)
          (selEquiv g hg) (fun l => (z l, θs l)), r) := by
    funext i
    by_cases hi : ∃ l, g l = i
    · obtain ⟨l, rfl⟩ := hi
      rw [fill_apply_g g hg _ _ l, fill_apply_g g hg _ _ l]
    · rw [fill_apply_not g hg _ _ hi, fill_apply_not g hg _ _ hi]
  refine ⟨by rw [hfill]; exact hz, fun i => ?_⟩
  by_cases hi : ∃ l, g l = i
  · obtain ⟨l, rfl⟩ := hi
    rw [fill_apply_g g hg _ _ l]
    exact ⟨rfl, (hkf _ (hθs l)).2⟩
  · rw [fill_apply_not g hg _ _ hi]
    exact ⟨rfl, (hkf _ (hr ⟨i, hi⟩).2).2⟩

end KineticRiesz.Impl.LaneC.FailIII
