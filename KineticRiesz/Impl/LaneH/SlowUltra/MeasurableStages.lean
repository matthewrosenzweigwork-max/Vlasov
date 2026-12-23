module
public import KineticRiesz.Impl.LaneH.SlowUltra.BranchObservations
public import KineticRiesz.Impl.LaneH.SlowUltra.BlockMixture

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory ProbabilityTheory KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneH
open scoped ENNReal ContDiff
variable {d : ℕ}

theorem measurable_cond_of_family {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Ω → Measure X} (hP : Measurable P) {G : Set X} (hG : MeasurableSet G) :
    Measurable (fun w => ProbabilityTheory.cond (P w) G) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp only [ProbabilityTheory.cond,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hS]
  exact ((Measure.measurable_coe hG).comp hP).inv.mul ((Measure.measurable_coe (hS.inter hG)).comp hP)

theorem measurable_fixedBlockLaw {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (f : Phase d → ℝ) {P : (N : ℕ) → Ω → Measure (Config d N)}
    (hP : ∀ N, Measurable (P N)) (N : ℕ) :
    Measurable (fun w => fixedBlockLaw (k:=k) f (fun n => P n w) N) := by
  by_cases hk : k ≤ N
  · simp only [fixedBlockLaw,dite_eq_left hk]
    have hm : Measurable (fun (Z : Config d N) (i : Fin k) => Z (Fin.castLE hk i)) :=
      measurable_pi_iff.2 (fun _ => measurable_pi_apply _)
    exact (Measure.measurable_map _ hm).comp (hP N)
  · simp only [fixedBlockLaw,dite_eq_right hk]
    exact measurable_const

theorem measurable_on_bool_pair {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {F : Ω × Bool → X} (hF : ∀ b, Measurable (fun w => F (w,b))) : Measurable F := by
  have hM : MeasurableSet {w : Ω × Bool | w.2 = true} :=
    measurable_snd (measurableSet_singleton (true:Bool))
  have he (w : Ω × Bool) : F w = if w.2 = true then F (w.1,true) else F (w.1,false) := by
    rcases w with ⟨w,b⟩
    cases b <;> rfl
  rw [show F = (fun w => if w.2 = true then F (w.1,true) else F (w.1,false)) from funext he]
  exact ((hF true).comp measurable_fst).ite hM ((hF false).comp measurable_fst)

theorem CompactStage.condEndLaw_measurable {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε) (hs : 0 < s) (hsd : s < d)
    (hG : ContDiff ℝ ∞ G₀) (N : ℕ) : Measurable (fun w => A.condEndLaw hs hsd w N) := by
  apply measurable_on_bool_pair
  intro b
  let g : PacketParams d A.L → Phase d → ℝ := gZero G₀ A.ℓ
  let E : Config d N ≃ᵐ Config d N := (endFlowEquiv hs hsd (branchTime A.h b)).trans (branchConfig hd b N)
  let G := A.jointEvent N
  have hP : Measurable (fun w => prodLaw (g w) N) :=
    measurable_pi_densMeas (F := g) (A.measurable_central hG) N
  have hGm : MeasurableSet G := A.jointEvent_measurable hs hsd N
  have hM : MeasurableSet {w | prodLaw (g w) N G = 0} :=
    measurableSet_eq_fun ((Measure.measurable_coe hGm).comp hP) measurable_const
  have hE := (Measure.measurable_map _ E.measurable).comp (measurable_cond_of_family hP hGm)
  exact measurable_const.ite hM hE

theorem CompactStage.positiveEndLaw_measurable {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε) (hs : 0 < s) (hsd : s < d)
    (hG : ContDiff ℝ ∞ G₀) (N : ℕ) : Measurable (fun w => A.positiveEndLaw w N) := by
  apply measurable_on_bool_pair
  intro b
  let g : PacketParams d A.L → Phase d → ℝ := gZero G₀ A.ℓ
  have hP : Measurable (fun w => prodLaw (g w) N) :=
    measurable_pi_densMeas (F := g) (A.measurable_central hG) N
  exact (Measure.measurable_map _ (branchConfig hd b N).measurable).comp
    ((Measure.measurable_map (endFlow d N s (branchTime A.h b))
      (endFlow_measurable (Or.inl ⟨hs,hsd⟩) (branchTime A.h b))).comp hP)

theorem CompactStage.positiveEndLaw_prob {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε) (_hs : 0 < s) (_hsd : s < d)
    (hGP : IsProbDensity G₀) (N : ℕ) (w : PacketParams d A.L × Bool) :
    IsProbabilityMeasure (A.positiveEndLaw w N) := by
  have hP := LaneE.prodLaw_isProbabilityMeasure (G4b.isProbDensity_gZero A.hL hGP A.hℓ w.1) N
  unfold CompactStage.positiveEndLaw
  infer_instance

theorem CompactStage.positiveEndLaw_symmetric {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε) (hs : 0 < s) (hsd : s < d)
    (hGP : IsProbDensity G₀) (N : ℕ) (w : PacketParams d A.L × Bool) :
    IsSymmetric (A.positiveEndLaw w N) := by
  have h := map_isSymmetric_of_equivariant
    (LaneE.prodLaw_isSymmetric (G4b.isProbDensity_gZero A.hL hGP A.hℓ w.1) N)
    (endFlow_measurable (Or.inl ⟨hs,hsd⟩) (branchTime A.h w.2)) (endFlow_comp_perm hs hsd _)
  exact map_isSymmetric_of_equivariant h (branchConfig hd w.2 N).measurable (fun _ _ => rfl)

end KineticRiesz.Impl.LaneH.SlowUltra
