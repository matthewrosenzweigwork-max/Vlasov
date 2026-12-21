module
public import KineticRiesz.Impl.LaneH.SlowUltra.MeasurableStages
public import KineticRiesz.Impl.LaneH.SlowUltra.PositiveStageDynamics

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory ProbabilityTheory KineticRiesz KineticRiesz.LaneH
open KineticRiesz.LaneG KineticRiesz.Impl.LaneH KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal ContDiff
variable {d N : ℕ} {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

theorem bind_isSymmetric (π : Measure Ω) {P : Ω → Measure (Config d N)}
    (hPm : Measurable P) (hPs : ∀ w, IsSymmetric (P w)) :
    IsSymmetric (π.bind P) := by
  intro σ
  have hM : Measurable (fun Z : Config d N => Z ∘ σ) := measurable_pi_iff.2 fun j => measurable_pi_apply (σ j)
  rw [Measure.map_bind hPm.aemeasurable hM.aemeasurable]
  exact congrArg (Measure.bind π) (funext fun w => hPs w σ)

theorem symmLaw_eq_of_symmetric {P : Measure (Config d N)} (hP : IsSymmetric P) : symmLaw P = P := by
  ext S hS
  rw [symmLaw,Measure.smul_apply,Measure.coe_finsetSum,Finset.sum_apply,smul_eq_mul]
  simp_rw [show (fun σ : Equiv.Perm (Fin N) => Measure.map (fun Z : Config d N => Z ∘ σ) P S) =
    (fun _ => P S) from funext (fun σ => congrArg (fun μ => μ S) (hP σ))]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,
    ENNReal.inv_mul_cancel (by simp [Fintype.card_ne_zero]) (ENNReal.natCast_ne_top _),one_mul]

theorem bind_fairBool (π : Measure Ω) [SFinite π] {P : Ω × Bool → Measure X}
    (hP : Measurable P) :
    (π.prod fairBool).bind P =
      mixLaw (π.bind fun w => P (w,false)) (π.bind fun w => P (w,true)) := by
  ext S hS
  have hM : Measurable (fun w => P w S) := (Measure.measurable_coe hS).comp hP
  have hF (b : Bool) : Measurable (fun w => P (w,b)) := hP.comp (measurable_id.prodMk measurable_const)
  rw [Measure.bind_apply hS hP.aemeasurable,lintegral_prod_uniformBool π hM,
    mixLaw,Measure.smul_apply,Measure.add_apply,smul_eq_mul,
    Measure.bind_apply hS (hF false).aemeasurable,Measure.bind_apply hS (hF true).aemeasurable,
    add_comm]

theorem bind_condition_reweight (π : Measure Ω) [IsProbabilityMeasure π]
    {P : Ω → Measure X} [∀ w, IsProbabilityMeasure (P w)] (hPm : Measurable P)
    (S : Measure X) {G : Set X} (hG : MeasurableSet G)
    (hMass : π.bind P G ≠ 0) :
    (weightNormed π (fun w => P w G)).bind
      (fun w => if P w G = 0 then S else ProbabilityTheory.cond (P w) G) =
      ProbabilityTheory.cond (π.bind P) G := by
  let p := fun w => P w G
  let C := fun w => if p w = 0 then S else ProbabilityTheory.cond (P w) G
  have hp : Measurable p := (Measure.measurable_coe hG).comp hPm
  have hC : Measurable C :=
    measurable_const.ite (measurableSet_eq_fun hp measurable_const) (measurable_cond_of_family hPm hG)
  have he : π.bind P G = ∫⁻ w, p w ∂π := Measure.bind_apply hG hPm.aemeasurable
  have hp0 : (∫⁻ w, p w ∂π) ≠ 0 := he ▸ hMass
  ext1 D hD
  change (weightNormed π p).bind C D = _
  have hCD : Measurable (fun w => C w D) := (Measure.measurable_coe hD).comp hC
  rw [Measure.bind_apply hD hC.aemeasurable,weightNormed_lintegral π hp hp0 hCD,
    ProbabilityTheory.cond,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hD,
    Measure.bind_apply (hD.inter hG) hPm.aemeasurable,he]
  congr 1
  apply lintegral_congr
  intro w
  have hMul : p w * C w D = P w (D∩G) := by
    by_cases hw : p w = 0
    · rw [hw,zero_mul]
      exact ((measure_mono inter_subset_right).trans_eq hw).antisymm bot_le |>.symm
    · have hCs : C w = ProbabilityTheory.cond (P w) G := ite_eq_right hw
      rw [hCs,← smul_eq_mul,← Measure.smul_apply,prob_cond_smul_eq_restrict (P w) hw,
        Measure.restrict_apply hD]
  exact hMul

/-- At any finite size the mixture is the two actual pushforwards of the
same central law. Uniform relabelling is redundant because the cloud was
already symmetric, not because a marginal product is substituted. -/
theorem CompactStage.positiveEnd_bind_eq {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε)
    (hs : 0 < s) (hsd : s < d) (hG : ContDiff ℝ ∞ G₀) (hGP : IsProbDensity G₀) (N : ℕ) :
    (A.π.prod fairBool).bind (fun w => A.positiveEndLaw w N) = A.particlePositiveLaw N := by
  have := A.hπ
  have hM := A.positiveEndLaw_measurable hs hsd hG N
  have hSym := bind_isSymmetric (A.π.prod fairBool) hM (A.positiveEndLaw_symmetric hs hsd hGP N)
  let g : PacketParams d A.L → Phase d → ℝ := gZero G₀ A.ℓ
  have hPm : Measurable (fun w => prodLaw (g w) N) :=
    measurable_pi_densMeas (F := g) (A.measurable_central hG) N
  have hF (b : Bool) (w : PacketParams d A.L) : A.positiveEndLaw (w,b) N =
      (prodLaw (g w) N).map (fun Z i => branchPhase hd b (endFlow d N s (branchTime A.h b) Z i)) := by
    unfold CompactStage.positiveEndLaw
    rw [Measure.map_map (branchConfig hd b N).measurable (endFlow_measurable (Or.inl ⟨hs,hsd⟩) _)]
    rfl
  let F (b : Bool) := fun (Z : Config d N) i => branchPhase hd b (endFlow d N s (branchTime A.h b) Z i)
  have hFm (b : Bool) : Measurable (F b) :=
    (branchConfig hd b N).measurable.comp (endFlow_measurable (Or.inl ⟨hs,hsd⟩) _)
  have hEq (b : Bool) : A.π.bind (fun w => A.positiveEndLaw (w,b) N) = (A.centralLaw N).map (F b) := by
    simp_rw [hF]
    exact (Measure.map_bind hPm.aemeasurable (hFm b).aemeasurable).symm
  have he := (bind_fairBool A.π hM).trans (by rw [hEq false,hEq true])
  have hm : mixLaw ((A.centralLaw N).map (F false)) ((A.centralLaw N).map (F true)) =
      (A.π.prod fairBool).bind (fun w => A.positiveEndLaw w N) := he.symm
  have hF0 : F false = endFlow d N s (-A.h) := rfl
  have hF1 : F true = fun Z i =>
      (swapIso hd (endFlow d N s A.h Z i).1,swapIso hd (endFlow d N s A.h Z i).2) := rfl
  unfold CompactStage.particlePositiveLaw eqTwoLaw
  rw [← hF0,← hF1,hm,symmLaw_eq_of_symmetric hSym]

end KineticRiesz.Impl.LaneH.SlowUltra
