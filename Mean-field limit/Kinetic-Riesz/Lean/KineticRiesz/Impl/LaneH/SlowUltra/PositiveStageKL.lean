module
public import KineticRiesz.Impl.LaneH.SlowUltra.PositiveBudget
public import KineticRiesz.Impl.LaneH.SlowUltra.MeasurableStages

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory ProbabilityTheory KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneH
open scoped ENNReal ContDiff
variable {d : ℕ}

theorem positive_branch_kl_eq (hd : 2 ≤ d) (b : Bool) {s t : ℝ} (_hs : 0 < s) (_hsd : s < d)
    {g f : Phase d → ℝ} (hg : IsProbDensity g) (hf : IsProbDensity f) (hfm : Measurable f) (N : ℕ) :
    klDiv (((prodLaw g N).map (endFlow d N s t)).map (branchConfig hd b N)) (prodLaw f N) =
      klDiv ((prodLaw g N).map (endFlow d N s t)) (prodLaw (f ∘ branchPhase hd b) N) := by
  let F := f ∘ branchPhase hd b
  let S := branchPhase hd b
  have hFc : Measurable F := hfm.comp S.measurable
  have hF := branchPhase_density_prob hd b hf hfm
  have hP := LaneE.prodLaw_isProbabilityMeasure hg N
  have hR := LaneE.prodLaw_isProbabilityMeasure hF N
  have hEq : F ∘ S = f := by
    funext z
    change f (S (S z)) = f z
    have h := S.symm_apply_apply z
    change (branchPhase hd b).symm (S z) = z at h
    rw [branchPhase_symm] at h
    exact congrArg f h
  have he := branchConfig_prodLaw hd b N hF hFc
  rw [hEq] at he
  rw [← he]
  exact klDiv_map_measEquiv (branchConfig hd b N) _ _

theorem CompactStage.positiveEndLaw_kl_finite {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε)
    (hs : 0 < s) (hsd : s < d) (hG : ContDiff ℝ ∞ G₀) (hGK : HasCompactSupport G₀) (hGP : IsProbDensity G₀)
    (hf : IsProbDensity f) (hfc : Continuous f) (hfp : ∀ z, 0 < f z)
    {C : ℝ} (hC : 0 ≤ C) (hFlog : ∀ z, |Real.log (f z)| ≤ C*(1+‖z‖))
    (w : PacketParams d A.L × Bool) (N : ℕ) :
    klDiv (A.positiveEndLaw w N) (prodLaw f N) ≠ ⊤ := by
  let g := gZero G₀ A.ℓ w.1
  let t := branchTime A.h w.2
  let S := branchPhase hd w.2
  let F := f ∘ S
  have hg : IsProbDensity g := G4b.isProbDensity_gZero A.hL hGP A.hℓ w.1
  obtain ⟨hgc,hgK⟩ := g4b_gZero_reg ⟨hG,hGK⟩ A.hℓ w.1
  have hF := branchPhase_density_prob hd w.2 hf hfc.measurable
  have hFC : Continuous F := hfc.comp (branchPhase_continuous hd w.2)
  have hFL (z : Phase d) : |Real.log (F z)| ≤ C*(1+‖z‖) := by
    simpa only [F,Function.comp_apply,S,branchPhase_norm] using hFlog (S z)
  change klDiv (((prodLaw g N).map (endFlow d N s t)).map (branchConfig hd w.2 N)) (prodLaw f N) ≠ ⊤
  rw [positive_branch_kl_eq hd w.2 hs hsd hg hf hfc.measurable]
  by_cases hN : 0 < N
  · have hgE := (product_energyCond hd hs hsd hg hgc.continuous hgK).1
    have h := endpoint_product_entropy (t:=t) hs hsd hg hgc.continuous.measurable hF hFC.measurable
      (fun z => hfp (S z)) (⟨0,hN⟩ : Fin N) (compact_densMeas_log_integrable hgc.continuous hgK hg.1)
      (fun i => log_firstEndpoint_integrable hd hs hsd hg hgc.continuous hgK hgE hFC
        (fun z => hfp (S z)) hC hFL i)
    rw [h]
    exact ENNReal.ofReal_ne_top
  · have hn : N = 0 := by omega
    subst N
    have hQ := LaneE.prodLaw_isProbabilityMeasure hF 0
    have hPhi : endFlow d 0 s t = id := funext fun _ => Subsingleton.elim _ _
    have hProd : prodLaw g 0 = prodLaw F 0 := by
      unfold prodLaw
      exact congrArg Measure.pi (funext fun i : Fin 0 => Fin.elim0 i)
    rw [hPhi,Measure.map_id,hProd,klDiv_self]
    exact ENNReal.zero_ne_top

theorem CompactStage.positiveEnd_specific_bound {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε) (hA : A.CenterBounded)
    (hs : 0 < s) (hsd : s < d) (hG : ContDiff ℝ ∞ G₀) (hGK : HasCompactSupport G₀) (hGP : IsProbDensity G₀)
    (hf : IsProbDensity f) (hfc : Continuous f) (hfp : ∀ z, 0 < f z)
    {C : ℝ} (hC : 0 ≤ C) (hFlog : ∀ z, |Real.log (f z)| ≤ C*(1+‖z‖)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ w ∂(A.π.prod fairBool), ∀ N : ℕ,
      (N:ℝ≥0∞)⁻¹ * klDiv (A.positiveEndLaw w N) (prodLaw f N) ≤ ENNReal.ofReal B := by
  have := A.hπ
  obtain ⟨B,R,V,hB,hR,hV,hEnv⟩ := A.central_envelope hd hA hs hsd hG hGK hGP
  let c := max 0 (Real.log B+C*(2+2*R^2+(4*A.h^2+2)*V))
  refine ⟨c,le_max_left _ _,?_⟩
  apply ae_prodBool
  filter_upwards [hEnv] with w hw b N
  let g := gZero G₀ A.ℓ w
  let t := branchTime A.h b
  let S := branchPhase hd b
  let F := f ∘ S
  have hg : IsProbDensity g := hw.2.1
  have hF := branchPhase_density_prob hd b hf hfc.measurable
  have hFc : Continuous F := hfc.comp (branchPhase_continuous hd b)
  have hFlog' (z : Phase d) : |Real.log (F z)| ≤ C*(1+‖z‖) := by
    simpa only [F,Function.comp_apply,S,branchPhase_norm] using hFlog (S z)
  have ht : |t| ≤ A.h := by cases b <;> simp [t,branchTime,abs_of_nonneg A.hpos.le]
  change (N:ℝ≥0∞)⁻¹*klDiv (((prodLaw g N).map (endFlow d N s t)).map (branchConfig hd b N)) (prodLaw f N) ≤ _
  rw [positive_branch_kl_eq hd b hs hsd hg hf hfc.measurable]
  exact (positive_specificEntropy_bound hd hs hsd hg hw.1.continuous hF hFc (fun z => hfp (S z))
    hB hR hV A.hpos.le hC hw.2.2.2.1 hw.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2 ht hFlog').trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))

end KineticRiesz.Impl.LaneH.SlowUltra
