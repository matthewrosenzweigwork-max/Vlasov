module

public import KineticRiesz.Frozen.LaneC.ThmMain
public import KineticRiesz.Frozen.LaneF.ThMain
public import KineticRiesz.Frozen.LaneG.FirstK
public import KineticRiesz.Frozen.LaneG.OrbitExp
public import KineticRiesz.Frozen.LaneG.DensLaw
public import KineticRiesz.Pro.CovMix
public import KineticRiesz.Pro.ThMainWeighted
public import KineticRiesz.Pro.ThMainLabels
public import KineticRiesz.Pro.ThMainIID
public import KineticRiesz.Impl.LaneE.N6TopField
public import KineticRiesz.Impl.LaneE.TMaxRange
public import KineticRiesz.Impl.LaneE.X5cPath
public import KineticRiesz.Impl.LaneH.G4b.ExitBasic
public import KineticRiesz.LaneG.FailureAssemblyLaw

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Pro.Cov
open MeasureTheory Filter Topology Set
open KineticRiesz.LaneF KineticRiesz.LaneG KineticRiesz.Pro.ThMain
open KineticRiesz.Impl.LaneE.X5b KineticRiesz.Impl.LaneE.N6Top
open KineticRiesz.Impl.LaneH.G4b KineticRiesz.Impl.LaneG.Failure
open KineticRiesz.Impl.LaneA.ThClassPathMeas
open scoped ENNReal NNReal BoundedContinuousFunction
variable {d : ℕ} {s T : ℝ} {μ : Phase d → ℝ}
variable {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}

theorem eqRange_lt (hr : EqRange d s) : s < (d : ℝ)-1 := by
  rcases hr with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨hd,h⟩
  · norm_num at h ⊢
    have h4 : 4 ≤ Real.sqrt 22 :=
      (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    linarith
  · norm_num at h ⊢
    linarith
  · norm_num at h ⊢
    linarith
  · have h5 : (5 : ℝ) ≤ d := by exact_mod_cast hd
    linarith

theorem orbit_lt {q : ℕ} (hp : 2 ≤ d-q) (horb : orbitExp d s q < 1/4) :
    s < (d : ℝ)-1 := by
  have hq : ((q : ℕ) : ℝ) + 2 ≤ d := by exact_mod_cast (show q+2 ≤ d by omega)
  have h := (le_max_left _ (0:ℝ)).trans_lt horb
  change s+1-((d:ℝ)+q)/2 < 1/4 at h
  linarith

/-- Strict forward lifespan at a compact smooth endpoint; this is the continuation criterion
applied using the actual given solution, not an extra lifespan hypothesis. -/
theorem smooth_open_end (hs0 : 0 ≤ s) (hs : s < (d:ℝ)-1)
    (hμ : IsProbDensity μ) (hμs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ)
    (hμc : HasCompactSupport μ) (hT : 0 < T) (hf : IsSmoothRieszSol s 1 μ 0 T f) :
    ENNReal.ofReal T < smoothLifespanFwd s 1 μ := by
  have hs1 : s+1 < d := by linarith
  have hRng := lemRange_of hs0 hs1
  obtain ⟨hl, hSup, _, hCont⟩ := Impl.LaneA.lem_local s hRng μ hμ (.inl ⟨hμs,hμc⟩)
  by_contra h
  have hle : smoothLifespanFwd s 1 μ ≤ ENNReal.ofReal T := not_lt.mp h
  apply (hCont hμc 1).1 (hle.trans_lt ENNReal.ofReal_lt_top)
  obtain ⟨R,hR⟩ := hSup hμc 1 0 T le_rfl hT.le f hf
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) μ 0 T f := hf
  obtain ⟨B,hB⟩ := hf'.decay 6 0
  refine ⟨R,fieldC d s R * B,fun b hb g hg t ht => ?_⟩
  have hbT : (b : ℝ) ≤ T := by
    have hh := hb.trans_le hle
    rw [← ENNReal.ofReal_coe_nnreal] at hh
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg b.2).1 hh).le
  have he := (hl 1).2 0 b le_rfl b.2 g f hg (IsSmoothRieszSol.restrict hf le_rfl hbT) t ht
  have ht' : t ∈ Icc (0:ℝ) T := Icc_subset_Icc le_rfl hbT ht
  rw [he]
  refine ⟨hR t ht',fun j hj x => ?_⟩
  have hsmooth := Impl.LaneD.SpatialDecay.contDiff_slice ht' hf'.smooth
  have hcs : HasCompactSupport (f t) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Phase d) R)
      (fun z hz => image_eq_zero_of_notMem_tsupport (fun h => hz (hR t ht' h)))
  refine norm_iteratedFDeriv_rieszFieldSmooth_le hs0 hs1 j hsmooth hcs
    (fun z hz => mem_closedBall_zero_iff.1 (hR t ht' (subset_tsupport _ hz))) ?_ x
  intro z
  simpa only [pow_zero,one_mul] using hB t ht' z j hj

theorem weighted_lifespan (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ)-1)
    (hμ : IsProbDensity μ) (hμs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ)
    (hμc : HasCompactSupport μ) (hT : 0 < T) (hf : IsSmoothRieszSol s 1 μ 0 T f)
    (hΦ : IsSmoothCharFlow s 1 f 0 T Φ) :
    ∃ w, IsAdmissibleWeight w ∧ IsLengthAdmissible w μ ∧
      ENNReal.ofReal T < vlasovTStar (rieszForce s) w μ ∧
      IsWeightedCharSol (rieszForce s) w μ T f Φ := by
  obtain ⟨w, hw, hl⟩ := compact_length hμ hμs hμc
  have hs1 : s+1 < d := by linarith
  have hL := smooth_open_end hs0 hs hμ hμs hμc hT hf
  obtain ⟨b, hb⟩ := lt_iSup_iff.1 hL
  obtain ⟨⟨g,hg⟩,hb'⟩ := lt_iSup_iff.1 hb
  have hTb : T < (b : ℝ) := by
    rw [← ENNReal.ofReal_coe_nnreal] at hb'
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hT.le).1 hb'
  obtain ⟨Ψ,hΨ⟩ := exists_charFlow (lemRange_of hs0 hs1) (hT.trans hTb) hg
  have hwg := weighted_of_smooth hd hs0 hs1 hw hμ.1 hμc (hT.trans hTb) hg hΨ
  exact ⟨w,hw,hl,hb'.trans_le (le_iSup_of_le b (le_iSup_of_le ⟨g,Ψ,hwg⟩ le_rfl)),
    weighted_of_smooth hd hs0 hs1 hw hμ.1 hμc hT hf hΦ⟩

/-- Exact fixed-label convergence for the product, via the unrestricted frozen line 233 headline
on its own EqRange. The chosen smooth flow is identified using its weighted solution type. -/
theorem iid_labels (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hr : EqRange d s)
    (hμ : IsProbDensity μ) (hμs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ)
    (hμc : HasCompactSupport μ) (hT : 0 < T) (hf : IsSmoothRieszSol s 1 μ 0 T f)
    (hΦ : IsSmoothCharFlow s 1 f 0 T Φ) :
    let hΦr := isRieszCharSol_of_smooth hs0 (show s+1 < d by linarith [eqRange_lt hr]) hμ.1 hμc hT hf hΦ
    (∀ Φ', IsSmoothCharFlow s 1 f 0 T Φ' → ∀ t ∈ Icc (0:ℝ) T, Φ' t = Φ t) ∧
    FixedLabelsLaw id (fun _ => odeField s 1) T (prodLaw μ) (densMeas μ) (charPathOf hΦr.flow_continuous) := by
  intro hΦr
  have hs := eqRange_lt hr
  obtain ⟨w,hw,hl,ht,hWeighted⟩ := weighted_lifespan hd hs0 hs hμ hμs hμc hT hf hΦ
  have := KineticRiesz.Impl.LaneF.restore_densMeas_isProb hμ
  have hprob (N : ℕ) : IsProbabilityMeasure (prodLaw μ N) := by unfold prodLaw; infer_instance
  obtain ⟨CK, -, hK⟩ := kernelBounds_rieszForce (d:=d) hs0
  obtain ⟨f', Ψ, _, hun, hprop⟩ := KineticRiesz.thm_main hd (rieszForce s) s hs0
    (contDiffOn_rieszForce s) CK hK hr w μ hw hl T hT ht (prodLaw μ) hprob (fun _ _ h => h)
  obtain ⟨-,hA,-⟩ := hprop (fun N => (N:ℝ)⁻¹) (Or.inr rfl)
  have hEq t (ht : t ∈ Icc (0:ℝ) T) := (hun f Φ hWeighted t ht).2
  have hpath (ε : ℝ≥0∞) (he : 0 < ε) :
      Tendsto (fun N => prodLaw μ N {Z | ε ≤ (N:ℝ≥0∞)⁻¹ * ∑ i,
        ⨆ t : Icc (0:ℝ) T, edist (particlePath (odeField s 1) T Z t i) (Φ t (Z i))}) atTop (𝓝 0) := by
    simpa only [odeField, one_div, fun t : Icc (0:ℝ) T => hEq t t.2] using hA ε he
  have hγ := char_meas hΦr.flow_continuous
  refine ⟨?_, labels hs0 hγ (prodLaw μ) (fun N => prod_symm N hμ) hμ (init_iid hμ)
    (risk_of_tracking_prob hs0 hγ _ hpath)⟩
  intro Φ' hΦ' t ht
  have hW := weighted_of_smooth hd hs0 (show s+1 < d by linarith) hw hμ.1 hμc hT hf hΦ'
  exact ((hun f Φ' hW t ht).2).trans (hEq t ht).symm

def bundle (k : ℕ) (a : Fin k → Trace d T) : C(Icc (0:ℝ) T, Config d k) :=
  ⟨fun t i => a i t, continuous_pi (fun i => (a i).continuous)⟩

theorem bundle_cont (k : ℕ) : Continuous (bundle (d := d) (T := T) k) := by
  refine (show LipschitzWith 1 (bundle (d:=d) (T:=T) k) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul]
  refine (ContinuousMap.dist_le dist_nonneg).mpr fun t =>
    (dist_pi_le_iff dist_nonneg).2 fun i => ?_
  exact ((ContinuousMap.dist_le dist_nonneg).mp
      ((dist_pi_le_iff dist_nonneg).1 le_rfl i) t)

theorem fixed_paths {Q : (n : ℕ) → Measure (Config d n)} (hs0 : 0 ≤ s)
    (hΦ : IsRieszCharSol s μ T Φ)
    (h : FixedLabelsLaw id (fun _ => odeField s 1) T Q (densMeas μ) (charPathOf hΦ.flow_continuous)) :
    ∀ k : ℕ, 1 ≤ k → ∃ Ψ : Config d k → C(Icc (0:ℝ) T, Config d k), Continuous Ψ ∧
      (∀ z (t : Icc (0:ℝ) T) i, Ψ z t i = Φ t (z i)) ∧
      (∀ n : ℕ, AEMeasurable (fun Z => (firstK k n).comp (particlePathC (odeField s 1) T Z)) (Q (k+n))) ∧
      ∀ F : C(Icc (0:ℝ) T, Config d k) →ᵇ ℝ,
        Tendsto (fun n : ℕ => ∫ Z, F ((firstK k n).comp (particlePathC (odeField s 1) T Z)) ∂(Q (k+n)))
          atTop (𝓝 (∫ z, F (Ψ z) ∂(prodLaw μ k))) := by
  intro k hk
  let γ := charPathOf hΦ.flow_continuous
  let Ψ := fun z : Config d k => bundle k (fun i => γ (z i))
  refine ⟨Ψ, (bundle_cont k).comp (continuous_pi fun i => ?_), fun z t i => rfl, ?_, ?_⟩
  · have hc : Continuous γ :=
      KineticRiesz.Impl.LaneE.X5c.continuous_charPathOf hΦ.flow_continuous
    exact hc.comp (continuous_apply i)
  · intro n
    have hm := measurable_particlePathC_ode (d := d) (N := k+n) hs0 T
    have hm' : Measurable (fun Z : Config d (k+n) =>
        (firstK k n).comp (particlePathC (odeField s 1) T Z)) := by
      refine ContinuousMap.measurable_iff_eval.2 fun (t : Icc (0 : ℝ) T) => ?_
      change Measurable (fun Z : Config d (k+n) => firstK k n (particlePathC (odeField s 1) T Z t))
      exact (firstK k n).continuous.measurable.comp (ContinuousMap.measurable_iff_eval.1 hm t)
    exact hm'.aemeasurable
  · intro F
    let G := F.compContinuous ⟨bundle k,bundle_cont k⟩
    rw [Metric.tendsto_nhds]
    intro ε he
    have hseq : Tendsto (fun n : ℕ => k+n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_add_left n k) tendsto_id
    filter_upwards [hseq.eventually (h k hk G (ε/2) (by positivity))] with n hn
    rw [Real.dist_eq]
    exact (show _ ≤ ε/2 from hn (Nat.le_add_right k n)).trans_lt (half_lt_self he)

end KineticRiesz.Pro.Cov
