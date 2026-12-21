module
public import KineticRiesz.Pro.ThMainSelect
public import KineticRiesz.Pro.ClassReference
public import KineticRiesz.Pro.ClassRound
public import KineticRiesz.Impl.LaneD.TimeCont
public import KineticRiesz.Impl.LaneE.N6TopField
public import KineticRiesz.Impl.LaneH.G4b.ExitBasic

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory Filter Topology Set Metric KineticRiesz.LaneF
open KineticRiesz.Impl.LaneE.X5b KineticRiesz.Impl.LaneE.N6Top
open KineticRiesz.Impl.LaneD.TimeCont
open scoped ENNReal NNReal
attribute [local instance] KineticRiesz.Pro.Class.phaseHaar

variable {d q : ℕ} {s T c : ℝ} {hq : 2*q ≤ d} {h μ : Phase d → ℝ}
variable {Ψ : ℝ → Phase d → Phase d}

theorem support_of_concentrated_dens {f : Phase d → ℝ} (hf : Continuous f)
    (h0 : ∀ z, 0 ≤ f z) {R : ℝ}
    (hs : ∀ᵐ z ∂densMeas f, z ∈ closedBall (0 : Phase d) R) :
    tsupport f ⊆ closedBall (0 : Phase d) R := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  by_contra hz'
  have hp : 0 < f z := lt_of_le_of_ne (h0 z) (Function.mem_support.mp hz).symm
  let W := {z : Phase d | 0 < f z} ∩ (closedBall (0 : Phase d) R)ᶜ
  have hW : IsOpen W := (isOpen_lt continuous_const hf).inter isClosed_closedBall.isOpen_compl
  have hW0 : (volume : Measure (Phase d)) W = 0 := by
    unfold densMeas at hs
    rw [ae_withDensity_iff hf.measurable.ennreal_ofReal] at hs
    apply measure_mono_null (t := {z : Phase d | ¬ (ENNReal.ofReal (f z) ≠ 0 → z ∈ closedBall 0 R)}) ?_
      (ae_iff.mp hs)
    intro x hx hA
    exact hx.2 (hA (ENNReal.ofReal_pos.mpr hx.1).ne')
  exact (hW.measure_pos volume ⟨z,hp,hz'⟩).ne' hW0

/-- The characteristic image of the compact initial support gives a common ball;
this uses the supplied flow, not a separate boundedness assumption on its density. -/
theorem compact_push_support (hT : 0 ≤ T) (hμs : Continuous μ) (hμc : HasCompactSupport μ)
    (hΨ : IsRieszCharSol s μ T Ψ) :
    ∃ R : ℝ, ∀ t ∈ Icc (0:ℝ) T, ∀ᵐ z ∂pushDensity μ Ψ t, z ∈ closedBall (0 : Phase d) R := by
  let K := Icc (0:ℝ) T ×ˢ tsupport μ
  have hK : IsCompact K := isCompact_Icc.prod hμc.isCompact
  have hc : ContinuousOn (Function.uncurry Ψ) K :=
    hΨ.flow_continuous.mono (prod_mono subset_rfl (subset_univ _))
  obtain ⟨R,hR⟩ := (hK.image_of_continuousOn hc).isBounded.subset_closedBall 0
  have hμa : ∀ᵐ x ∂densMeas μ, x ∈ tsupport μ := by
    unfold densMeas
    rw [ae_withDensity_iff hμs.measurable.ennreal_ofReal]
    exact ae_of_all _ fun x hx => by
      by_contra hnot
      apply hx
      rw [image_eq_zero_of_notMem_tsupport hnot,ENNReal.ofReal_zero]
  refine ⟨R,fun t ht => ?_⟩
  have hm := (LaneA.rieszCharSol_continuous_slice hΨ ht).measurable
  show ∀ᵐ z ∂(densMeas μ).map (Ψ t), z ∈ closedBall (0 : Phase d) R
  refine (ae_map_iff hm.aemeasurable measurableSet_closedBall).2 ?_
  filter_upwards [hμa] with z hz
  exact hR ⟨(t,z),⟨ht,hz⟩,rfl⟩

/-- Equality of density measures identifies the smooth nonnegative representative
with the nonnegative part of F. No sign or smoothness of max(0,F) is assumed. -/
theorem density_eq_on_pos {f g : Phase d → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ z, 0 ≤ f z) (he : densMeas f = densMeas g) :
    f = fun z => max 0 (g z) := by
  have hg' : Continuous (fun z => max 0 (g z)) := continuous_const.max hg
  have hme : densMeas f = densMeas (fun z => max 0 (g z)) := by
    rw [he]
    unfold densMeas
    congr 1
    funext z
    change ENNReal.ofReal (g z) = ENNReal.ofReal (max 0 (g z))
    by_cases hz : 0 ≤ g z
    · exact congrArg ENNReal.ofReal (max_eq_right hz).symm
    · have hneg : g z ≤ 0 := le_of_not_ge hz
      rw [max_eq_left hneg, ENNReal.ofReal_zero]
      exact ENNReal.ofReal_eq_zero.mpr hneg
  have hae := (withDensity_eq_iff_of_sigmaFinite hf.measurable.ennreal_ofReal.aemeasurable
    hg'.measurable.ennreal_ofReal.aemeasurable).1 hme
  have heq := (Continuous.ae_eq_iff_eq volume (ENNReal.continuous_ofReal.comp hf)
    (ENNReal.continuous_ofReal.comp hg')).1 hae
  funext z
  exact (ENNReal.ofReal_eq_ofReal_iff (hf0 z) (le_max_left _ _)).1 (congrFun heq z)

/-- Derivative bounds transfer from F to a nonnegative smooth f, without requiring
that max(0,F) be smooth for arbitrary F. Work first on the positive open set for
this actual f, then use continuity on its closure and zero derivatives outside. -/
theorem derivative_le_from_pos {f g : Phase d → ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hg : Continuous g)
    (hf0 : ∀ z, 0 ≤ f z) (he : densMeas f = densMeas g)
    {R M : ℝ} (hB : tsupport f ⊆ closedBall (0:Phase d) R) (hM : 0 ≤ M) (j : ℕ)
    (hgB : ∀ z ∈ closedBall (0:Phase d) R, ‖iteratedFDeriv ℝ j g z‖ ≤ M) :
    ∀ z, ‖iteratedFDeriv ℝ j f z‖ ≤ M := by
  have hpos (z) (hz : f z ≠ 0) : g z = f z := by
    have h := congrFun (density_eq_on_pos hf.continuous hg hf0 he) z
    have hg0 : 0 ≤ g z := by
      by_contra hgneg
      exact hz (h.trans (max_eq_left (le_of_not_ge hgneg)))
    simpa only [max_eq_right hg0] using h.symm
  have hsub (z) (hz : z ∈ Function.support f) : ‖iteratedFDeriv ℝ j f z‖ ≤ M := by
    have hz' : 0 < f z := lt_of_le_of_ne (hf0 z) (Function.mem_support.mp hz).symm
    have hloc : f =ᶠ[𝓝 z] g := by
      filter_upwards [(hf.continuous.tendsto z).eventually (lt_mem_nhds hz')] with w hw
      exact (hpos w hw.ne').symm
    rw [(hloc.iteratedFDeriv ℝ j).eq_of_nhds]
    exact hgB z (hB (subset_tsupport _ hz))
  intro z
  by_cases hz : z ∈ tsupport f
  · exact le_on_closure hsub
      (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.continuousOn
      continuousOn_const hz
  · have hnmem : z ∉ Function.support (iteratedFDeriv ℝ j f) := fun hh =>
      hz (support_iteratedFDeriv_subset j hh)
    rw [Function.notMem_support.mp hnmem, norm_zero]
    exact hM

private theorem supplied_derivative_bound_one {F : ℝ → Phase d → ℝ} (hT : 0 < T)
    (hF : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry F) (Icc 0 T ×ˢ univ))
    (R : ℝ) (j : ℕ) :
    ∃ A : ℝ, ∀ t ∈ Icc (0:ℝ) T, ∀ z ∈ closedBall (0:Phase d) R,
      ‖iteratedFDeriv ℝ j (F t) z‖ ≤ A := by
  have : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hG : Continuous (fun p : Icc (0 : ℝ) T × Phase d =>
      iteratedFDeriv ℝ j (F (↑p.1 : ℝ)) p.2) :=
    continuous_iteratedFDeriv_slice (d := d) (f := F) hT hF j
  have hK : IsCompact ((univ : Set (Icc (0 : ℝ) T)) ×ˢ closedBall (0 : Phase d) R) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  exact ⟨A, fun t ht z hz => hA (⟨t, ht⟩, z) ⟨mem_univ _, hz⟩⟩

private theorem supplied_derivative_bounds {F : ℝ → Phase d → ℝ} (hT : 0 < T)
    (hF : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry F) (Icc 0 T ×ˢ univ))
    (R : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℕ, j ≤ 6 → ∀ t ∈ Icc (0:ℝ) T,
      ∀ z ∈ closedBall (0 : Phase d) R, ‖iteratedFDeriv ℝ j (F t) z‖ ≤ M := by
  choose B hB using fun j => supplied_derivative_bound_one hT hF R j
  let M : ℝ := ∑ j : Fin 7, |B j|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨M,hM,fun j hj t ht z hz => (hB j t ht z hz).trans ?_⟩
  let k : Fin 7 := ⟨j, Nat.lt_succ_of_le hj⟩
  have hk : |B (k : ℕ)| ≤ M := by
    unfold M
    exact Finset.single_le_sum (f := fun i : Fin 7 => |B (i : ℕ)|)
      (fun i _ => abs_nonneg (B (i : ℕ))) (Finset.mem_univ k)
  exact (le_abs_self (B j)).trans hk

theorem supplied_smooth_has_strict_horizon (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ)-1)
    (hb : BumpWith q hq c h μ) (hT : 0 < T)
    (hΨ : IsRieszCharSol s μ T Ψ)
    {F : ℝ → Phase d → ℝ}
    (hF : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry F) (Icc 0 T ×ˢ univ))
    (hP : ∀ t ∈ Icc (0:ℝ) T, pushDensity μ Ψ t = densMeas (F t)) :
    ENNReal.ofReal T < rieszTMax s μ := by
  have hs1 : s+1 < d := by linarith
  have hRng := lemRange_of hs0 hs1
  obtain ⟨hm,hμs,hμc⟩ := KineticRiesz.Pro.ThMain.bump_props (show BumpForm q hq μ from ⟨c,h,hb⟩)
  obtain ⟨R,hball⟩ := compact_push_support hT.le hμs.continuous hμc hΨ
  obtain ⟨hl,-,-,hCont⟩ := Impl.LaneA.lem_local s hRng μ hm (.inl ⟨hμs,hμc⟩)
  have hsmooth : ENNReal.ofReal T < smoothLifespanFwd s 1 μ := by
    by_contra hfail
    have hle := not_lt.mp hfail
    apply (hCont hμc 1).1 (hle.trans_lt ENNReal.ofReal_lt_top)
    obtain ⟨M,hM,hB⟩ := supplied_derivative_bounds hT hF R
    refine ⟨R,fieldC d s R*M,fun b hb' g hg t ht => ?_⟩
    have hbT : (b:ℝ) ≤ T := by
      have hbt := hb'.trans_le hle
      rw [← ENNReal.ofReal_coe_nnreal] at hbt
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg b.2).1 hbt).le
    have H : ∃ a : ℝ, ∃ g' : ℝ → Phase d → ℝ,
        0 < a ∧ a ≤ T ∧ t ∈ Icc 0 a ∧ IsSmoothRieszSol s 1 μ 0 a g' ∧ g t = g' t := by
      by_cases hb0 : 0 < (b:ℝ)
      · exact ⟨b,g,hb0,hbT,ht,hg,rfl⟩
      · have hbz : (b:ℝ) = 0 := le_antisymm (not_lt.mp hb0) b.2
        have htz : t = 0 := le_antisymm (ht.2.trans hbz.le) ht.1
        obtain ⟨τ,hτ,Y,hY,-⟩ := (hl 1).1
        let a := min T τ
        have ha : 0 < a := lt_min hT hτ
        have hYa : IsSmoothRieszSol s 1 μ 0 a Y :=
          KineticRiesz.Impl.LaneH.G4b.IsSmoothRieszSol.restrict hY (neg_nonpos.mpr hτ.le) (min_le_right _ _)
        refine ⟨a,Y,ha,min_le_left _ _, by simpa only [htz] using (left_mem_Icc.mpr ha.le),hYa,?_⟩
        rw [htz,hg.initial,hYa.initial]
    obtain ⟨a,g',ha,haT,hta,hga,hge⟩ := H
    rw [hge]
    obtain ⟨Y,hY⟩ := exists_charFlow hRng ha hga
    have hYr := isRieszCharSol_of_smooth hs0 hs1 hm.1 hμc ha hga hY
    have hYΨ := LaneA.rieszCharSol_eqOn_of_bump hd hs0 hs hb hYr (LaneA.rieszCharSol_mono hΨ haT)
    have htT : t ∈ Icc (0:ℝ) T := ⟨hta.1,hta.2.trans haT⟩
    have hgmeasure : pushDensity μ Y t = densMeas (g' t) :=
      pushDensity_eq_withDensity_sol hRng ha hga hY hta
    have heqmeasure : pushDensity μ Y t = pushDensity μ Ψ t := by
      unfold pushDensity
      rw [hYΨ t hta]
    have hmeasure : densMeas (g' t) = densMeas (F t) :=
      hgmeasure.symm.trans (heqmeasure.trans (hP t htT))
    have hgg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g' t) := Impl.LaneD.SpatialDecay.contDiff_slice hta hga.smooth
    have hg0 := (sol_nonneg_and_support hRng hm.1 hμc ha hga hY).choose_spec t hta
    have hgs : tsupport (g' t) ⊆ closedBall (0:Phase d) R := by
      apply support_of_concentrated_dens hgg.continuous hg0.1
      rw [← hgmeasure,heqmeasure]
      exact hball t htT
    have hgc : HasCompactSupport (g' t) :=
      HasCompactSupport.intro (isCompact_closedBall (0 : Phase d) R)
        (fun z hz => image_eq_zero_of_notMem_tsupport (fun ha => hz (hgs ha)))
    exact ⟨hgs,fun j hj x =>
      norm_iteratedFDeriv_rieszFieldSmooth_le hs0 hs1 j hgg hgc
        (fun z hz => mem_closedBall_zero_iff.1 (hgs (subset_tsupport _ hz)))
        (derivative_le_from_pos hgg (Impl.LaneD.SpatialDecay.contDiff_slice htT hF).continuous
          hg0.1 hmeasure hgs hM j (fun z hz => hB j hj t htT z hz)) x⟩
  obtain ⟨U,_,hTU,hU⟩ := ENNReal.lt_iff_exists_real_btwn.mp hsmooth
  obtain ⟨Y,hY,-⟩ := Impl.LaneE.X5s.exists_good hs0 hs1 hm.1 hμc hU
  refine hTU.trans_le ?_
  unfold rieszTMax
  let u : ℝ≥0 := ⟨U, le_of_lt ((ENNReal.ofReal_pos).1 (lt_of_le_of_lt bot_le hTU))⟩
  have hh : (u:ℝ≥0∞) ≤ ⨆ (V : ℝ≥0) (_ : ∃ Φ, IsRieszCharSol s μ V Φ), (V:ℝ≥0∞) :=
    (le_iSup (fun _ : ∃ Φ, IsRieszCharSol s μ u Φ => (u:ℝ≥0∞)) ⟨Y,hY⟩).trans
      (le_iSup (fun V : ℝ≥0 => ⨆ (_ : ∃ Φ, IsRieszCharSol s μ V Φ), (V:ℝ≥0∞)) u)
  change ENNReal.ofReal (u : ℝ) ≤ _
  simpa only [ENNReal.ofReal_coe_nnreal] using hh

end KineticRiesz.Pro.PrMany
