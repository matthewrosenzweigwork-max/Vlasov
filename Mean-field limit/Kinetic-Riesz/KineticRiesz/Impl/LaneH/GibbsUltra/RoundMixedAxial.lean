module
public import KineticRiesz.Impl.LaneH.GibbsUltra.RoundActual
public import KineticRiesz.Impl.LaneH.GibbsUltra.FillAxial
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.GibbsUltra
open MeasureTheory ProbabilityTheory Set Filter KineticRiesz KineticRiesz.LaneH KineticRiesz.LaneG
open KineticRiesz.Pro.Round KineticRiesz.Pro.Round.Recovery
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Impl.LaneG.Perturb
open KineticRiesz.Impl.LaneG.Round KineticRiesz.Impl.LaneC.FailIII
open scoped ENNReal
variable {d n : ℕ}
variable {s lam a b c η u V W₀ R r K U : ℝ}
variable {D : FailData d} {E : ℕ → ℕ → ℝ}
variable {Y : ℕ → (n : ℕ) → (Fin n → Param d) → Config d (2*n)}

/-- Push the actual two signed original branches from the single conditioned
array to their mixed law *before* any relabeling or observation. -/
theorem setup_axial_mixed (T : Setup D s lam a b c η u E V W₀ R r K U Y) :
    ∃ pmin : ℝ, 0 < pmin ∧
      ∀ᶠ j in atTop, ∀ᶠ n in atTop,
        ∀ᵐ Z ∂(mixed D s lam (stepH a (2*n)) j (event D j a b c u (E j) V W₀ n) (Y j n)),
          ∀ i : Fin n,
            3*pmin*stepH a (2*n)/8 ≤
              |lastCoord (Z (finProdFinEquiv (0,i))).1 - lastCoord (Z (finProdFinEquiv (1,i))).1| := by
  obtain ⟨pmin,hp,hAx⟩ := setup_axial_on_raw T
  refine ⟨pmin,hp,?_⟩
  filter_upwards [hAx,T.hm] with j hj hm
  filter_upwards [hj,hm,T.ht] with n hn hm' ht
  let h := stepH a (2*n)
  let α := 3*pmin*h/8
  let A := event D j a b c u (E j) V W₀ n
  let G : Set (Config d (2*n)) := {Z | ∀ i : Fin n, α ≤
    |lastCoord (Z (finProdFinEquiv (0,i))).1 - lastCoord (Z (finProdFinEquiv (1,i))).1|}
  have hG : MeasurableSet G := by
    simp only [G,ofPred_forall]
    refine MeasurableSet.iInter fun i => measurableSet_le measurable_const ?_
    exact continuous_abs.measurable.comp
      ((measurable_lastCoord.comp (measurable_pi_apply _).fst).sub
      (measurable_lastCoord.comp (measurable_pi_apply _).fst))
  have hd : 0 < d := by have := T.H.hd; omega
  have hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨T.H.hs,T.H.hsd⟩
  have hTm := left_mem_Icc.mpr (neg_le_self ht.hh.le)
  have hTp := right_mem_Icc.mpr (neg_le_self ht.hh.le)
  have hM := measurable_exactFlowAt (N := 2*n) hs' T.hlam ht.hh.le hTm
  have hP := (measurable_phaseMap' (N := 2*n) (srcS d)).comp
    (measurable_exactFlowAt hs' T.hlam ht.hh.le hTp)
  change ∀ᵐ Z ∂mixed D s lam h j A (Y j n), Z ∈ G
  unfold mixed endpoints mixLaw
  apply Measure.ae_smul_measure
  rw [ae_add_measure_iff]
  refine ⟨(ae_map_iff hM.aemeasurable hG).2 ((ae_map_iff hm'.aemeasurable (hM hG)).2 ?_),
    (ae_map_iff hP.aemeasurable hG).2 ((ae_map_iff hm'.aemeasurable (hP hG)).2 ?_)⟩
  · filter_upwards [hn] with q hq
    have hRefl (x : Pos d) : LinearIsometryEquiv.refl ℝ (Pos d) x = x := rfl
    intro i
    have hh := hq false i
    simpa only [lastCoord_eq_fin hd,side,branchIso,Bool.false_eq_true,↓reduceIte,neg_one_mul,
      hRefl,lastIndex,α,h] using hh
  · filter_upwards [hn] with q hq
    have hRefl (x : Pos d) : LinearIsometryEquiv.refl ℝ (Pos d) x = x := rfl
    intro i
    have hh := hq true i
    simpa only [Function.comp_apply,lastCoord_eq_fin hd,side,branchIso,↓reduceIte,one_mul,
      phaseMapS,phaseMap,lastIndex,α,h] using hh

end KineticRiesz.Impl.LaneH.GibbsUltra
