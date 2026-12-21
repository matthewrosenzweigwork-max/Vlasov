module
public import KineticRiesz.Ext.KRFinal.Branch
public import KineticRiesz.Ext.KRCycles.Both
public import KineticRiesz.Ext.KRCycles.Event
public import KineticRiesz.Ext.KRRec.Setup
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.Round
open MeasureTheory Set Metric Filter Topology KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal
variable {d : ℕ}
open KineticRiesz.LaneH
open KRCycles KineticRiesz.Impl.LaneG.Round
variable {n : ℕ}

variable {δ : FailData d} {s a b c u V R lam : ℝ} {j : ℕ}
open Recovery
variable {η W r K U : ℝ} {E : ℕ → ℕ → ℝ}
    {X : ℕ → (n : ℕ) → (Fin n → Param d) → Config d (2*n)}
    {M σ : ℕ → ℝ}

theorem setup_mass (T : Setup δ s lam a b c η u E V W R r K U X)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (-(ε/2 * (2*n:ℕ)))) ≤
        Measure.pi (fun _ => params δ j) (event δ j a b c u (E j) V W n) := by
  have hp : ENNReal.ofReal (Real.exp (-ε)) < 1 := by
    simpa only [← ENNReal.ofReal_one] using
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε))
  filter_upwards [T.H.evt_at T.hD T.hu T.hV T.hW T.hE T.hz T.he hp] with j hj
  have := params_prob T.H.hd T.hD j
  filter_upwards [hj] with n hn
  rw [show -(ε/2 * ((2*n:ℕ):ℝ)) = n * (-ε) by push_cast; ring, Real.exp_nat_mul,
    ENNReal.ofReal_pow (Real.exp_pos _).le]
  exact admit_ge (good_meas T.H.hd T.hD _ _ _ _ _ _ _) hn

theorem observed (T : Setup δ s lam a b c η u E V W R r K U X)
    (hb : ∀ j : ℕ, 1 ≤ j → ∀ o V I, ∃ K η, Barrier δ s j o V I (M j) K η)
    (he : ∀ j N, E j N = M j * σ N)
    (hz : Tendsto σ atTop (𝓝 0)) (hp : ∀ᶠ N in atTop, 0 < σ N)
    (hx : ∀ᶠ j in atTop, ∀ o, ∀ t : ℝ, 0 < t → ∀ᶠ n in atTop,
      Precise s lam a W (σ (2*n)) t o (X j n) (event δ j a b c u (E j) V W n)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ I,
      let Q := raw δ s lam a b c u E V W X j n
      observedEntropy (roundX I ((((2*n:ℕ) : ℝ) ^ (-b)) / u)) Q (failF δ s) ≤
        ENNReal.ofReal (ε * (2*n:ℕ)) ∧
      observedEntropy (roundV I ((((2*n:ℕ) : ℝ) ^ (a-b)) / u)) Q (failF δ s) ≤
        ENNReal.ofReal (ε * (2*n:ℕ)) := by
  have hα := T.H.ha
  have hu := T.hu
  have hs := And.intro T.H.hs T.H.hsd
  refine KRCycles.both T.H.hd T.hD lam a u b hα hu (T.H.had.trans T.H.hb) T.H.hkernel
    (fun j n => event δ j a b c u (E j) V W n) X ?_ ?_
  · filter_upwards [setup_mass T one_pos] with j hj
    filter_upwards [hj] with n hn
    exact ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le hn).ne'
  intro ε hε
  have he' : 0 < ε / 2 := half_pos hε
  filter_upwards [eventually_ge_atTop 1, (gap_zero 2).eventually (ge_mem_nhds he'),
      setup_mass T hε,T.hm,hx] with j hj hjb hmass hm hpre o m I
  obtain ⟨J,t,hJ⟩ := hb j hj o m I
  refine ⟨J,hJ.comp,hJ.safe,?_⟩
  filter_upwards [hmass,hm,hpre o t hJ.pos,double_inf.eventually hp,
    (hz.comp double_inf).eventually (ge_mem_nhds hJ.pos),eventually_gt_atTop 0]
    with n hmass' hm' hpre' hp' hz' hn
  have hN : (1:ℝ) ≤ (2*n:ℕ) := by exact_mod_cast (show 1 ≤ 2*n by omega)
  have hh : 0 < stepH a (2*n) := by unfold stepH; positivity
  have hh1 : stepH a (2*n) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN (neg_nonpos.mpr hα.le)
  have hw : 0 < width u a b (2*n) m := by unfold width; split <;> positivity
  refine screened_branch T.H.hd T.hD hs T.hlam hm' (output_meas hs T.hlam a o hm')
    (output_pack s lam a o (X j n)) hmass' ?_
  have hm₀ := controlled T.H.hd T.hD hs T.hlam hJ hh hh1 hw hp' hz' (he j _) hm' hpre'
  refine hm₀.trans ?_
  intro S
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  refine mul_le_mul_left ?_ _
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hjb (by positivity)))
end KineticRiesz.Pro.Round
