module

public import KineticRiesz.Pro.ThMainTail
public import KineticRiesz.Pro.ThMainCompare
public import KineticRiesz.Pro.ThMainTrack
public import KineticRiesz.LaneG.FailureInteractE5b
public import KineticRiesz.LaneG.FailureSmoothN
public import KineticRiesz.Frozen.Shared.ContiguousTo
public import KineticRiesz.Impl.LaneE.CriterionHellinger
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

variable {q : ℕ} {hq : 2*q ≤ d} {f : Phase d → ℝ}

open KineticRiesz.Impl.LaneG.Failure
variable {r L R ε : ℝ} {Φ : ℝ → Phase d → Phase d}

variable {P : (N : ℕ) → Measure (Config d N)} [∀ N, IsProbabilityMeasure (P N)]

open KineticRiesz.LaneG

theorem energy_of_small (hd : 2 ≤ d) (hs : 0 < s) (hsd : s < (d:ℝ)-1)
    (hf : IsProbDensity f) (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hi : InitCond f P) (hsym : ∀ N, IsSymmetric (P N))
    (hnc : ∀ N, ∀ᵐ Z ∂P N, NoCollision Z)
    (ht : tailSmall s P) :
    Tendsto (fun N => error s (vlasovEnergy s f) (P N)) atTop (𝓝 0) := by
  have := restore_densMeas_isProb hf
  have hfin := (iid_energy hd hs.le hsd hf hfc hfs).1
  obtain ⟨B,hB⟩ := hfs.isCompact.isBounded.exists_norm_le
  let R := max 1 B
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hb (z) (hz : f z ≠ 0) : ‖z‖ ≤ R :=
    (hB _ (subset_tsupport f hz)).trans (le_max_right _ _)
  have hb' (z) (hz : R < ‖z‖) : f z = 0 := by_contra (fun h => hz.not_ge (hb z h))
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε' := ENNReal.half_pos hε.ne'
  obtain ⟨η,-,hη,hη'⟩ := ENNReal.lt_iff_exists_real_btwn.mp (ENNReal.half_pos hε'.ne')
  have hη0 := ENNReal.ofReal_pos.mp hη
  obtain ⟨r₀,hr₀,hpot⟩ := exists_potTr_close (by omega : 1 ≤ d) f hfc.measurable hs.le
    (fun z hz => hb' z (hz.trans_le (norm_fst_le z))) (L:=2*R) le_rfl (by positivity) hfin.2.1.ne hfin.2.2.ne hη0
  obtain ⟨r,ht',hr,hr₀',hrL⟩ := ((ht _ hε').and
    ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
      ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r < r₀ from nhdsWithin_le_nhds (gt_mem_nhds hr₀)).and
       (nhdsWithin_le_nhds (gt_mem_nhds (show 0 < 2*R by positivity)))))).exists
  have hrL' : r ≤ 2 * R := le_of_lt hrL
  let φ : Phase d → ℝ := fun z => min (‖z.2‖ ^ 2) (R ^ 2)
  let g := potTr (d:=d) s r (2*R)
  have hm : Measurable φ := by unfold φ; fun_prop
  have hg : Measurable g := measurable_potTr _ _ _
  have hmean : |expectation f φ g - vlasovEnergy s f| ≤ η := by
    unfold expectation φ g
    rw [kinetic_cap hf hb' hfc.measurable, vlasovEnergy]
    have h := abs_le.mp (hpot r hr (le_of_lt hr₀'))
    exact abs_le.mpr ⟨by linarith [h.2],by linarith [h.1]⟩
  have hlim := stat_limit hf hi hsym hm hg (A:=R^2)
    (fun z => by
      rw [abs_of_nonneg (show 0 ≤ φ z from le_min (sq_nonneg _) (sq_nonneg _))]
      exact min_le_right _ _)
    (fun p => abs_potTr_le hs.le hr hrL' _)


  filter_upwards [eventually_gt_atTop 0,ht', ENNReal.tendsto_nhds_zero.1 hlim _ (ENNReal.half_pos hε'.ne')]
    with N hn htail hstat
  obtain ⟨i,hi'⟩ := first_label (u:=fun _ => f) (fun _ => hf) hi.1 N hn
  have hh := add_le_add htail (add_le_add hstat hη'.le)
  rw [ENNReal.add_halves,ENNReal.add_halves] at hh
  refine le_trans ?_ hh
  have hηc : ENNReal.ofReal η = ∫⁻ _Z, ENNReal.ofReal η ∂P N := by
    rw [lintegral_const, measure_univ, mul_one]
  rw [hηc, ← lintegral_add_right _ measurable_const, ← lintegral_add_left (tailCost_meas s r)]
  refine lintegral_mono_ae ?_
  filter_upwards [hnc N,support_all (hsym N) i hi' hfc.measurable] with Z hZ hz
  have hbZ (j) := hb _ (hz j)
  have he : stat φ g Z = trEnergy s r (2*R) Z := by
    have hh' (i) : φ (Z i) = ‖(Z i).2‖^2 :=
      min_eq_left (pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le _).trans (hbZ i)) _)
    simp only [stat,hh']; rfl
  refine (ENNReal.ofReal_le_ofReal (abs_sub_le _ (stat φ g Z) _)).trans
    (ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_))
  · rw [he]
    exact tail_le hs hr hrL' hn Z hZ hbZ
  exact (ENNReal.ofReal_le_ofReal (abs_sub_le _ (expectation f φ g) _)).trans
    (ENNReal.ofReal_add_le.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hmean)))

#print axioms energy_of_small

