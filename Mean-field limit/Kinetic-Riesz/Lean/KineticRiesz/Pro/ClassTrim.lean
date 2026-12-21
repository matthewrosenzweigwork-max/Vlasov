module
public import KineticRiesz.Pro.ClassRound
public import KineticRiesz.Impl.LaneF.EstBasic
public import KineticRiesz.Impl.LaneF.RestoreBasic

/-! Smooth representatives with a margin for the subsequent shifts.
This replaces the lower envelope and the product of retention probabilities
in the case of product reference data. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneF

attribute [local instance] phaseHaar configHaar
variable {d q : ℕ} {hq : 2*q ≤ d} {μ h : Phase d → ℝ} {u c : ℝ}

def shave (u x : ℝ) := (x-u) * Real.smoothTransition ((x-u)/u)

lemma shave_zero (hu : 0 < u) {x : ℝ} (hx : x ≤ u) : shave u x = 0 := by
  rw [shave, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hu.le), mul_zero]

lemma shave_on (hu : 0 < u) {x : ℝ} (hx : u < x) : 0 ≤ shave u x ∧ shave u x ≤ x-u :=
  ⟨mul_nonneg (sub_nonneg.mpr hx.le) (Real.smoothTransition.nonneg _),
    mul_le_of_le_one_right (sub_nonneg.mpr hx.le) (Real.smoothTransition.le_one _)⟩

lemma shave_bounds (hu : 0 < u) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ shave u x ∧ shave u x ≤ x ∧ x - shave u x ≤ 2*u := by
  rcases le_or_gt x u with h|h
  · rw [shave_zero hu h]; exact ⟨le_rfl,hx,by linarith⟩
  obtain ⟨h0,h1⟩ := shave_on hu h
  refine ⟨h0,by linarith,?_⟩
  by_cases h2 : 2*u ≤ x
  · rw [shave,Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hu]; linarith)]
    linarith
  · linarith

def kept (μ : Phase d → ℝ) (u : ℝ) := fun z => shave u (μ z)
def massKept (μ : Phase d → ℝ) (u : ℝ) := ∫ z, kept μ u z
def trimmed (μ : Phase d → ℝ) (u : ℝ) := fun z => kept μ u z / massKept μ u

lemma kept_smooth (hb : BumpWith q hq c h μ) (u : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (kept μ u) := by
  have hμ := bump_contDiff hb (n := ⊤)
  exact (hμ.sub contDiff_const).mul (Real.smoothTransition.contDiff.comp
    ((hμ.sub contDiff_const).div_const _))

lemma kept_support (hb : BumpWith q hq c h μ) (hu : 0 < u) :
    HasCompactSupport (kept μ u) :=
  (bump_hasCompactSupport hb).mono fun x hx h0 =>
    hx (shave_zero hu (by rw [h0]; exact hu.le))

lemma mass_bounds (hb : BumpWith q hq c h μ) (hu : 0 < u) :
    1 - 2*u*volume.real (tsupport μ) ≤ massKept μ u ∧ massKept μ u < 1 := by
  have hi := (kept_smooth hb u).continuous.integrable_of_hasCompactSupport
    (μ := (volume : Measure (Phase d))) (kept_support hb hu)
  have him := bump_integrable hb
  have hcs := bump_hasCompactSupport hb
  have he : (∫ z, μ z - kept μ u z) = 1 - massKept μ u := by
    rw [integral_sub him hi,bump_integral hb,massKept]
  have hbnd (z) := shave_bounds hu (bump_nonneg hb z)
  have hnn (z) : 0 ≤ μ z - kept μ u z := sub_nonneg.mpr (hbnd z).2.1
  constructor
  · have hle : (∫ z, μ z - kept μ u z) ≤ 2*u*volume.real (tsupport μ) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport μ) (fun z hz => by
        have h0 := image_eq_zero_of_notMem_tsupport hz
        rw [kept,h0,shave_zero hu hu.le,sub_zero]), mul_comm]
      have hi' : IntegrableOn (fun _ => 2*u) (tsupport μ) volume :=
        integrableOn_const hcs.isCompact.measure_lt_top.ne
      have h := integral_mono (him.sub hi).restrict hi' (fun z => (hbnd z).2.2)
      rwa [setIntegral_const,smul_eq_mul] at h
    linarith
  · obtain ⟨z,hz⟩ := hb.2.2.2.1
    change 0 < h z at hz
    have hp : 0 < μ z := by
      rw [hb.2.2.1 z,if_pos hz]
      exact mul_pos (bump_c_pos hb) (Real.exp_pos _)
    have hh : μ z - kept μ u z ≠ 0 := by
      unfold kept
      rcases le_or_gt (μ z) u with h|h
      · rw [shave_zero hu h]; linarith
      · linarith [(shave_on hu h).2]
    have hpos : 0 < ∫ z, μ z - kept μ u z :=
      Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := z)
        ((bump_contDiff hb (n := 1)).continuous.sub (kept_smooth hb u).continuous)
        (hcs.sub (kept_support hb hu)) hnn hh
    rw [he] at hpos
    linarith

theorem trimmed_spec (hb : BumpWith q hq c h μ) (hu : 0 < u) (hM : 0 < massKept μ u) :
    IsProbDensity (trimmed μ u) ∧
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (trimmed μ u) ∧ HasCompactSupport (trimmed μ u) ∧
    (∀ z, trimmed μ u z ≠ 0 → u < μ z) ∧
    ∀ z, massKept μ u * trimmed μ u z ≤ μ z := by
  have hi := (kept_smooth hb u).continuous.integrable_of_hasCompactSupport
    (μ := (volume : Measure (Phase d))) (kept_support hb hu)
  refine ⟨⟨fun z => div_nonneg (shave_bounds hu (bump_nonneg hb z)).1 hM.le,hi.div_const _,?_⟩,
    (kept_smooth hb u).div_const _,(kept_support hb hu).mono ?_,?_,?_⟩
  · unfold trimmed
    rw [integral_div,show (∫ z, kept μ u z) = massKept μ u from rfl,div_self hM.ne']
  · exact fun z hz h => hz (by simp [trimmed,h])
  · intro z hz
    exact lt_of_not_ge fun h => hz (by simp [trimmed,kept,shave_zero hu h])
  · intro z
    rw [trimmed,mul_div_cancel₀ _ hM.ne']
    exact (shave_bounds hu (bump_nonneg hb z)).2.1

end KineticRiesz.Pro.Class
