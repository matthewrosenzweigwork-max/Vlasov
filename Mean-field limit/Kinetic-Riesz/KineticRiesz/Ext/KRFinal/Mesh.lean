module
public import KineticRiesz.Ext.KRFinal.Assembly
public import KineticRiesz.Frozen.LaneH.PhaseAtOne
public import KineticRiesz.Frozen.LaneH.LawSeq
public import KineticRiesz.Frozen.LaneH.IsProbDens
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.Round
open MeasureTheory Set Filter Topology KineticRiesz.LaneG KineticRiesz.LaneG.Scaling
  KineticRiesz.LaneF KineticRiesz.LaneH KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.Round
open scoped ENNReal NNReal ContDiff
variable {d : ℕ}

abbrev Modes (d : ℕ) := Option (Bool × Finset (Fin d))
def mesh (a b : ℝ) (N : ℕ) : Modes d → Phase d → Phase d
  | none => id
  | some (false, I) => roundX I ((N : ℝ) ^ (-b))
  | some (true, I) => roundV I ((N : ℝ) ^ (a-b))

def rate (C : ℝ) (N : ℕ) : Modes d → ℝ
  | none => C * Real.log N
  | some _ => 0

theorem mesh_meas (a b : ℝ) (N : ℕ) (i : Modes d) : Measurable (mesh a b N i) := by
  rcases i with _ | ⟨(_|_),I⟩
  · exact measurable_id
  · exact measurable_roundX' _ _
  · exact measurable_roundV' _ _

theorem rate_nn {C : ℝ} (hC : 0 ≤ C) (N : ℕ) (i : Modes d) : 0 ≤ rate C N i := by
  cases i
  · cases N
    · simp [rate]
    · exact mul_nonneg hC (Real.log_nonneg (by norm_cast; omega))
  · exact le_rfl

theorem obs_id {N : ℕ} (μ : Measure (Config d N)) (f : Phase d → ℝ) :
    observedEntropy id μ f = InformationTheory.klDiv μ (prodLaw f N) := by
  unfold observedEntropy prodLaw
  simp only [id_eq, Measure.map_id, Measure.map_id']

theorem gap_even {s : ℝ} {φ : Pos d → ℝ} {Q : (N : ℕ) → Config d N → ℝ} {ε : ℝ}
    (h : ∀ᶠ n : ℕ in atTop,
      expectFirstAtOne s φ (densLaw (Q (2 * (n+1) - 1 + 1))) ≤ 1/2 + ε) :
    ∀ᶠ N in atTop, Even N → ∀ hN : 0 < N,
      ∫ Z, φ (phaseAtOne s Z ⟨0,hN⟩).1 ∂(lawSeq Q N) ≤ 1/2 + ε := by
  simp_rw [even_iff_two_dvd]
  apply eventually_dvd_of_mul (by decide : 0 < 2)
  obtain ⟨n, hn⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (n+1)] with m hm
  cases m with
  | zero => omega
  | succ m =>
    intro hN
    have he := hn m (by omega)
    change expectFirstAtOne s φ (lawSeq Q (2 * (m+1) - 1 + 1)) ≤ _ at he
    rw [expectFirstAtOne_index s φ (lawSeq Q) (c9_index (by decide : 0 < 2) m)] at he
    exact he
