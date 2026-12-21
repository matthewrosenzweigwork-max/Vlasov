module
public import KineticRiesz.Ext.SF14.Base
public import KineticRiesz.Impl.LaneC.LemPairRow8

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.SF
open KineticRiesz.Fluct KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneC.PairFlow
variable {d : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Z : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
  {t : Icc (0:ℝ) T} {L : ℝ≥0} {h r : ℝ}

def start (t : Icc (0:ℝ) T) (h : ℝ) := max ((t : ℝ) - h) 0

theorem start_le (t : Icc (0:ℝ) T) (hh : 0 < h) : start t h ≤ (t:ℝ) :=
  max_le (sub_le_self _ hh.le) t.2.1

theorem width (t : Icc (0:ℝ) T) (h : ℝ) : (t:ℝ) - start t h ≤ h :=
  sub_le_comm.mpr (le_max_left _ _)

theorem zero_KR (hχ : IsRadialCutoff χ) (K : Pos d → Pos d) :
    KR K χ 0 = fun _ => 0 := by
  ext1 y
  simp [KR,hχ.2.2.2.1 0 (by simp)]

theorem zero_lip (hχ : IsRadialCutoff χ) (K : Pos d → Pos d) : LipschitzWith 0 (KR K χ 0) := by
  rw [zero_KR hχ]
  exact LipschitzWith.const _

theorem as_pair (hχ : IsRadialCutoff χ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Z)
    (t : Icc (0:ℝ) T) (h : ℝ) :
    IsPairPath K χ f 2 0 (start t h) t (P Z t) := by
  have hsub : Icc (start t h) (t:ℝ) ⊆ Icc 0 (T : ℝ) :=
    Icc_subset_Icc (le_max_right _ _) t.2.2
  intro zz
  unfold P clampT
  refine ⟨?_, fun u hu => ?_⟩
  · have hp : projIcc 0 (T : ℝ) T.2 t = t := projIcc_of_mem _ t.2
    simp only [hp, (hZ t zz.1).1, (hZ t zz.2).1]
  · have huT : u ∈ Icc 0 (T : ℝ) := hsub hu
    have hp : projIcc 0 (T : ℝ) T.2 u = ⟨u, huT⟩ := projIcc_of_mem _ huT
    have h1 := ((hZ t zz.1).2 ⟨u, huT⟩).mono hsub
    have h2 := ((hZ t zz.2).2 ⟨u, huT⟩).mono hsub
    simp only [hp, zero_KR hχ, smul_zero, add_zero]
    exact h1.prodMk h2

structure Window (K : Pos d → Pos d) (χ : Pos d → ℝ) (f : ℝ → Phase d → ℝ)
    (Z : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d)
    (L : ℝ≥0) (t : Icc (0:ℝ) T) (h : ℝ) : Prop where
  cut : IsRadialCutoff χ
  path : IsPairPath K χ f 2 0 (start t h) t (P Z t)
  force : ∀ u ∈ Icc (start t h) (t:ℝ), LipschitzWith L (vlasovForce K (f u))
  small : ((L:ℝ) + 2 * (((2:ℕ) - 1 : ℝ)⁻¹ * ((0:ℝ≥0):ℝ))) * h ^ 2 ≤ 1 / 32
  pos : 0 < h
  le : h ≤ 1

def rel (Z : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d)
    (t : Icc (0:ℝ) T) (z : Phase d × Phase d) (u : ℝ) :=
  (P Z t z u).1.1 - (P Z t z u).2.1

def ind (Z : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d)
    (t : Icc (0:ℝ) T) (r u : ℝ) (z : Phase d × Phase d) : ℝ≥0∞ :=
  (closedBall (0 : Pos d) (2 * r)).indicator 1 (rel Z t z u)

def occ (Z : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d)
    (t : Icc (0:ℝ) T) (h r : ℝ) (z : Phase d × Phase d) : ℝ≥0∞ :=
  ∫⁻ u in Icc (start t h) (t:ℝ), ind Z t r u z

theorem as_Kr (K : Pos d → Pos d) (χ : Pos d → ℝ) (r : ℝ) (x : Pos d) :
    dyadicPiece K χ r x = Kr K χ r x := by
  by_cases hx : x = 0
  · simp [hx,dyadicPiece,Kr]
  simp [hx,dyadicPiece,Kr]

theorem kernel_eq (K : Pos d → Pos d) (χ : Pos d → ℝ) (r u : ℝ) (z z' : Phase d) :
    scoreFreeIntegrand K χ Z r t u z z' = Kr K χ r (rel Z t (z,z') u) :=
  as_Kr _ _ _ _

theorem Window.kernel_ii (W : Window K χ f Z L t h) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hr : 0 < r) (z z' : Phase d) :
    IntervalIntegrable (fun u => scoreFreeIntegrand K χ Z r t u z z') volume
      (start t h) (t:ℝ) := by
  have hp : ContinuousOn (P Z t (z,z')) (Icc (start t h) (t:ℝ)) :=
    fun u hu => ((W.path (z,z')).2 u hu).continuousWithinAt
  simp only [kernel_eq]
  refine ContinuousOn.intervalIntegrable_of_Icc (start_le t W.pos) ?_
  exact (Kr_continuous W.cut hK2.continuousOn hr).comp_continuousOn
    (hp.fst.fst.sub hp.snd.fst)

#print axioms as_pair
#print axioms Window.kernel_ii
end KineticRiesz.Pro.SF
