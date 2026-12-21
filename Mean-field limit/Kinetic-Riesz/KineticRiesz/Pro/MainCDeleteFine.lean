module
public import KineticRiesz.Pro.MainCDeleteDiff
public import KineticRiesz.Pro.MainCDeleteC

/-! Bounded weight and deletion-compatible form of the fine primitive. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneM.Grad KineticRiesz.Impl.LaneB.Vacuum

open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.LemPairAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ α r b h t u s CK Ca e : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}


def clipTriangle (t h u : ℝ) := max 0 (min 1 (1-(t-u)/h))
lemma clipTriangle_meas (t h : ℝ) : Measurable (clipTriangle t h) := by
  unfold clipTriangle; fun_prop
lemma clipTriangle_le (t h u : ℝ) : |clipTriangle t h u| ≤ 1 := by
  rw [clipTriangle,abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)
lemma clipTriangle_eq (hh : 0 < h) (hu : u ∈ Icc (max (t-h) 0) t) :
    clipTriangle t h u = 1-(t-u)/h := by
  have h₁ := div_nonneg (sub_nonneg.mpr hu.2) hh.le
  have h₂ : (t-u)/h ≤ 1 := (div_le_one hh).mpr (by linarith [hu.1,le_max_left (t-h) 0])
  rw [clipTriangle,min_eq_right (by linarith),max_eq_right (by linarith)]

def fineTerm (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ α r b h : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) (t : ℝ)
    (Z : Config d N) (i j : Fin N) :=
  h * tPair K χ ψ r₀ M δ h α r b h (max (t-h) 0) t f a₀ Zf Finset.univ
    (clipTriangle t h) Z i j

lemma fineTerm_sum (A : Finset (Fin N)) (Z : Config d N) :
    orderedField (fineTerm K χ ψ r₀ M δ α r b h f a₀ Zf t) A Z =
      h * Tfine K χ ψ r₀ M δ h α r b h (max (t-h) 0) t f a₀ Zf A Finset.univ
        (clipTriangle t h) Z := by
  rw [Tfine_eq_sum_tPair]
  simp only [Finset.mul_sum,orderedField,fineTerm]

lemma fineTerm_all (hh : 0 < h) (ht : 0 ≤ t) (Z : Config d N) :
    orderedField (fineTerm K χ ψ r₀ M δ α r b h f a₀ Zf t) Finset.univ Z =
      fine K χ ψ r₀ M δ α r b h f a₀ Zf (t,Z) := by
  have ht' : max (t-h) 0 ≤ t := max_le (by linarith) ht
  rw [fineTerm_sum,fine,Tfine,Tfine]
  simp only
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_of_le ht',intervalIntegral.integral_of_le ht']
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun u hu => by rw [clipTriangle_eq hh (Ioc_subset_Icc_self hu)]

theorem fineTerm_meas (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hr₀ : 0 < r₀) (hM : 0 < M) (ht : t ∈ Icc (0:ℝ) T) (hrp : 0 < r) (hb : 0 < b)
    (hh : 0 < h) (i j : Fin N) :
    Measurable (fun Z => fineTerm K χ ψ r₀ M δ α r b h f a₀ Zf t Z i j) := by
  exact measurable_const.mul (measurable_tPair hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM
    ha₀.1 ha₀.2.1 hψ hb δ h α hrp h ht (le_max_right _ _)
    (max_le (by linarith) ht.1) Finset.univ (clipTriangle_meas t h) i j)

theorem fine_deleted_lp {B : ℝ≥0∞}
    (hB : ∀ del : Finset (Fin N), del.card ≤ 2 → ∀ x : Config d N, eLpNorm
      (fun y => Tfine K χ ψ r₀ M δ h α r b h (max (t-h) 0) t f a₀ Zf
        (Finset.univ \ del) Finset.univ (clipTriangle t h) (zdMap del x y)) 2 (densAtN f t N) ≤ B)
    (p : Tag N) (x : Config d N) :
    eLpNorm (fun y => orderedField (fineTerm K χ ψ r₀ M δ α r b h f a₀ Zf t)
      (afterTag p) (zdMap (pairSet p) x y)) 2 (densAtN f t N) ≤ ‖h‖ₑ * B := by
  simp_rw [fineTerm_sum]
  refine le_trans ?_ (mul_le_mul_right (hB (pairSet p) (card_pairSet_le p) x) _)
  rw [← eLpNorm_const_smul]
  exact le_rfl

#print axioms fineTerm_all
#print axioms fine_deleted_lp

end KineticRiesz.Pro.MainC
