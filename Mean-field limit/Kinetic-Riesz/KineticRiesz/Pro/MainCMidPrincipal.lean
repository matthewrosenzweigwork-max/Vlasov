module
public import KineticRiesz.Pro.MainCMidTerms
public import KineticRiesz.Impl.LaneC.PropGradientMeas

/-! The principal terms of the derivative use both orientations of Qgrad.
This identity retains the deletion set, original denominator and shift source
normalization. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneC.LemPairAux Fine
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneE.Criterion
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {r₀ M δ H α t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

variable {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ} {r b h : ℝ}
namespace Mid

open KineticRiesz.Impl.LaneC.PropGradientAux

def joint (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H α r b : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ)
    {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (I : Finset (Fin N)) (ξ : ℝ → ℝ) (z : Config d N) (t ζ : ℝ)
    (D : Fin N → Fin N → ℝ → Pos d) (i j : Fin N) (u : ℝ) : ℝ :=
  let X := fun i j => Xtilde K χ r₀ M δ H α f Zf I z i j ζ t u
  ξ u * inner ℝ (midScore ψ b t f a₀ Zf (z i) u)
    (fderiv ℝ (Kr K χ r) (X i j - X j i) (D i j u - D j i u))

theorem joint_eq (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) (hH : 0 < H) (α : ℝ)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hrpos : 0 < r) (hb : b ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) T) (hh : 0 < h)
    (ζ : ℝ) (I : Finset (Fin N))
    {ξ : ℝ → ℝ} (hξ : Measurable ξ) (hξ1 : ∀ u, |ξ u| ≤ 1)
    {P : ℝ → Phase d → Pos d →L[ℝ] Pos d} (hP : StronglyMeasurable (Function.uncurry P))
    (hP1 : ∀ u z, ‖P u z‖ ≤ 1) (A : Bool) (z : Config d N) :
    let l := max (t-h) 0
    let D := fun (i j : Fin N) (u : ℝ) => P u (z i) (Afield K χ r₀ M δ H α f Zf I z i j t A)
    let F := joint K χ ψ r₀ M δ H α r b f a₀ Zf I ξ z t ζ D
    let Q := Qgrad K χ ψ r₀ M δ H α r b h l t ζ f a₀ Zf I ξ P A
    (∀ i j, IntervalIntegrable (F i j) volume l t) ∧
      h * pairAggr I (fun i j => ∫ u in l..t, F i j u) = Q true true z - Q false false z := by
  intro l D F Q
  let G (o : Bool) (i j : Fin N) := qIntegrand K χ ψ r₀ M δ H α r b t ζ f a₀ Zf I ξ P o o z i j
    (Afield K χ r₀ M δ H α f Zf I z i j t A)
  have hg (o i j) : IntervalIntegrable (G o i j) volume l t :=
    qIntegrand_intervalIntegrable hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM
      ha₀ hT hψ hb.1 δ hH α hrpos ζ ht (le_max_right _ _) (max_le (sub_le_self _ hh.le) ht.1)
      I hξ hξ1 hP hP1 o o z i j _
  have he (i j) : F i j = fun u => G true i j u - G false j i u := by
    funext u
    simp only [F,joint,midScore,D,G,qIntegrand,map_sub,inner_sub_right,mul_sub]
    <;> rfl
  refine ⟨fun i j => by rw [he]; exact (hg true i j).sub (hg false j i), ?_⟩
  have hQ (o) : Q o o z = h * pairAggr I (fun i j => ∫ u in l..t, G o i j u) := by
    unfold Q
    rw [Qgrad_eq_sum_qIntegrand,div_eq_mul_inv,mul_assoc]
    rfl
  rw [hQ,hQ,← mul_sub,← pairAggr_swap I (fun i j => ∫ u in l..t, G false i j u),← pairAggr_sub]
  congr 2
  funext i j
  rw [he,intervalIntegral.integral_sub (hg true i j) (hg false j i)]

#print axioms joint_eq
end Mid
end KineticRiesz.Pro.MainC
