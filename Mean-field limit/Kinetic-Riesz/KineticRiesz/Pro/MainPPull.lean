module
public import KineticRiesz.Pro.MainPShift
public import KineticRiesz.Pro.MainPConfig

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Exponents
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ α r b h t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

namespace Fine
variable {a : ℝ}

theorem shifted_eq (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) (hf₀ : IsLengthAdmissible w f₀)
    (χ : Pos d → ℝ) (r₀ M δ α h : ℝ) (ha : a ∈ Icc (0:ℝ) T) (ht : t ∈ Icc (0:ℝ) T)
    (hu : u ∈ Icc (0:ℝ) T) (i j : Fin N) (z : Config d N) :
    Xhat K χ r₀ M δ h α f Zf Finset.univ (fun k => flowAt Zf t a (z k)) i j t u =
      shifted K χ r₀ M δ α h f Zf a i j u (t,z) := by
  have hcomp := fun w hwm => cocycle hd hK2 hs hKb hr hw hsol hZ hf₀ ha ht (u := w) hwm
  unfold Xhat shifted
  dsimp only
  rw [Eshift_eq_velJac hd hK2 hs hKb hr hw hsol hZ,hcomp u hu,sub_eq_add_neg]
  refine congrArg (_ + ·) (congrArg Neg.neg (intervalIntegral.integral_congr fun v hv => ?_))
  have hv' := uIcc_subset_Icc hu ht hv
  have hc : (projIcc 0 (T:ℝ) T.2 v : ℝ) = v :=
    congrArg Subtype.val (projIcc_of_mem T.2 hv')
  simp only [velocity,hc,Bfield,hcomp v hv']

theorem source_eq (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) (hf₀ : IsLengthAdmissible w f₀)
    (χ : Pos d → ℝ) (ψ : ℝ → ℝ) (r₀ M δ α r b h : ℝ) (a₀ : Phase d → ℝ)
    (ha : a ∈ Icc (0:ℝ) T) (ht : t ∈ Icc (0:ℝ) T)
    (hu : u ∈ Icc (0:ℝ) T) (i j : Fin N) (z : Config d N) :
    fineG K χ ψ r₀ M δ α r b h f a₀ Zf i j t u (fun k => flowAt Zf t a (z k)) =
      source K χ ψ r₀ M δ α r b h f a₀ Zf a i j u (t,z) := by
  have hc : (projIcc 0 (T:ℝ) T.2 u : ℝ) = u :=
    congrArg Subtype.val (projIcc_of_mem T.2 hu)
  simp only [fineG,source,score,hc,cocycle hd hK2 hs hKb hr hw hsol hZ hf₀ ha ht hu,
    shifted_eq hd hK2 hs hKb hr hw hsol hZ hf₀ χ r₀ M δ α h ha ht hu]

def primitive (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ α r b h : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (a : ℝ) (i j : Fin N)
    (p : ℝ × Config d N) : ℝ :=
  window (fun u => source K χ ψ r₀ M δ α r b h f a₀ Zf a i j u p) h p.1

theorem primitive_eq (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) (hf₀ : IsLengthAdmissible w f₀)
    (χ : Pos d → ℝ) (ψ : ℝ → ℝ) (r₀ M δ α r b : ℝ) (hh : 0 < h) (a₀ : Phase d → ℝ)
    (ha : a ∈ Icc (0:ℝ) T) (ht : t ∈ Icc (0:ℝ) T) (i j : Fin N) (z : Config d N) :
    fineB K χ ψ r₀ M δ α r b h f a₀ Zf i j (t,fun k => flowAt Zf t a (z k)) =
      primitive K χ ψ r₀ M δ α r b h f a₀ Zf a i j (t,z) := by
  have hl : max (t-h) 0 ∈ Icc (0:ℝ) T :=
    ⟨le_max_right _ _,max_le ((sub_le_self _ hh.le).trans ht.2) T.2⟩
  exact intervalIntegral.integral_congr fun u hu => congrArg ((1-(t-u)/h) * ·)
    (source_eq hd hK2 hs hKb hr hw hsol hZ hf₀ χ ψ r₀ M δ α r b h a₀ ha ht (uIcc_subset_Icc hl ht hu) i j z)

#print axioms primitive_eq
end Fine
end KineticRiesz.Pro.MainC
