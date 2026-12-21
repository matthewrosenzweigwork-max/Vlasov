module
public import KineticRiesz.Pro.MainPMaterial
public import KineticRiesz.Pro.MainPScore
public import KineticRiesz.Impl.LaneC.ShiftsEDVal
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
open KineticRiesz.Impl.LaneC.ShiftsAux

def push (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ α h : ℝ)
    (f : ℝ → Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (i j : Fin N) (t u : ℝ) (z : Config d N) : Pos d :=
  ∑ k, vDeriv (scaled K χ r₀ M δ α h f Zf i j t u) z k (DeltaK K (f t) z k)

def dev (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ α h : ℝ)
    (f : ℝ → Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (i j : Fin N) (t : ℝ) (z : Config d N) : Pos d :=
  DeltaK K (f t) z i - Bfield K χ r₀ M δ h α f Zf Finset.univ z i j t t

def diff (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ α h : ℝ)
    (f : ℝ → Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (i j : Fin N) (t u : ℝ) (z : Config d N) : Pos d :=
  hitDiff K χ r₀ M δ h α f Zf Finset.univ (Sum.inr (Sum.inr ())) z i j t u

def charge (K : Pos d → Pos d) (χ : Pos d → ℝ)
    (r₀ M δ α r b h : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (i j : Fin N) (t u : ℝ) (l m : ℕ) (z : Config d N) : ℝ :=
  (if ‖diff K χ r₀ M δ α h f Zf i j t u z‖ ≤ 2*r then 1 else 0) *
    (aAt a₀ Zf t (z i)+b)⁻¹ ^ l * (aAt a₀ Zf t (z j)+b)⁻¹ ^ m

def combo (K : Pos d → Pos d) (χ : Pos d → ℝ)
    (r₀ M δ α r b h : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (i j : Fin N) (t u Cq : ℝ) (l m : ℕ) (z : Config d N) : ℝ :=
  let W := charge K χ r₀ M δ α r b h f a₀ Zf i j t u l m z
  Cq * (W * ‖dev K χ r₀ M δ α h f Zf i j t z‖) + W * ‖push K χ r₀ M δ α h f Zf i j t u z‖

def pointBound (K : Pos d → Pos d) (χ : Pos d → ℝ)
    (r₀ M δ α r b h : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (i j : Fin N) (t u C Cq : ℝ) (z : Config d N) : ℝ :=
  C * (r ^ (-α) * (charge K χ r₀ M δ α r b h f a₀ Zf i j t u 2 0 z * ‖DeltaK K (f t) z i‖) +
    (r ^ (-(α+1)) * (t-u)) *
      (combo K χ r₀ M δ α r b h f a₀ Zf i j t u Cq 1 0 z +
       combo K χ r₀ M δ α r b h f a₀ Zf j i t u Cq 0 1 z))

def changeX (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ α h : ℝ)
    (f : ℝ → Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (i j : Fin N) (t u : ℝ) (z : Config d N) :=
  velJacAt Zf u t (z i) (dev K χ r₀ M δ α h f Zf i j t z) +
    (t-u) • push K χ r₀ M δ α h f Zf i j t u z

theorem err_eq (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) (hf₀ : IsLengthAdmissible w f₀)
    (χ : Pos d → ℝ) (ψ : ℝ → ℝ) (r₀ M δ α r b h : ℝ) (a₀ : Phase d → ℝ)
    (ht : t ∈ Icc (0:ℝ) T) (hu : u ∈ Icc (0:ℝ) T) (i j : Fin N) (z : Config d N) :
    err K χ ψ r₀ M δ α r b h f a₀ Zf i j t u z =
      inner ℝ (st ψ b a₀ f Zf i t u z)
        (fderiv ℝ (Kr K χ r) (diff K χ r₀ M δ α h f Zf i j t u z)
          (changeX K χ r₀ M δ α h f Zf i j t u z - changeX K χ r₀ M δ α h f Zf j i t u z)) +
      inner ℝ (fderiv ℝ (st ψ b a₀ f Zf i t u) z (stepV (DeltaK K (f t) z)))
        (Kr K χ r (diff K χ r₀ M δ α h f Zf i j t u z)) := by
  have hproj : (projIcc 0 (T:ℝ) T.2 t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem T.2 ht)
  have he (i j : Fin N) :
      forceDir K χ r₀ M δ α h f Zf i j t u z (DeltaK K (f t) z) -
        velocity K χ r₀ M δ α h f Zf t i j u t z =
      changeX K χ r₀ M δ α h f Zf i j t u z := by
    simp only [forceDir,velocity,hproj,flowAt_self hZ,changeX,dev,push,map_sub]
    abel
  simp only [err,timeTerm,spaceTerm,st,diff,hitDiff,
    same_shift hd hK2 hs hKb hr hw hsol hZ hf₀ χ r₀ M δ α h ht hu]
  rw [← add_assoc,← inner_add_right,← map_add,← he,← he]
  congr 3
  abel

#print axioms err_eq
end Fine
end KineticRiesz.Pro.MainC
