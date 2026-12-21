module
public import KineticRiesz.Pro.MainCAlong
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Selection of the short pair characteristics and transport of the
raw primitive for the weighted solution and score of thm:main. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b lam R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

theorem pairFamily_exists (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hχ : IsRadialCutoff χ) (hN : 2 ≤ N)
    (hR : 0 < R) (hR1 : R ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1 / 2) :
    ∃ Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d,
      ∀ v ∈ Icc (0:ℝ) T, IsPairPath K χ f N R (max (v-h) 0) v (Q v) := by
  classical
  have hP (v : ℝ) : ∃ P, v ∈ Icc (0:ℝ) T → IsPairPath K χ f N R (max (v-h) 0) v P := by
    by_cases hv : v ∈ Icc (0:ℝ) T
    · obtain ⟨P, hp, -⟩ := pairPath_existsUnique hd hs hK2 hKb hr hw hsol hχ hN hR hR1
        (le_max_right (v-h) 0) (max_le (by linarith) hv.1) hv.2 (by linarith [le_max_left (v-h) 0])
      exact ⟨P, fun _ => hp⟩
    · exact ⟨0, fun h => (hv h).elim⟩
  exact Classical.axiomOfChoice hP

theorem tangent_identity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l t : ℝ} {γ : ℝ → E} {U : ℝ × E → ℝ} {z v : E} {a : ℝ}
    (hlt : l < t) (he : γ t = z)
    (hdiff : DifferentiableAt ℝ U (t,z))
    (hder : HasDerivWithinAt γ v (Icc l t) t)
    (halong : HasDerivWithinAt (fun u => U (u, γ u)) a (Icc l t) t) :
    fderiv ℝ U (t,z) (1,v) = a := by
  have hp : HasDerivWithinAt (fun u => (u, γ u)) (1,v) (Icc l t) t :=
    HasDerivWithinAt.prodMk (hasDerivWithinAt_id t _) hder
  have hbase : (fun u => (u, γ u)) t = (t,z) := by simp [he]
  have hd' := hdiff.hasFDerivAt
  rw [← hbase] at hd'
  have hc := hd'.comp_hasDerivWithinAt t hp
  have hu := uniqueDiffOn_Icc hlt t ⟨hlt.le, le_rfl⟩
  simpa only [hbase] using (hc.derivWithin hu).symm.trans (halong.derivWithin hu)

theorem pairB_material (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hr₀ : 0 < r) (hb : 0 < b)
    (hN : 2 ≤ N) (hR : 0 < R) (hR1 : R ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1 / 4)
    (hQ : ∀ v ∈ Icc (0:ℝ) T, IsPairPath K χ f N R (max (v-h) 0) v (Q v))
    (ht : t ∈ Ioc (0:ℝ) T) (z : Phase d × Phase d)
    (hdiff : DifferentiableAt ℝ (B K χ ψ f (aAt a₀ Z) r b lam h c Q) (t,z)) :
    fderiv ℝ (B K χ ψ f (aAt a₀ Z) r b lam h c Q) (t,z)
      (1, KineticRiesz.Impl.LaneC.LemPairAux.pairField K χ f N R t z) =
      pairG K χ ψ r b lam c (f t) (aAt a₀ Z t) z.1 z.2 -
        A K χ ψ f (aAt a₀ Z) r b lam h c Q (t,z) := by
  obtain ⟨L, _, hL, _⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (s_lt_of_eqRange hr) hw hsol
  obtain ⟨_, _, hKR⟩ := lipschitz_KR hd hs hK2 hKb hχ
  have hG := pairG_continuous_joint hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr₀ hb lam c
  have hlt : max (t-2*h) 0 ≤ t := max_le (by linarith) ht.1.le
  obtain ⟨P,hP,_⟩ := pairPath_existsUnique hd hs hK2 hKb hr hw hsol hχ hN hR hR1
    (le_max_right _ _) hlt ht.2 (by linarith [le_max_left (t-2*h) 0])
  have halong := pairB_along hN hh (Ioc_subset_Icc_self ht) hL (hKR R hR hR1) hG hQ hP z
  have hsub : Icc (max (t-h) 0) t ⊆ Icc (max (t-2*h) 0) t :=
    Icc_subset_Icc (max_le_max (by linarith) le_rfl) le_rfl
  have hder := (isPairPath_hasDeriv_pairField hP z t ⟨hlt, le_rfl⟩).mono hsub
  rw [(hP z).1] at hder
  have hlt' : max (t-h) 0 < t := max_lt (by linarith) ht.1
  exact tangent_identity hlt' (hP z).1 hdiff hder halong

#print axioms pairFamily_exists
#print axioms pairB_material
end KineticRiesz.Pro.MainC
