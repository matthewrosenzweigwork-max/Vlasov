module
public import KineticRiesz.Pro.MainCPath
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The unprojected pair primitive satisfies the material derivative identity
for the accelerated pair field at every differentiability point, including
the endpoint of an initial window. The proof follows the terminal path
back through two windows and differentiates only the time weight. -/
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

noncomputable def B (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (f a : ℝ → Phase d → ℝ) (r b lam h : ℝ) (c : Bool)
    (Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d)
    (p : ℝ × Phase d × Phase d) : ℝ :=
  pairB K χ ψ f a r b lam h (max (p.1-h) 0) p.1 c (Q p.1) p.2

noncomputable def A (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (f a : ℝ → Phase d → ℝ) (r b lam h : ℝ) (c : Bool)
    (Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d)
    (p : ℝ × Phase d × Phase d) : ℝ :=
  pairA K χ ψ f a r b lam h (max (p.1-h) 0) p.1 c (Q p.1) p.2

theorem pairB_along (hN : 2 ≤ N) (hh : 0 < h) (ht : t ∈ Icc (0:ℝ) T)
    (hF : ∀ u ∈ Icc (0:ℝ) T, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R))
    (hG : Continuous (fun z : ℝ × Phase d × Phase d =>
      pairG K χ ψ r b lam c (f (projIcc 0 (T : ℝ) T.2 z.1)) (a z.1) z.2.1 z.2.2))
    (hQ : ∀ v ∈ Icc (0:ℝ) T, IsPairPath K χ f N R (max (v-h) 0) v (Q v))
    {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hP : IsPairPath K χ f N R (max (t-2*h) 0) t P) (z : Phase d × Phase d) :
    HasDerivWithinAt (fun v => B K χ ψ f a r b lam h c Q (v, P z v))
      (pairG K χ ψ r b lam c (f t) (a t) z.1 z.2 - A K χ ψ f a r b lam h c Q (t,z))
      (Icc (max (t-h) 0) t) t := by
  let l := max (t-2*h) 0
  have hlt : l ≤ t := max_le (by linarith) ht.1
  have hl0 : 0 ≤ l := le_max_right _ _
  have hPc : ContinuousOn (P z) (Icc l t) := fun u hu => ((hP z).2 u hu).continuousWithinAt
  let γ := fun u => P z (projIcc l t hlt u)
  have hγ : Continuous γ := hPc.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun u => (projIcc l t hlt u).2
  let g := fun u => pairG K χ ψ r b lam c (f (projIcc 0 (T:ℝ) T.2 u)) (a u) (γ u).1 (γ u).2
  have hg : Continuous g := by
    have hcomp := hG.comp (continuous_id.prodMk hγ)
    exact hcomp
  have hgg (u : ℝ) (hu : u ∈ Icc l t) :
      g u = pairG K χ ψ r b lam c (f u) (a u) (P z u).1 (P z u).2 := by
    have hu' : u ∈ Icc (0:ℝ) T := Icc_subset_Icc hl0 ht.2 hu
    have e : (projIcc 0 (T:ℝ) T.2 u : ℝ) = u := congrArg Subtype.val (projIcc_of_mem T.2 hu')
    have e' : (projIcc l t hlt u : ℝ) = u := congrArg Subtype.val (projIcc_of_mem hlt hu)
    simp only [g, γ, e, e']
  have htv : t ∈ Icc (max (t-h) 0) t := ⟨max_le (by linarith) ht.1, le_rfl⟩
  have hident (v : ℝ) (hv : v ∈ Icc (max (t-h) 0) t) (u : ℝ) (hu : u ∈ uIcc (max (v-h) 0) v) :
      pairG K χ ψ r b lam c (f u) (a u) (Q v (P z v) u).1 (Q v (P z v) u).2 = g u := by
    have hv' : v ∈ Icc (0:ℝ) T := Icc_subset_Icc (le_max_right _ _) ht.2 hv
    rw [uIcc_of_le (max_le (by linarith) hv'.1)] at hu
    have hlv : l ≤ max (v-h) 0 := max_le_max (by linarith [(le_max_left _ _).trans hv.1]) le_rfl
    have hF' : ∀ w ∈ Ioc (max (v-h) 0) v, LipschitzWith L (vlasovForce K (f w)) :=
      fun w hw => hF w ⟨(le_max_right _ _).trans hw.1.le, hw.2.trans hv'.2⟩
    have hpath := path_overlap hF' hKR hN hP (hQ v hv') hlv hv.2 z u hu
    rw [hpath, hgg u (Icc_subset_Icc hlv hv.2 hu)]
  have hB (v : ℝ) (hv : v ∈ Icc (max (t-h) 0) t) :
      B K χ ψ f a r b lam h c Q (v, P z v) = window g h v := by
    unfold B pairB window
    exact intervalIntegral.integral_congr fun u hu => congrArg ((1-(v-u)/h) * ·) (hident v hv u hu)
  have hA : A K χ ψ f a r b lam h c Q (t,z) = h⁻¹ * ∫ u in max (t-h) 0..t, g u := by
    unfold A pairA
    refine congrArg (h⁻¹ * ·) (intervalIntegral.integral_congr fun u hu => ?_)
    simpa only [(hP z).1] using hident t htv u hu
  have hsubset : Icc (max (t-h) 0) t ⊆ Iic t := Icc_subset_Iic_self
  have hd := (window_left hg hh t).mono hsubset
  rw [hgg t ⟨hlt, le_rfl⟩, (hP z).1, ← hA] at hd
  exact hd.congr hB (hB t htv)

#print axioms pairB_along
end KineticRiesz.Pro.MainC
