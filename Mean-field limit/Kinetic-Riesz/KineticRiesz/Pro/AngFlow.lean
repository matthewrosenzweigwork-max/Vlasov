module

public import KineticRiesz.Pro.AngSlab
public import KineticRiesz.Pro.AngPaths

/-! Uniform derivative bound for the actual cut solution up to any extant time. -/
set_option autoImplicit false

@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneE.C4

open Set MeasureTheory Metric Filter Topology KineticRiesz.Impl.LaneA.LemEst
open scoped ENNReal NNReal
open SingIBP N6Log

variable {d q : ℕ} {s ε M : ℝ}

variable {b T R C c L m P G G₀ a : ℝ} {hq : 2*q ≤ d}

def angGrad (d q : ℕ) (s M C T c L G₀ : ℝ) : ℝ :=
  G₀ * Real.exp (2*T + (angBudget d q s M C T (2 * (L + 1)) c L + 1))

theorem ang_flow (hs0 : 0 ≤ s) (hs : s+1 < d) (hs' : (d : ℝ) < s+2)
    (hγ : s + 2 - (d : ℝ) < 1/2) (hM : ∀ y, ‖fderiv ℝ (sbump d) y‖ ≤ M)
    (hC : 0 ≤ C) (hb : 0 < b) (hbT : b ≤ T)
    (hc : 0 < c) (hL : 0 ≤ L) (hm : 1/2 ≤ m)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hεc : 2 * ε ≤ c/2) (hεs : Real.sqrt ε ≤ c/2)
    (hstrip : StripInput hq P R C)
    (hreg : RegInput d s R (angGrad d q s M C T c L G₀ + L) a)
    (hGε : ε * angGrad d q s M C T c L G₀ ≤ 1)
    {F : Phase d → ℝ} (hF : ContDiff ℝ 1 F) (hF0 : ∀ z, 0 ≤ F z)
    (hP : ∀ z, |F z| ≤ P) (hF1 : ∀ z, ‖fderiv ℝ F z‖ ≤ G₀)
    {f g : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 F 0 b f)
    (hg : IsSmoothRieszSol s 1 (fun z => angCut q hq ε z * F z / m) 0 b g)
    (hinv : ∀ t ∈ Icc 0 b, ∀ α z, g t (phaseRotation q hq α z) = g t z)
    {Φ Ψ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
    (hΨ : IsSmoothCharFlow s 1 g 0 b Ψ)
    (hφR : ∀ t ∈ Icc 0 b, ∀ z, F z ≠ 0 → ‖Φ t z‖ ≤ R)
    (hψR : ∀ t ∈ Icc 0 b, ∀ z, F z ≠ 0 → ‖Ψ t z‖ ≤ R)
    (htr : ∀ t ∈ Icc 0 b, ∀ z, F z ≠ 0 → ∀ k,
      4*c ≤ max ‖pvec hq k (Φ t z).1‖ ‖pvec hq k (Φ t z).2‖)
    (hsl : ∀ t ∈ Icc 0 b,
      (∀ z, ‖fderiv ℝ (f t) z‖ ≤ L) ∧ (∀ x, ‖rieszFieldSmooth s (f t) x‖ ≤ L) ∧
      (∀ x, ‖fderiv ℝ (rieszFieldSmooth s (f t)) x‖ ≤ L))
    (hcmp : ∀ t ∈ Icc 0 b,
        (∀ z, F z ≠ 0 → ‖Ψ t z - Φ t z‖ ≤ c ∧
             ‖rieszFieldSmooth s (g t) (Ψ t z).1 - rieszFieldSmooth s (f t) (Ψ t z).1‖ ≤ 1) ∧
        ∀ z z', Ψ t z = Φ t z' → |F z - F z'| ≤ a) :
    ∀ t ∈ Icc 0 b, ∀ x, ‖fderiv ℝ (rieszFieldSmooth s (g t)) x‖ ≤
      2 * (L + 1 + angCoeff d s M * ε ^ ((d : ℝ) - (s+2)) * C) := by
  have hsr := X5b.lemRange_of hs0 hs
  obtain ⟨Y,Yi,-,-,hYinv,hΦY,-,-,hy⟩ := flow_rep hsr hb hf hΦ
  obtain ⟨Z,Zi,hZc,-,hZinv,hΨZ,-,-,hz,-⟩ := cut_transport hsr hb hg hΨ
  have hZ := char_global_rep hb hΨ hΨZ
  have hZi : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, Z t (Zi t w) = w := fun t _ => (hZinv t).2
  have hΨi : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, Ψ t (Zi t w) = w :=
    fun t ht w => (hΨZ t ht (Zi t w)).trans ((hZinv t).2 w)
  have hΦi : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, Φ t (Yi t w) = w :=
    fun t ht w => (hΦY t ht (Yi t w)).trans ((hYinv t).2 w)
  let U := fun t w => F (Zi t w)
  have hRU (t) (ht : t ∈ Icc 0 b) (w) (hw : U t w ≠ 0) : ‖w‖ ≤ R := by
    simpa only [hΨi t ht w] using hψR t ht (Zi t w) hw
  have hR : ∃ R, ∀ t ∈ Icc (0 : ℝ) b, tsupport (g t) ⊆ closedBall 0 R := by
    refine ⟨R, fun t ht => tsupport_subset_ball (fun w hw => hRU t ht w ?_)⟩
    intro h
    apply hw
    change F (Zi t w) = 0 at h
    rw [hz t ht w,h,mul_zero,mul_zero]
  have hAng := angMom_conserved_of_smoothSol hs0 hs hg hinv hR hΨ
  let V := fun t w => U t w - f t w
  let W := fun t w => (1 - angCut q hq ε w) * U t w
  refine ang_control (F := F) (V := V) (W := W) (f := f) (hq := hq) hs0 hs hs' hγ hM hC hb.le hbT
    (A := 2*(L+1)) (by positivity) hc hL hm hε hε1 hεc hεs hg hZ hZc ?_ ?_

  · intro z hzF t ht
    refine ang_plane_paths (Φ := Φ) hq hZ ?_ (fun u hu => htr u hu z hzF) ?_ ht
    · intro u hu
      rw [← hΨZ u hu]
      exact ((hcmp u hu).1 z hzF).1
    · intro u hu
      rw [← hΨZ u hu]
      have h := norm_sub_norm_le (rieszFieldSmooth s (g u) (Ψ u z).1) (rieszFieldSmooth s (f u) (Ψ u z).1)
      linarith [((hcmp u hu).1 z hzF).2, (hsl u hu).2.1 (Ψ u z).1]
  · intro t ht hprev
    have htf : ContDiff ℝ 1 (f t) := by
      have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) F 0 b f := hf
      exact (LaneD.SpatialDecay.contDiff_slice ht hf'.smooth).of_le (by simp)
    have hU : ContDiff ℝ 1 (U t) := hF.comp (invFlow_contDiff hsr hg hZ hZi ht)
    have hD (w : Phase d) : ‖fderiv ℝ (U t) w‖ ≤ angGrad d q s M C T c L G₀ :=
      ang_inv_slope hsr hg hZ hZi hF hF0 hF1 ht (ht.2.trans hbT) hprev w
    refine ang_slice hε hε1 hstrip hreg htf hU ?_ (hRU t ht) (fun _ => hP _)
      (hsl t ht).1 hD hGε (hsl t ht).2.2 ?_ ?_
    · intro w hw
      rw [hy t ht w] at hw
      simpa only [hΦi t ht w] using hφR t ht (Yi t w) hw
    · intro w
      rw [hy t ht w]
      exact (hcmp t ht).2 (Zi t w) (Yi t w) ((hΨi t ht w).trans (hΦi t ht w).symm)
    · intro w
      have he : angCut q hq ε (Zi t w) = angCut q hq ε w := by
        unfold angCut
        refine Finset.prod_congr rfl (fun k _ => ?_)
        rw [← hAng t ht (Zi t w) k,hΨi t ht]
      rw [hz t ht w,he]

end KineticRiesz.Impl.LaneE.C4
