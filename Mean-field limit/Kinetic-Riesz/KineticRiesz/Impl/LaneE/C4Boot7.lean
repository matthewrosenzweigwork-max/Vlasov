module

public import KineticRiesz.Impl.LaneE.C4Boot1
public import KineticRiesz.Impl.LaneH.RemStab.FieldTime
public import KineticRiesz.Impl.LaneD.SpatialDecay
public import Mathlib.Topology.UnitInterval

/-!
# th:main approximation chain, C4.2 node H2.boot B4 input: time continuity of the field gap (Q4 condition C1)

`supN F = ⨆ x, ‖F x‖` (least sup bound for bounded `F`). `field_time_unif`: for a family `G t` of `C¹` phase functions supported
in a fixed ball, jointly continuous with jointly continuous first derivative on `[a,b] × univ`, the fields `E[G t]` and their
derivatives are uniformly-in-`x` continuous in `t` (uniform continuity on `[a,b] × closedBall R`, then C4FieldPhase on
`G t - G t'`). `sol_field_time_unif`: the same for a smooth solution with support in a fixed ball (joint continuity of `D G`
from LaneH.RemStab.continuousOn_iteratedFDeriv_of_bdd). `continuous_supN_proj`: then `t ↦ supN (H (projIcc t))` is continuous.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open MeasureTheory Set Metric

section SupN

variable {X V : Type*} [NormedAddCommGroup V]

/-- The sup norm `⨆ x, ‖F x‖` (meaningful for bounded `F`). -/
noncomputable def supN (F : X → V) : ℝ := ⨆ x, ‖F x‖

theorem le_supN {F : X → V} {B : ℝ} (hB : ∀ x, ‖F x‖ ≤ B) (x : X) : ‖F x‖ ≤ supN F :=
  le_ciSup (f := fun x => ‖F x‖) ⟨B, by rintro _ ⟨y, rfl⟩; exact hB y⟩ x

theorem supN_le [Nonempty X] {F : X → V} {B : ℝ} (hB : ∀ x, ‖F x‖ ≤ B) : supN F ≤ B :=
  ciSup_le hB

theorem supN_nonneg (F : X → V) : 0 ≤ supN F :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem abs_supN_sub_le [Nonempty X] {F G : X → V} {BF BG ε : ℝ} (hF : ∀ x, ‖F x‖ ≤ BF)
    (hG : ∀ x, ‖G x‖ ≤ BG) (hε : ∀ x, ‖F x - G x‖ ≤ ε) : |supN F - supN G| ≤ ε := by
  have h1 : supN F ≤ supN G + ε := supN_le fun x => by
    have := norm_sub_norm_le (F x) (G x)
    linarith [le_supN hG x, hε x]
  have h2 : supN G ≤ supN F + ε := supN_le fun x => by
    have := norm_sub_norm_le (G x) (F x)
    rw [norm_sub_rev] at this
    linarith [le_supN hF x, hε x]
  rw [abs_le]; constructor <;> linarith

/-- Continuity of `t ↦ supN (H (projIcc a b t))` from uniform-in-`x` continuity of `H` on `[a,b]`. -/
theorem continuous_supN_proj [Nonempty X] {a b : ℝ} (hab : a ≤ b) {H : ℝ → X → V}
    (hbd : ∀ t ∈ Icc a b, ∃ B, ∀ x, ‖H t x‖ ≤ B)
    (hu : ∀ ε > 0, ∃ η > 0, ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, dist t t' < η → ∀ x, ‖H t x - H t' x‖ ≤ ε) :
    Continuous (fun t => supN (H (projIcc a b hab t))) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  obtain ⟨η, hη, h⟩ := hu (ε / 2) (by positivity)
  refine ⟨η, hη, fun t' ht' => ?_⟩
  have hp : dist (projIcc a b hab t' : ℝ) (projIcc a b hab t) < η := by
    rw [Real.dist_eq]
    exact (Set.abs_projIcc_sub_projIcc hab).trans_lt (by rwa [← Real.dist_eq])
  obtain ⟨B1, hB1⟩ := hbd _ (projIcc a b hab t').2
  obtain ⟨B2, hB2⟩ := hbd _ (projIcc a b hab t).2
  rw [Real.dist_eq]
  exact (abs_supN_sub_le hB1 hB2 (h _ (projIcc a b hab t').2 _ (projIcc a b hab t).2 hp)).trans_lt
    (by linarith)

end SupN

variable {d : ℕ}

theorem norm_fderiv_sub_le_iter {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f g : E → F} (z : E) :
    ‖fderiv ℝ f z - fderiv ℝ g z‖ ≤ ‖iteratedFDeriv ℝ 1 f z - iteratedFDeriv ℝ 1 g z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have hv : (fderiv ℝ f z - fderiv ℝ g z) v =
      (iteratedFDeriv ℝ 1 f z - iteratedFDeriv ℝ 1 g z) (fun _ => v) := by
    simp
  rw [hv]
  refine ((iteratedFDeriv ℝ 1 f z - iteratedFDeriv ℝ 1 g z).le_opNorm _).trans_eq ?_
  simp

/-- Uniform-in-`x` time continuity of the field and its derivative for a jointly `C¹` family supported in a fixed ball. -/
theorem field_time_unif {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {a b R : ℝ} {G : ℝ → Phase d → ℝ}
    (hc : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ univ))
    (hDc : ContinuousOn (fun p : ℝ × Phase d => iteratedFDeriv ℝ 1 (G p.1) p.2) (Icc a b ×ˢ univ))
    (hG1 : ∀ t ∈ Icc a b, ContDiff ℝ 1 (G t))
    (hR : ∀ t ∈ Icc a b, ∀ z, G t z ≠ 0 → ‖z‖ ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, dist t t' < η → ∀ x,
      ‖rieszFieldSmooth s (G t) x - rieszFieldSmooth s (G t') x‖ ≤ ε ∧
      ‖fderiv ℝ (rieszFieldSmooth s (G t)) x - fderiv ℝ (rieszFieldSmooth s (G t')) x‖ ≤ ε := by
  set C := fieldC1Const d s R with hCdef
  have hC : 0 ≤ C := by
    simp only [hCdef, fieldC1Const]
    have := LaneA.nearConst_nonneg (d := d) hsd
    positivity
  set ε' := ε / (C + 1) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hCε : C * ε' ≤ ε := by
    rw [hε', mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have hK : IsCompact (Icc a b ×ˢ closedBall (0 : Phase d) R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨η₁, hη₁, h1⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous (hc.mono (prod_mono subset_rfl (subset_univ _)))) ε' hε'0
  obtain ⟨η₂, hη₂, h2⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous (hDc.mono (prod_mono subset_rfl (subset_univ _)))) ε' hε'0
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun t ht t' ht' htt x => ?_⟩
  have hzero : ∀ τ ∈ Icc a b, ∀ z : Phase d, R < ‖z‖ → G τ z = 0 ∧ fderiv ℝ (G τ) z = 0 := by
    intro τ hτ z hz
    have hev : G τ =ᶠ[nhds z] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
      by_contra hne
      exact absurd (hR τ hτ w hne) (not_le.2 hw)
    refine ⟨hev.eq_of_nhds, ?_⟩
    rw [hev.fderiv_eq]
    exact fderiv_const_apply _
  have hpt : ∀ z : Phase d, |G t z - G t' z| ≤ ε' ∧ ‖fderiv ℝ (G t) z - fderiv ℝ (G t') z‖ ≤ ε' := by
    intro z
    by_cases hz : ‖z‖ ≤ R
    · have hm : ∀ τ ∈ Icc a b, ((τ, z) : ℝ × Phase d) ∈ Icc a b ×ˢ closedBall (0 : Phase d) R :=
        fun τ hτ => ⟨hτ, mem_closedBall_zero_iff.2 hz⟩
      have hd : dist ((t, z) : ℝ × Phase d) (t', z) < min η₁ η₂ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact htt
      constructor
      · have := h1 _ (hm t ht) _ (hm t' ht') (hd.trans_le (min_le_left _ _))
        rw [Real.dist_eq] at this
        exact this.le
      · have := h2 _ (hm t ht) _ (hm t' ht') (hd.trans_le (min_le_right _ _))
        rw [dist_eq_norm] at this
        exact (norm_fderiv_sub_le_iter z).trans this.le
    · have hz' := not_le.1 hz
      obtain ⟨a1, a2⟩ := hzero t ht z hz'
      obtain ⟨b1, b2⟩ := hzero t' ht' z hz'
      simp [a1, a2, b1, b2, hε'0.le]
  have hok : ∀ τ ∈ Icc a b, FieldOK (G τ) := by
    intro τ hτ
    have hcs : HasCompactSupport (G τ) :=
      HasCompactSupport.intro (isCompact_closedBall (0 : Phase d) R) fun z hz => by
        by_contra hne
        exact hz (mem_closedBall_zero_iff.2 (hR τ hτ z hne))
    obtain ⟨M, hM⟩ := (hG1 τ hτ).continuous.bounded_above_of_compact_support hcs
    obtain ⟨Gd, hGd⟩ := ((hG1 τ hτ).continuous_fderiv one_ne_zero).bounded_above_of_compact_support
      (hcs.fderiv (𝕜 := ℝ))
    exact fieldOK_of_c1 (hG1 τ hτ) (hR τ hτ) hGd (fun z => by simpa [Real.norm_eq_abs] using hM z)
  have hlin := field_lin2 hs0 hsd (hok t ht) (hok t' ht') 1 (-1)
  set h : Phase d → ℝ := fun z => 1 * G t z + (-1) * G t' z with hh
  have hhe : ∀ z, h z = G t z - G t' z := fun z => by simp only [hh]; ring
  have hhc : ContDiff ℝ 1 h := (contDiff_const.mul (hG1 t ht)).add (contDiff_const.mul (hG1 t' ht'))
  have hhR : ∀ z, h z ≠ 0 → ‖z‖ ≤ R := fun z hz => by
    by_contra hlt
    obtain ⟨a1, -⟩ := hzero t ht z (not_le.1 hlt)
    obtain ⟨b1, -⟩ := hzero t' ht' z (not_le.1 hlt)
    exact hz (by rw [hhe, a1, b1, sub_zero])
  have hfd : ∀ z, fderiv ℝ h z = fderiv ℝ (G t) z - fderiv ℝ (G t') z := fun z => by
    have e : h = fun z => G t z - G t' z := funext hhe
    rw [e]
    exact (((hG1 t ht).differentiable one_ne_zero z).hasFDerivAt.sub
      ((hG1 t' ht').differentiable one_ne_zero z).hasFDerivAt).fderiv
  have hb := field_c1_of_phase hs0 hsd hhc hhR (G := ε') (M := ε') (fun z => by rw [hfd]; exact (hpt z).2)
    (fun z => by rw [hhe]; exact (hpt z).1) x
  have hE : ∀ y, rieszFieldSmooth s h y = rieszFieldSmooth s (G t) y - rieszFieldSmooth s (G t') y := fun y => by
    rw [hlin]
    simp [sub_eq_add_neg]
  have hEf : rieszFieldSmooth s h = fun y => rieszFieldSmooth s (G t) y - rieszFieldSmooth s (G t') y := funext hE
  have hd1 := ((hok t ht).contDiff_field hs0 hsd).differentiable one_ne_zero x
  have hd2 := ((hok t' ht').contDiff_field hs0 hsd).differentiable one_ne_zero x
  refine ⟨?_, ?_⟩
  · rw [← hE]; exact hb.1.trans hCε
  · have hD : fderiv ℝ (fun y => rieszFieldSmooth s (G t) y - rieszFieldSmooth s (G t') y) x =
        fderiv ℝ (rieszFieldSmooth s (G t)) x - fderiv ℝ (rieszFieldSmooth s (G t')) x :=
      (hd1.hasFDerivAt.sub hd2.hasFDerivAt).fderiv
    rw [← hD, ← hEf]; exact hb.2.trans hCε

/-- `field_time_unif` for a smooth solution on `[0,b]` supported in a fixed ball. -/
theorem sol_field_time_unif {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {f₀ : Phase d → ℝ} {b R : ℝ}
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    (hR : ∀ t ∈ Icc (0 : ℝ) b, ∀ z, f t z ≠ 0 → ‖z‖ ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ t ∈ Icc (0 : ℝ) b, ∀ t' ∈ Icc (0 : ℝ) b, dist t t' < η → ∀ x,
      ‖rieszFieldSmooth s (f t) x - rieszFieldSmooth s (f t') x‖ ≤ ε ∧
      ‖fderiv ℝ (rieszFieldSmooth s (f t)) x - fderiv ℝ (rieszFieldSmooth s (f t')) x‖ ≤ ε := by
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  have hsm : ∀ t ∈ Icc (0 : ℝ) b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f t) := fun t ht =>
    LaneD.SpatialDecay.contDiff_slice ht hf'.smooth
  have hcont : ContinuousOn (Function.uncurry f) (Icc 0 b ×ˢ univ) := hf'.smooth.continuousOn
  have hbd : ∀ j : ℕ, ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) b, ∀ z, ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C := fun j => by
    obtain ⟨C, hC⟩ := hf'.decay j 0
    exact ⟨C, fun t ht z => by simpa using hC t ht z j le_rfl⟩
  exact field_time_unif hs0 hsd hcont (LaneH.RemStab.continuousOn_iteratedFDeriv_of_bdd hsm hcont hbd 1)
    (fun t ht => (hsm t ht).of_le (by simp)) hR hε

end KineticRiesz.Impl.LaneE.C4
