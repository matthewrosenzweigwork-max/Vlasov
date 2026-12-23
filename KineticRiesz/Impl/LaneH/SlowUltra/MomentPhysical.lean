module

public import KineticRiesz.Impl.LaneH.SlowUltra.CompactCancellation
public import KineticRiesz.Impl.LaneH.SlowUltra.MomentFTC
public import KineticRiesz.Impl.LaneH.SlowUltra.TargetInitial
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.SlowUltra

open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneH KineticRiesz.Impl.LaneD
open scoped ContDiff

variable {d : ℕ}

def quadTest (i j : Fin d) (R : ℝ) (x : Pos d) : ℝ :=
  (x i ^ 2 - x j ^ 2) * Real.smoothTransition (2 - ‖x‖ ^ 2 / R ^ 2)

theorem quadTest_smooth (i j : Fin d) (R : ℝ) : ContDiff ℝ ∞ (quadTest i j R) :=
  ((((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).pow 2).sub
    (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).pow 2)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _)))

theorem quadTest_eq {R : ℝ} (hR : 0 < R) {x : Pos d} (hx : ‖x‖ ≤ R) (i j : Fin d) :
    quadTest i j R x = x i ^ 2 - x j ^ 2 := by
  have h : ‖x‖ ^ 2 ≤ R ^ 2 := by gcongr
  have hl : ‖x‖ ^ 2 / R ^ 2 ≤ 1 := (div_le_one (by positivity)).2 h
  unfold quadTest
  rw [Real.smoothTransition.one_of_one_le (by linarith),mul_one]

theorem quadTest_compact (i j : Fin d) {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (quadTest i j R) := by
  refine (isCompact_closedBall (0 : Pos d) (2 * R)).of_isClosed_subset isClosed_closure ?_
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  by_contra hn
  have hlt : 2*R < ‖x‖ := not_le.1 (mem_closedBall_zero_iff.not.1 hn)
  have hle : 2 * R^2 ≤ ‖x‖^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hlt.le) (norm_nonneg x)]
  have hQ : 2 ≤ ‖x‖^2 / R^2 := (le_div_iff₀ (by positivity)).2 hle
  exact hx (by rw [quadTest,Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero])

theorem quadTest_swap (hd : 2 ≤ d) (R : ℝ) (x : Pos d) :
    quadTest ⟨0,by omega⟩ ⟨1,by omega⟩ R (swapFirstTwo hd x) =
      -quadTest ⟨0,by omega⟩ ⟨1,by omega⟩ R x := by
  have hn := (swapFirstTwo_isometry hd).1 x
  unfold quadTest
  rw [hn,swapFirstTwo_zero hd x,swapFirstTwo_one hd x]
  ring

/-- The initial kinetic anisotropy, with the exact force contribution,
produces a strictly positive compact position test after a fixed time. -/
theorem kinetic_moment_test {s B : ℝ} (hs : 0 < s) (hsd : s < d) (hB : 0 < B)
    {g : Phase d → ℝ} (hgc : Continuous g) (hK : HasCompactSupport g)
    {F : ℝ → Phase d → ℝ} (hF : IsSmoothRieszSol s 1 g 0 B F)
    (i j : Fin d)
    (ha : ∫ z, (z.1 i ^ 2 - z.1 j ^ 2) * g z = 0)
    (hv : ∫ z, (2*(z.1 i*z.2 i) - 2*(z.1 j*z.2 j)) * g z = 0)
    (hc : 0 < ∫ z, (2*(z.2 i ^ 2 + z.1 i * rieszFieldSmooth s g z.1 i) -
      2*(z.2 j ^ 2 + z.1 j * rieszFieldSmooth s g z.1 j)) * g z) :
    ∃ T ∈ Ioo (0 : ℝ) B, ∃ R : ℝ, 0 < R ∧ 0 < ∫ z, quadTest i j R z.1 * F T z := by
  have hs' : (0 < s ∧ s < (d : ℝ)) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs,hsd⟩
  obtain ⟨Φ,hΦ⟩ := G4b.exists_smoothCharFlow hs' hF le_rfl hB.le
  obtain ⟨Y,-,hYc,-,-,-,hΦY,-⟩ := charFlow_eq_flow_mp hs' hB le_rfl hB.le hF hΦ
  let p := projIcc (0 : ℝ) B hB.le
  let E : ℝ → Pos d → Pos d := fun t x => rieszFieldSmooth s (F (p t)) x
  have hEc : Continuous (fun z : ℝ × Pos d => E z.1 z.2) := by
    have h := TimeCont.continuous_iteratedFDeriv_rieszFieldSmooth_projIcc hs' hB hF.smooth hF.decay 0
    have he := (continuous_eval_const (fun _ : Fin 0 => (0 : Pos d))).comp h
    refine he.congr (fun z => ?_)
    rw [Function.comp_apply,iteratedFDeriv_zero_apply]
  have hEeq : ∀ t ∈ Icc (0 : ℝ) B, E t = rieszFieldSmooth s (F t) := by
    intro t ht
    funext x
    simp only [E,p,projIcc_of_mem hB.le ht]
  let X (k : Fin d) (t : ℝ) (z : Phase d) : ℝ := (Y t z).1 k
  let V (k : Fin d) (t : ℝ) (z : Phase d) : ℝ := (Y t z).2 k
  let W (k : Fin d) (t : ℝ) (z : Phase d) : ℝ := E t ((Y t z).1) k
  have hX (k : Fin d) : Continuous (Function.uncurry (X k)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hYc.fst
  have hV (k : Fin d) : Continuous (Function.uncurry (V k)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hYc.snd
  have hW (k : Fin d) : Continuous (Function.uncurry (W k)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (hEc.comp (continuous_fst.prodMk hYc.fst))
  have hDer (z : Phase d) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) B) (k : Fin d) :
      HasDerivWithinAt (fun v => X k v z) (V k t z) (Ioi t) t ∧
      HasDerivWithinAt (fun v => V k v z) (W k t z) (Ioi t) t := by
    have ht' : t ∈ Icc (0 : ℝ) B := ⟨ht.1.le,ht.2.le⟩
    have hN : Icc (0 : ℝ) B ∈ nhds t := Icc_mem_nhds ht.1 ht.2
    have hEq : (fun u => Y u z) =ᶠ[nhds t] (fun u => Φ u z) := by
      filter_upwards [hN] with u hu
      exact (hΦY u hu z).symm
    have hy := ((hΦ.2 z t ht').hasDerivAt hN).congr_of_eventuallyEq hEq
    let π := EuclideanSpace.proj (𝕜 := ℝ) k
    have h1 := (π.comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))).hasFDerivAt.comp_hasDerivAt t hy
    have h2 := (π.comp (ContinuousLinearMap.snd ℝ (Pos d) (Pos d))).hasFDerivAt.comp_hasDerivAt t hy
    have hh : Φ t z = Y t z := hΦY t ht' z
    refine ⟨?_,?_⟩
    · change HasDerivAt (fun v => X k v z) ((Φ t z).2 k) t at h1
      rw [hh] at h1
      exact h1.hasDerivWithinAt
    · change HasDerivAt (fun v => V k v z)
        (((1 : ℝ) • rieszFieldSmooth s (F t) (Φ t z).1 + 0 : Pos d) k) t at h2
      rw [hh,one_smul,add_zero,← hEeq t ht'] at h2
      exact h2.hasDerivWithinAt
  let A (t : ℝ) (z : Phase d) := X i t z ^ 2 - X j t z ^ 2
  let A₁ (t : ℝ) (z : Phase d) := 2*(X i t z*V i t z)-2*(X j t z*V j t z)
  let A₂ (t : ℝ) (z : Phase d) :=
    2*(V i t z ^ 2 + X i t z * W i t z) - 2*(V j t z ^ 2 + X j t z * W j t z)
  have hAc : Continuous (Function.uncurry A) := ((hX i).pow 2).sub ((hX j).pow 2)
  have hA₁c : Continuous (Function.uncurry A₁) :=
    (continuous_const.mul ((hX i).mul (hV i))).sub (continuous_const.mul ((hX j).mul (hV j)))
  have hA₂c : Continuous (Function.uncurry A₂) :=
    (continuous_const.mul (((hV i).pow 2).add ((hX i).mul (hW i)))).sub
      (continuous_const.mul (((hV j).pow 2).add ((hX j).mul (hW j))))
  have hDa : ∀ z t, t ∈ Ioo (0 : ℝ) B → HasDerivWithinAt (fun u => A u z) (A₁ t z) (Ioi t) t := by
    intro z t ht
    have h := ((hDer z t ht i).1.pow 2).sub ((hDer z t ht j).1.pow 2)
    convert h using 1
    simp only [A₁]; ring
  have hDb : ∀ z t, t ∈ Ioo (0 : ℝ) B → HasDerivWithinAt (fun u => A₁ u z) (A₂ t z) (Ioi t) t := by
    intro z t ht
    have h := (((hDer z t ht i).1.mul (hDer z t ht i).2).const_mul 2).sub
      (((hDer z t ht j).1.mul (hDer z t ht j).2).const_mul 2)
    convert h using 1
    simp only [A₂]; ring
  have y₀ : ∀ z, Y 0 z = z := fun z => (hΦY 0 ⟨le_rfl,hB.le⟩ z).symm.trans (hΦ.1 z)
  have hE₀ : E 0 = rieszFieldSmooth s g := by rw [hEeq 0 ⟨le_rfl,hB.le⟩,hF.initial]
  have ha' : ∫ z, A 0 z * g z = 0 := by simpa [A,X,y₀] using ha
  have hv' : ∫ z, A₁ 0 z * g z = 0 := by simpa [A₁,X,V,y₀] using hv
  have hc' : 0 < ∫ z, A₂ 0 z * g z := by simpa [A₂,X,V,W,hE₀,y₀] using hc
  obtain ⟨T,hT,hpos⟩ := mean_compact_positive hB hgc hK hAc hA₁c hA₂c hDa hDb ha' hv' hc'
  have ht : T ∈ Icc (0 : ℝ) B := ⟨hT.1.le,hT.2.le⟩
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hYc.fst.continuousOn
  let R := max 1 M
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨T,hT,R,hR,?_⟩
  rw [integral_sol_comp_flow hs hsd hB hF hΦ ht (fun z => quadTest i j R z.1)]
  have hEq : (∫ z, quadTest i j R (Φ T z).1 * g z) = ∫ z, A T z * g z := by
    refine integral_congr_ae (ae_of_all _ (fun z => ?_))
    by_cases hz : z ∈ tsupport g
    · have h := (hM (T,z) ⟨ht,hz⟩).trans (le_max_right 1 M)
      change quadTest i j R (Φ T z).1 * g z = A T z * g z
      rw [hΦY T ht z,quadTest_eq hR h]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  rw [hEq]
  exact hpos

end KineticRiesz.Impl.LaneH.SlowUltra
