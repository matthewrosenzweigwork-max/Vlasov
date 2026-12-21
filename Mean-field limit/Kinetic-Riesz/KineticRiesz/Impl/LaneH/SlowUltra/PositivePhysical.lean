module
public import KineticRiesz.Impl.LaneH.SlowUltra.MomentPhysical
public import KineticRiesz.Impl.LaneH.SlowUltra.SchwartzMoment
public import KineticRiesz.Impl.LaneH.SlowUltra.TargetFlowBound
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneH KineticRiesz.Impl.LaneD
open scoped ContDiff ENNReal
variable {d : ℕ}

theorem abs_times_le_sq {L a b : ℝ} (hL : 0 ≤ L) (ha : |a| ≤ L) (hb : |b| ≤ L) :
    |a*b| ≤ L^2 := by
  rw [abs_mul,pow_two]
  exact mul_le_mul ha hb (abs_nonneg _) hL

theorem quad_delta_abs {L a b : ℝ} (hL : 0 ≤ L) (ha : |a| ≤ L) (hb : |b| ≤ L) :
    |a^2-b^2| ≤ 8*L^2 := by
  have h₁ := abs_times_le_sq hL ha ha
  have h₂ := abs_times_le_sq hL hb hb
  rw [← pow_two] at h₁ h₂
  linarith [abs_sub (a^2) (b^2),sq_nonneg L]

theorem mixed_delta_abs {L a b c d₀ : ℝ} (hL : 0 ≤ L) (ha : |a| ≤ L) (hb : |b| ≤ L)
    (hc : |c| ≤ L) (hd : |d₀| ≤ L) : |2*(a*b)-2*(c*d₀)| ≤ 8*L^2 := by
  have h := abs_sub (2*(a*b)) (2*(c*d₀))
  simp only [abs_mul (2:ℝ),abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)] at h
  linarith [abs_times_le_sq hL ha hb,abs_times_le_sq hL hc hd, sq_nonneg L]

theorem second_delta_abs {L a b c d₀ e f : ℝ} (hL : 0 ≤ L) (ha : |a| ≤ L) (hb : |b| ≤ L)
    (hc : |c| ≤ L) (hd : |d₀| ≤ L) (he : |e| ≤ L) (hf : |f| ≤ L) :
    |2*(a^2+b*c)-2*(d₀^2+e*f)| ≤ 8*L^2 := by
  have h := abs_sub (2*(a^2+b*c)) (2*(d₀^2+e*f))
  simp only [abs_mul (2:ℝ),abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)] at h
  have h₁ := abs_times_le_sq hL ha ha
  have h₂ := abs_times_le_sq hL hd hd
  rw [← pow_two] at h₁ h₂
  linarith [abs_add_le (a^2) (b*c),abs_add_le (d₀^2) (e*f),
    abs_times_le_sq hL hb hc,abs_times_le_sq hL he hf]

/-- Positive second variation of the actual position marginal, followed by
a compact radial cutoff at a fixed observation time. -/
theorem kinetic_moment_schwartz_test {s B : ℝ} (hs : 0 < s) (hsd : s < d) (hB : 0 < B)
    {g : Phase d → ℝ} (hS : ∃ G : SchwartzMap (Phase d) ℝ, ⇑G = g)
    {F : ℝ → Phase d → ℝ} (hF : IsSmoothRieszSol s 1 g 0 B F)
    (i j : Fin d)
    (ha : ∫ z, (z.1 i ^ 2 - z.1 j ^ 2) * g z = 0)
    (hv : ∫ z, (2*(z.1 i*z.2 i) - 2*(z.1 j*z.2 j)) * g z = 0)
    (hc : 0 < ∫ z, (2*(z.2 i ^ 2 + z.1 i * rieszFieldSmooth s g z.1 i) -
      2*(z.2 j ^ 2 + z.1 j * rieszFieldSmooth s g z.1 j)) * g z) :
    ∃ T ∈ Ioo (0 : ℝ) B, ∃ R : ℝ, 0 < R ∧ 0 < ∫ z, quadTest i j R z.1 * F T z := by
  obtain ⟨G,hG⟩ := hS
  have hgc : Continuous g := by rw [← hG]; exact G.continuous
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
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
  obtain ⟨C,hC,hCflow⟩ := smooth_flow_affine hs hsd hB hF hΦ
  let b : Phase d → ℝ := fun z => (16*C^2)*(1+‖z‖^2)*‖g z‖
  have hb : Integrable b := by
    dsimp [b]
    rw [← hG]
    exact schwartz_quadratic_dom G (16*C^2)
  have hbm : Measurable b := (continuous_const.mul (continuous_const.add (continuous_norm.pow 2))).mul hgc.norm |>.measurable
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hDel (t : ℝ) (ht : t ∈ Icc (0:ℝ) B) (z : Phase d) :
      |A t z| ≤ (16*C^2)*(1+‖z‖^2) ∧ |A₁ t z| ≤ (16*C^2)*(1+‖z‖^2) ∧
        |A₂ t z| ≤ (16*C^2)*(1+‖z‖^2) := by
    obtain ⟨hx,hv,hw⟩ := hCflow t ht z
    rw [hΦY t ht] at hx hv hw
    let L := C*(1+‖z‖)
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have hXb (k : Fin d) : |X k t z| ≤ L := (PiLp.norm_apply_le _ k).trans hx
    have hVb (k : Fin d) : |V k t z| ≤ L := (PiLp.norm_apply_le _ k).trans hv
    have hWb (k : Fin d) : |W k t z| ≤ L := by
      change ‖(E t (Y t z).1).ofLp k‖ ≤ L
      apply (PiLp.norm_apply_le (E t (Y t z).1) k).trans
      rw [show E t = rieszFieldSmooth s (F t) from hEeq t ht]
      exact hw.trans (by dsimp [L]; nlinarith [mul_nonneg hC0 (norm_nonneg z)])
    have h8 : 8*L^2 ≤ (16*C^2)*(1+‖z‖^2) := by
      have h := mul_le_mul_of_nonneg_left
        (show (1+‖z‖)^2 ≤ 2*(1+‖z‖^2) by nlinarith [sq_nonneg (‖z‖-1)])
        (show 0 ≤ 8*C^2 by positivity)
      dsimp [L]
      ring_nf at h ⊢
      exact h
    exact ⟨(quad_delta_abs hL (hXb i) (hXb j)).trans h8,
      (mixed_delta_abs hL (hXb i) (hVb i) (hXb j) (hVb j)).trans h8,
      (second_delta_abs hL (hVb i) (hXb i) (hWb i) (hVb j) (hXb j) (hWb j)).trans h8⟩
  have hAb (t : ℝ) (ht : t ∈ Icc (0:ℝ) B) (z : Phase d) : ‖A t z*g z‖ ≤ b z := by
    rw [norm_mul,Real.norm_eq_abs (A t z)]
    exact mul_le_mul_of_nonneg_right (hDel t ht z).1 (norm_nonneg _)
  have hA1b (t : ℝ) (ht : t ∈ Icc (0:ℝ) B) (z : Phase d) : ‖A₁ t z*g z‖ ≤ b z := by
    rw [norm_mul,Real.norm_eq_abs (A₁ t z)]
    exact mul_le_mul_of_nonneg_right (hDel t ht z).2.1 (norm_nonneg _)
  have hA2b (t : ℝ) (ht : t ∈ Icc (0:ℝ) B) (z : Phase d) : ‖A₂ t z*g z‖ ≤ b z := by
    rw [norm_mul,Real.norm_eq_abs (A₂ t z)]
    exact mul_le_mul_of_nonneg_right (hDel t ht z).2.2 (norm_nonneg _)
  obtain ⟨T,hT,hpos⟩ := mean_dominated_positive hB hgc hb hbm hAc hA₁c hA₂c hAb hA1b hA2b hDa hDb ha' hv' hc'
  have ht : T ∈ Icc (0 : ℝ) B := ⟨hT.1.le,hT.2.le⟩
  let R := fun n : ℕ => (n:ℝ)+1
  have hR (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  let Q := fun n z => quadTest i j (R n) (Y T z).1 * g z
  have hQm (n : ℕ) : AEStronglyMeasurable (Q n) volume :=
    (((quadTest_smooth i j _).continuous.comp
      (hYc.fst.comp (continuous_const.prodMk continuous_id))).mul hgc).aestronglyMeasurable
  have hQb (n : ℕ) : ∀ᵐ z ∂volume, ‖Q n z‖ ≤ b z := ae_of_all _ fun z => by
    let u := Real.smoothTransition (2 - ‖(Y T z).1‖^2/(R n)^2)
    change ‖A T z*u*g z‖ ≤ _
    rw [mul_comm (A T z) u,mul_assoc,norm_mul,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans (hAb T ht z)
  have hQlim (z : Phase d) : Tendsto (fun n => Q n z) atTop (𝓝 (A T z*g z)) := by
    have he : ∀ᶠ n : ℕ in atTop, ‖(Y T z).1‖ ≤ R n := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖(Y T z).1‖] with n hn
      dsimp [R]; linarith
    refine tendsto_const_nhds.congr' (he.mono fun n hn => ?_)
    change A T z*g z = quadTest i j (R n) (Y T z).1*g z
    rw [quadTest_eq (hR n) hn]
  have hlim := tendsto_integral_of_dominated_convergence b hQm hb hQb (ae_of_all _ hQlim)
  obtain ⟨n,hn⟩ := (hlim.eventually (eventually_gt_nhds hpos)).exists
  refine ⟨T,hT,R n,hR n,?_⟩
  rw [integral_sol_comp_flow hs hsd hB hF hΦ ht (fun z => quadTest i j (R n) z.1)]
  simp_rw [hΦY T ht]
  exact hn


end KineticRiesz.Impl.LaneH.SlowUltra
