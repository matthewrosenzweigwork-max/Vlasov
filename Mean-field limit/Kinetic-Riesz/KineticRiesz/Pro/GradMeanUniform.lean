module

public import KineticRiesz.Pro.GradMeanKernel
public import KineticRiesz.Pro.GradMeanWeight

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Pro.GradMean

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemFieldderAux
open scoped ENNReal NNReal InnerProductSpace

variable {d : ℕ} {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

open KineticRiesz.Impl.LaneAG

/-- The two distinct powers of r in lines 2712–2716. -/
def Bounds {G : Type*} [NormedAddCommGroup G] (C r ρ : ℝ) (F : Pos d → G) : Prop :=
  (∀ y, ‖F y‖ ≤ C * r ^ ρ) ∧
  (∀ y y', ‖F y - F y'‖ ≤ C * r ^ (ρ - 1) * ‖y - y'‖)

theorem unshifted_bounds {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T)
    (B : (Pos d →L[ℝ] Pos d) →L[ℝ] E →L[ℝ] G)
    {r ρ A L : ℝ} (hr0 : 0 < r) (hA : 0 ≤ A) (hL : 0 ≤ L)
    {k : Pos d → Pos d →L[ℝ] Pos d} (hk : Continuous k)
    (hsupp : ∀ y, 2 * r < ‖y‖ → k y = 0)
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ y, ‖k y‖ ≤ M)
    (hint : ∫⁻ y, ‖k y‖ₑ ≤ ENNReal.ofReal (A * r ^ (ρ - 1)))
    (hzero : ∫ y, k y = 0)
    (g : Phase d → E) (hg : Continuous g)
    (hi : Integrable (fun z => f u z • g z))
    (hp : ∀ x x' : Pos d, ‖(∫ v, f u (x,v) • g (x,v)) - ∫ v, f u (x',v) • g (x',v)‖ ≤
      L * ‖x - x'‖) :
    Bounds (2 * L * A * ‖B‖) r ρ (fun y =>
      ∫ z : Phase d, B (k (y - (flowAt Zf u t z).1)) (f t z • g (flowAt Zf u t z))) := by
  let : CompleteSpace (Pos d →L[ℝ] Pos d) := FiniteDimensional.complete ℝ _
  obtain ⟨M, -, hM⟩ := hbdd
  have he := unshifted_eq hd hs hK2 hKb hr hw hsol hZ hu ht B hk hM g hg hi
  obtain ⟨h1, h2⟩ := g8_conv_lip_bounds B k hk.aestronglyMeasurable _ _ (by positivity : 0 ≤ 2 * r)
    (by positivity : 0 ≤ A * r ^ (ρ - 1)) hsupp hint hzero (fun x => ∫ v, f u (x,v) • g (x,v)) L hL hp
  constructor
  · intro y
    simp only [he]
    refine (h1 y).trans_eq ?_
    have heq : r ^ ρ = r ^ (ρ - 1) * r := by
      rw [← Real.rpow_add_one hr0.ne', sub_add_cancel]
    rw [heq]
    ring
  · intro y y'
    simp only [he]
    refine (h2 y y').trans ?_
    calc _ = L * A * ‖B‖ * r ^ (ρ - 1) * ‖y - y'‖ := by ring
      _ ≤ _ := by
        rw [show 2 * L * A * ‖B‖ = 2 * (L * A * ‖B‖) by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ L * A * ‖B‖ by positivity]) (by positivity)) (norm_nonneg _)

/-- The uniform unshifted j-endpoint estimates for both score placements and orientations. -/
theorem unshifted_uniform {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {a₀ : Phase d → ℝ} {C₀ : ℝ} {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ)
    (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (ha₀ : IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {e : ℝ} (hαs : 1 + s ≤ alpha d e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 0 < b → ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
    ∀ r ∈ Ioc (0 : ℝ) (1 / 2), ∀ orient : Bool,
      (∀ B : (Pos d →L[ℝ] Pos d) →L[ℝ] ℝ →L[ℝ] G,
        Bounds (C * ‖B‖) r (rho d e) (fun y =>
          ∫ z : Phase d, B (oriented K χ r orient (y - (flowAt Zf u t z).1)) (f t z))) ∧
      (∀ B : (Pos d →L[ℝ] Pos d) →L[ℝ] Pos d →L[ℝ] G,
        Bounds (C * ‖B‖) r (rho d e) (fun y =>
          ∫ z : Phase d, B (oriented K χ r orient (y - (flowAt Zf u t z).1))
            (f t z • regScore ψ b (aAt a₀ Zf u) (f u) (flowAt Zf u t z)))) := by
  obtain ⟨A, hA, hk⟩ := oriented_facts hd hs hK2 hKb hχ hαs
  obtain ⟨L, hL, hp⟩ := marginal_lip hψ hd hs hK2 hKb hr hw hf₀ ha₀ hT hsol hZ
  obtain ⟨Cs, hS⟩ := scorebounds hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hψ
  obtain ⟨Cf, hF⟩ := hsol.weighted
  refine ⟨2 * L * A, by positivity, fun b hb u hu t ht r hr' o => ?_⟩
  obtain ⟨hc, hsupp, hbdd, hint, hz⟩ := hk r hr' o
  have hfu := (hsol.regular u hu).1.continuous
  have hω := integrable_shearWeight hw u
  constructor
  · intro B
    have hfi : Integrable (f u) := by
      refine (hω.const_mul Cf).mono' hfu.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (hsol.nonneg u hu z)]
      exact (hF u hu).1 z
    have h := unshifted_bounds hd hs hK2 hKb hr hw hsol hZ hu ht B hr'.1 hA hL hc hsupp hbdd hint hz
      (fun _ => 1) continuous_const (by simpa [smul_eq_mul] using hfi)
      (by intro x x'; simpa [smul_eq_mul, Real.norm_eq_abs] using (hp b hb u hu x x').1)
    simpa [smul_eq_mul] using h
  · intro B
    have hSu := hS (min b 1) ⟨lt_min hb zero_lt_one, min_le_right _ _⟩ u hu
    simp only at hSu
    obtain ⟨⟨_, hLb⟩, -, -, -, hpb, -⟩ := hSu
    have hg : Continuous (regScore ψ b (aAt a₀ Zf u) (f u)) := by
      rw [score_min hψ ha₀ b u]
      exact hLb.continuous
    refine unshifted_bounds hd hs hK2 hKb hr hw hsol hZ hu ht B hr'.1 hA hL hc hsupp hbdd hint hz
      (regScore ψ b (aAt a₀ Zf u) (f u)) hg ?_ (fun x x' => (hp b hb u hu x x').2)
    refine (hω.const_mul Cs).mono' (hfu.smul hg).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [score_min hψ ha₀ b u]
    exact hpb z

#print axioms unshifted_uniform


/-- Naming the bilinear norm keeps typeclass synthesis independent of the last target. -/
def bilinNorm {F E G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : F →L[ℝ] E →L[ℝ] G) : ℝ := ‖B‖

theorem bilinNorm_apply {F E G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : F →L[ℝ] E →L[ℝ] G) (x : F) : ‖B x‖ ≤ bilinNorm B * ‖x‖ := B.le_opNorm _

theorem bilinNorm_nonneg {F E G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : F →L[ℝ] E →L[ℝ] G) : 0 ≤ bilinNorm B := norm_nonneg B

/-- The scalar testing form of the convolution estimates, for either score placement. -/
theorem pair_bounds {E₁ E₂ F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {C r ρ : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    {X : Phase d → Pos d} {k : Pos d → F} {β : Phase d → E₂}
    (h : ∀ B : F →L[ℝ] E₂ →L[ℝ] ℝ,
      Bounds (C * ‖B‖) r ρ (fun y => ∫ z, B (k (y - X z)) (β z)))
    (Θ : F →L[ℝ] E₂ →L[ℝ] E₁ →L[ℝ] ℝ) (a : E₁) :
    (∀ y, |∫ z, Θ (k (y - X z)) (β z) a| ≤ C * bilinNorm Θ * r ^ ρ * ‖a‖) ∧
    (∀ y y', |(∫ z, Θ (k (y - X z)) (β z) a) - ∫ z, Θ (k (y' - X z)) (β z) a| ≤
      C * bilinNorm Θ * r ^ (ρ - 1) * ‖a‖ * ‖y - y'‖) := by
  have hΘ := bilinNorm_nonneg Θ
  let B : F →L[ℝ] E₂ →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ E₂ (E₁ →L[ℝ] ℝ) ℝ)
      (ContinuousLinearMap.apply ℝ ℝ a)).comp Θ
  have hB : ‖B‖ ≤ bilinNorm Θ * ‖a‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun D =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_))
    calc ‖Θ D v a‖ ≤ ‖Θ D v‖ * ‖a‖ := (Θ D v).le_opNorm _
      _ ≤ bilinNorm Θ * ‖D‖ * ‖v‖ * ‖a‖ :=
        mul_le_mul_of_nonneg_right (((Θ D).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (bilinNorm_apply Θ _) (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
  constructor
  · intro y
    rw [← Real.norm_eq_abs]
    refine ((h B).1 y).trans ?_
    calc _ ≤ C * (bilinNorm Θ * ‖a‖) * r ^ ρ := by gcongr
      _ = _ := by ring
  · intro y y'
    rw [← Real.norm_eq_abs]
    refine ((h B).2 y y').trans ?_
    calc _ ≤ C * (bilinNorm Θ * ‖a‖) * r ^ (ρ - 1) * ‖y - y'‖ := by gcongr
      _ = _ := by ring

#print axioms pair_bounds

end KineticRiesz.Pro.GradMean
