module

public import KineticRiesz.Impl.LaneC.LemFieldderFlow

/-!
# lem:fieldder: the flow Jacobian is Lipschitz in the initial phase

Consumer: lem:fieldder conjunct 1 for `k = i` in the third range. There `E_i^{ij}(u)` contains
`∂_v X_{u,w}(z_i(w))`, which is Lipschitz in `v_i`, so Rademacher applies. The majorant step uses the
same estimate (first derivatives of the matrix in the endpoint, l.2203-2205).

For a `C¹` field whose derivative `D` is `C`-Lipschitz in the state, Gronwall on the linearized
equation `Φ_z(t) = 1 + ∫_0^t D(u_z) Φ_z` gives a Lipschitz bound on `z ↦ Φ_z(t)`. Both time
directions of the Holtsmark flow follow by reparametrisation, and hence so does the two-time flow `Z`.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Interval

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.Holtsmark

section Generic

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  [FiniteDimensional ℝ B] [CompleteSpace B] {H : ℝ → B → B} {D : ℝ → B → B →L[ℝ] B} {L : ℝ}

/-- Forward flows: `‖Φ_z(t) - Φ_{z'}(t)‖ ≤ C T e^{3LT} ‖z - z'‖`. -/
theorem jac_lip_forward (hF : IsC1FieldM H D L) {C : ℝ} (hC : 0 ≤ C)
    (hDL : ∀ s y y', ‖D s y - D s y'‖ ≤ C * ‖y - y'‖) {T : ℝ} (hT : 0 ≤ T) {u : B → ℝ → B}
    (hu : ∀ z, ContinuousOn (u z) (Icc 0 T) ∧
      ∀ t ∈ Icc (0 : ℝ) T, u z t = z + ∫ s in (0 : ℝ)..t, H s (u z s)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ z z', ‖fderiv ℝ (fun z => u z t) z - fderiv ℝ (fun z => u z t) z'‖ ≤
      C * T * Real.exp (L * T) * Real.exp (L * T) * Real.exp (L * T) * ‖z - z'‖ := by
  have hL := hF.L_nonneg
  obtain ⟨Φ, hΦ, hΦt⟩ := hF.flow_c1 hT hu
  intro t ht z z'
  have hE : ∀ s ∈ Icc (0 : ℝ) T, Real.exp (L * s) ≤ Real.exp (L * T) := fun s hs =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hL)
  -- flow Lipschitz
  have hlip : ∀ s ∈ Icc (0 : ℝ) T, ‖u z s - u z' s‖ ≤ Real.exp (L * T) * ‖z - z'‖ := by
    intro s hs
    obtain ⟨hd, -, -, hb⟩ := hΦt s hs
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fun z => u z s)
      (f' := fun x => Φ x s) (s := univ) (fun x _ => (hd x).hasFDerivWithinAt)
      (fun x _ => (hb x).trans (hE s hs)) convex_univ (mem_univ z') (mem_univ z)
  set A₀ : ℝ := C * Real.exp (L * T) * Real.exp (L * T) * ‖z - z'‖ with hA₀
  have hA₀0 : 0 ≤ A₀ := by positivity
  set φ : ℝ → ℝ := fun s => ‖Φ z s - Φ z' s‖ with hφ
  have hφc : Continuous φ := ((hΦ z).1.sub (hΦ z').1).norm
  have hgron : ∀ τ ∈ Icc (0 : ℝ) T, φ τ ≤ A₀ * T + L * ∫ s in (0 : ℝ)..τ, φ s := by
    intro τ hτ
    have hsub : uIcc (0 : ℝ) τ ⊆ Icc 0 T := by
      rw [uIcc_of_le hτ.1]; exact Icc_subset_Icc_right hτ.2
    have hi1 := hF.intvl_comp_on hT (hu z).1 (hΦ z).1 hτ
    have hi2 := hF.intvl_comp_on hT (hu z').1 (hΦ z').1 hτ
    have e : Φ z τ - Φ z' τ = ∫ s in (0 : ℝ)..τ,
        ((D s (u z s)).comp (Φ z s) - (D s (u z' s)).comp (Φ z' s)) := by
      rw [(hΦ z).2 τ hτ, (hΦ z').2 τ hτ, intervalIntegral.integral_sub hi1 hi2]; abel
    have hpt : ∀ s ∈ Ι (0 : ℝ) τ, ‖(D s (u z s)).comp (Φ z s) - (D s (u z' s)).comp (Φ z' s)‖ ≤
        L * φ s + A₀ := by
      intro s hs
      have hs' : s ∈ Icc (0 : ℝ) T := hsub (uIoc_subset_uIcc hs)
      have e2 : (D s (u z s)).comp (Φ z s) - (D s (u z' s)).comp (Φ z' s) =
          (D s (u z s)).comp (Φ z s - Φ z' s) + (D s (u z s) - D s (u z' s)).comp (Φ z' s) := by
        rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]; abel
      rw [e2]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (hF.bound _ _) (norm_nonneg _))
      · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        have h1 := hDL s (u z s) (u z' s)
        have h2 := ((hΦt s hs').2.2.2 z').trans (hE s hs')
        have h3 := hlip s hs'
        calc ‖D s (u z s) - D s (u z' s)‖ * ‖Φ z' s‖
            ≤ (C * (Real.exp (L * T) * ‖z - z'‖)) * Real.exp (L * T) :=
              mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left h3 hC)) h2 (norm_nonneg _)
                (by positivity)
          _ = A₀ := by rw [hA₀]; ring
    have hint : ‖∫ s in (0 : ℝ)..τ, ((D s (u z s)).comp (Φ z s) - (D s (u z' s)).comp (Φ z' s))‖ ≤
        ∫ s in (0 : ℝ)..τ, (L * φ s + A₀) :=
      intervalIntegral.norm_integral_le_of_norm_le hτ.1 (Eventually.of_forall fun s hs =>
        hpt s (by rw [uIoc_of_le hτ.1]; exact hs))
        ((hφc.intervalIntegrable 0 τ).const_mul L |>.add intervalIntegrable_const)
    rw [intervalIntegral.integral_add ((hφc.intervalIntegrable 0 τ).const_mul L)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
    have : τ * A₀ ≤ A₀ * T := by nlinarith [hτ.2]
    simp only [hφ]
    rw [e]
    linarith
  have hg := gronwall_integral hL hφc.continuousOn hgron t ht
  have hfd : ∀ y, fderiv ℝ (fun z => u z t) y = Φ y t := fun y => ((hΦt t ht).1 y).fderiv
  rw [hfd, hfd]
  calc ‖Φ z t - Φ z' t‖ ≤ A₀ * T * Real.exp (L * t) := hg
    _ ≤ A₀ * T * Real.exp (L * T) :=
        mul_le_mul_of_nonneg_left (hE t ht) (by positivity)
    _ = C * T * Real.exp (L * T) * Real.exp (L * T) * Real.exp (L * T) * ‖z - z'‖ := by
        rw [hA₀]; ring

/-- Two-sided Holtsmark flows: `z ↦ D Y s t z` is Lipschitz, uniformly in `s, t ∈ [0,T]`. -/
theorem jac_lip_twoSided (hF : IsC1FieldM H D L) {C : ℝ} (hC : 0 ≤ C)
    (hDL : ∀ s y y', ‖D s y - D s y'‖ ≤ C * ‖y - y'‖) {T : ℝ} {Y : ℝ → ℝ → B → B}
    (hY : IsFlowOf H T Y) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) (z z' : B) :
    ‖fderiv ℝ (Y s t) z - fderiv ℝ (Y s t) z'‖ ≤
      C * T * Real.exp (L * T) * Real.exp (L * T) * Real.exp (L * T) * ‖z - z'‖ := by
  have hL := hF.L_nonneg
  -- reparametrised forward flow in the direction `σ`
  have key : ∀ (σ Tσ : ℝ), (σ = 1 ∨ σ = -1) → 0 ≤ Tσ → Tσ ≤ T →
      (∀ τ ∈ Icc (0 : ℝ) Tσ, s + σ * τ ∈ Icc (0 : ℝ) T) → ∀ τ ∈ Icc (0 : ℝ) Tσ,
      ‖fderiv ℝ (Y s (s + σ * τ)) z - fderiv ℝ (Y s (s + σ * τ)) z'‖ ≤
        C * T * Real.exp (L * T) * Real.exp (L * T) * Real.exp (L * T) * ‖z - z'‖ := by
    intro σ Tσ hσ hTσ hTσT hr τ hτ
    have hσ' : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> simp
    have hR := hF.reparam s σ hσ
    have hu : ∀ z, ContinuousOn (fun τ => Y s (s + σ * τ) z) (Icc 0 Tσ) ∧
        ∀ τ ∈ Icc (0 : ℝ) Tσ, Y s (s + σ * τ) z =
          z + ∫ ρ in (0 : ℝ)..τ, σ • H (s + σ * ρ) (Y s (s + σ * ρ) z) := by
      intro z
      obtain ⟨h1, h2⟩ := hF.reparam_solution (y := fun t => Y s t z) (c := z) (s := s) (a := s)
        (σ := σ) (Tσ := Tσ) (hY s hs z).1 hs hs (hY s hs z).2 hr
      refine ⟨h1, fun τ hτ => ?_⟩
      have := h2 τ hτ
      rwa [hY.self_eq hs z] at this
    have hDL' : ∀ r y y', ‖σ • D (s + σ * r) y - σ • D (s + σ * r) y'‖ ≤ C * ‖y - y'‖ := by
      intro r y y'
      rw [← smul_sub, norm_smul, hσ', one_mul]; exact hDL _ _ _
    have h := jac_lip_forward hR hC hDL' hTσ hu τ hτ z z'
    have hmono : C * Tσ * Real.exp (L * Tσ) * Real.exp (L * Tσ) * Real.exp (L * Tσ) * ‖z - z'‖ ≤
        C * T * Real.exp (L * T) * Real.exp (L * T) * Real.exp (L * T) * ‖z - z'‖ := by
      have he : Real.exp (L * Tσ) ≤ Real.exp (L * T) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hTσT hL)
      have hn := norm_nonneg (z - z')
      have hp := Real.exp_pos (L * Tσ)
      have hT0 : 0 ≤ T := hTσ.trans hTσT
      gcongr
    exact h.trans hmono
  rcases le_total s t with hst | hst
  · have h := key 1 (T - s) (Or.inl rfl) (by linarith [hs.2]) (by linarith [hs.1])
      (fun τ hτ => ⟨by linarith [hs.1, hτ.1], by linarith [hτ.2]⟩) (t - s)
      ⟨by linarith, by linarith [ht.2]⟩
    simpa using h
  · have h := key (-1) s (Or.inr rfl) hs.1 hs.2
      (fun τ hτ => ⟨by linarith [hτ.2], by linarith [hs.2, hτ.1]⟩) (s - t)
      ⟨by linarith, by linarith [ht.1]⟩
    simpa using h

end Generic

variable {d : ℕ}

/-- The two-time flow: `z ↦ D Z_{a,b} z` is Lipschitz, uniformly in the times. -/
theorem flowAt_jac_lip (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ a b z z', ‖fderiv ℝ (flowAt Z a b) z - fderiv ℝ (flowAt Z a b) z'‖ ≤
      Λ * ‖z - z'‖ := by
  obtain ⟨C, H, D, Y, hIs, hY, hZY, -, -, hDL⟩ := zf_holtsmark hd hK2 hs hKb hr hw hsol hZ
  refine ⟨(C : ℝ) * T * Real.exp ((1 + C) * T) * Real.exp ((1 + C) * T) *
    Real.exp ((1 + C) * T), by positivity, fun a b z z' => ?_⟩
  have hfa : flowAt Z a b = Y (projIcc 0 (T : ℝ) T.2 b) (projIcc 0 (T : ℝ) T.2 a) :=
    funext fun z => by simp only [flowAt, hZY]
  rw [hfa]
  exact jac_lip_twoSided hIs C.2 hDL hY (projIcc 0 (T : ℝ) T.2 b).2 (projIcc 0 (T : ℝ) T.2 a).2 z z'

end KineticRiesz.Impl.LaneC.LemFieldderAux
