module

public import KineticRiesz.Impl.LaneC.LemFieldderJacLip

/-!
# lem:fieldder / sec:shifts S4: quantitative first and second variation (Lipschitz form)

Consumers: lem:fieldder majorant (first derivatives of the matrix `∂_v X_{u,w}` in the endpoint are
`O(H)`, l.2203-2205), and lane B's S4 (eq:ED, l.1986-1992). We prove the bounds
`‖∂_v X_{u,w}‖ ≤ C|w-u|`, `‖∂_v X_{u,w}(z) - ∂_v X_{u,w}(z')‖ ≤ C|w-u|²‖z-z'‖` and the
velocity-block analogues `‖∂_v V_{u,w}‖ ≤ C`, `‖∂_v V_{u,w}(z) - ∂_v V_{u,w}(z')‖ ≤ C|w-u|‖z-z'‖`.
PRD-33: the source bounds `∇²F`; here the force derivative is only Lipschitz, which gives the same
estimates in Lipschitz form.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Interval

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.Holtsmark

variable {d : ℕ}

/-- The `(·, v)`-column block `p ∘ A ∘ inr` of a phase-space matrix, as a linear map in `A`. -/
@[expose] noncomputable def blkL (p : Phase d →L[ℝ] Pos d) :
    (Phase d →L[ℝ] Phase d) →L[ℝ] (Pos d →L[ℝ] Pos d) :=
  (ContinuousLinearMap.compL ℝ (Pos d) (Phase d) (Pos d) p).comp
    ((ContinuousLinearMap.compL ℝ (Pos d) (Phase d) (Phase d)).flip
      (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)))

theorem blkL_apply (p : Phase d →L[ℝ] Pos d) (A : Phase d →L[ℝ] Phase d) :
    blkL p A = p.comp (A.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) := rfl

theorem norm_blkL_le {p : Phase d →L[ℝ] Pos d} (hp : ‖p‖ ≤ 1) (A : Phase d →L[ℝ] Phase d) :
    ‖blkL p A‖ ≤ ‖A‖ := by
  rw [blkL_apply]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans ?_
  rw [one_mul]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inr_le_one _ _ _)
    (norm_nonneg _)).trans ?_
  rw [mul_one]

theorem norm_fst_le_one : ‖ContinuousLinearMap.fst ℝ (Pos d) (Pos d)‖ ≤ 1 :=
  ContinuousLinearMap.norm_fst_le _ _ _

theorem norm_snd_le_one : ‖ContinuousLinearMap.snd ℝ (Pos d) (Pos d)‖ ≤ 1 :=
  ContinuousLinearMap.norm_snd_le _ _ _

theorem blkL_fst_id :
    blkL (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) (ContinuousLinearMap.id ℝ (Phase d)) = 0 := by
  ext x : 1
  simp [blkL_apply]

section Generic

variable {H : ℝ → Phase d → Phase d} {D : ℝ → Phase d → Phase d →L[ℝ] Phase d} {L : ℝ}

/-- Forward flows of a field whose position row is `β • v` (`fst ∘ D = β • snd`): quantitative
bounds on the velocity column of the Jacobian. -/
theorem velblock_forward (hF : IsC1FieldM H D L) {C : ℝ} (hC : 0 ≤ C)
    (hDL : ∀ s y y', ‖D s y - D s y'‖ ≤ C * ‖y - y'‖) {T : ℝ} (hT : 0 ≤ T) {u : Phase d → ℝ → Phase d}
    (hu : ∀ z, ContinuousOn (u z) (Icc 0 T) ∧
      ∀ t ∈ Icc (0 : ℝ) T, u z t = z + ∫ s in (0 : ℝ)..t, H s (u z s))
    {β : ℝ} (hβ : ‖β‖ ≤ 1)
    (hblk : ∀ s ∈ Icc (0 : ℝ) T, ∀ y, (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp (D s y) =
      β • ContinuousLinearMap.snd ℝ (Pos d) (Pos d)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ z z',
      ‖blkL (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) (fderiv ℝ (fun z => u z t) z)‖ ≤
        t * Real.exp (L * T) ∧
      ‖blkL (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) (fderiv ℝ (fun z => u z t) z) -
          blkL (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) (fderiv ℝ (fun z => u z t) z')‖ ≤
        C * Real.exp (L * T) * Real.exp (L * T) * Real.exp (L * T) * t ^ 2 * ‖z - z'‖ ∧
      ‖fderiv ℝ (fun z => u z t) z - fderiv ℝ (fun z => u z t) z'‖ ≤
        C * Real.exp (L * T) * Real.exp (L * T) * Real.exp (L * T) * t * ‖z - z'‖ := by
  have hL := hF.L_nonneg
  have : CompleteSpace (Phase d →L[ℝ] Phase d) := FiniteDimensional.complete ℝ _
  have : CompleteSpace (Pos d →L[ℝ] Pos d) := FiniteDimensional.complete ℝ _
  obtain ⟨Φ, hΦ, hΦt⟩ := hF.flow_c1 hT hu
  set fs := ContinuousLinearMap.fst ℝ (Pos d) (Pos d) with hfs
  set sn := ContinuousLinearMap.snd ℝ (Pos d) (Pos d) with hsn
  set E := Real.exp (L * T) with hE
  have hEs : ∀ s ∈ Icc (0 : ℝ) T, Real.exp (L * s) ≤ E := fun s hs =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hL)
  have hfd : ∀ s ∈ Icc (0 : ℝ) T, ∀ y, fderiv ℝ (fun z => u z s) y = Φ y s := fun s hs y =>
    ((hΦt s hs).1 y).fderiv
  -- the full Jacobian is Lipschitz with constant `O(s)`
  have hJ : ∀ s ∈ Icc (0 : ℝ) T, ∀ z z', ‖Φ z s - Φ z' s‖ ≤ C * E * E * E * s * ‖z - z'‖ := by
    intro s hs z z'
    have hus : ∀ z, ContinuousOn (u z) (Icc 0 s) ∧
        ∀ t ∈ Icc (0 : ℝ) s, u z t = z + ∫ r in (0 : ℝ)..t, H r (u z r) := fun z =>
      ⟨(hu z).1.mono (Icc_subset_Icc_right hs.2), fun t ht => (hu z).2 t ⟨ht.1, ht.2.trans hs.2⟩⟩
    have h := jac_lip_forward hF hC hDL hs.1 hus s ⟨hs.1, le_rfl⟩ z z'
    rw [hfd s hs, hfd s hs] at h
    refine h.trans ?_
    have he := hEs s hs
    have hp := Real.exp_pos (L * s)
    have hn := norm_nonneg (z - z')
    have hs0 := hs.1
    calc C * s * Real.exp (L * s) * Real.exp (L * s) * Real.exp (L * s) * ‖z - z'‖
        ≤ C * s * E * E * E * ‖z - z'‖ := by gcongr
      _ = C * E * E * E * s * ‖z - z'‖ := by ring
  -- integral representation of the position row
  have hrep : ∀ t ∈ Icc (0 : ℝ) T, ∀ z,
      blkL fs (Φ z t) = β • ∫ s in (0 : ℝ)..t, blkL sn (Φ z s) := by
    intro t ht z
    have hi := hF.intvl_comp_on hT (hu z).1 (hΦ z).1 ht
    rw [(hΦ z).2 t ht, map_add, blkL_fst_id, zero_add,
      ← ContinuousLinearMap.intervalIntegral_comp_comm _ hi, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs' : s ∈ Icc (0 : ℝ) T := by
      rw [uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩
    simp only [blkL_apply, ContinuousLinearMap.comp_assoc]
    rw [← ContinuousLinearMap.comp_assoc fs (D s (u z s)), hblk s hs' (u z s),
      ContinuousLinearMap.smul_comp]
  have hcont : ∀ z, Continuous fun s => blkL sn (Φ z s) := fun z => (blkL sn).continuous.comp (hΦ z).1
  intro t ht z z'
  have hsub : ∀ s ∈ Ι (0 : ℝ) t, s ∈ Icc (0 : ℝ) T := fun s hs => by
    rw [uIoc_of_le ht.1] at hs; exact ⟨hs.1.le, hs.2.trans ht.2⟩
  have hst : ∀ s ∈ Ι (0 : ℝ) t, s ≤ t := fun s hs => by
    rw [uIoc_of_le ht.1] at hs; exact hs.2
  rw [hfd t ht, hfd t ht]
  refine ⟨?_, ?_, hJ t ht z z'⟩
  · rw [hrep t ht z, norm_smul]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := E)
      (f := fun s => blkL sn (Φ z s)) (a := 0) (b := t) fun s hs =>
        (norm_blkL_le norm_snd_le_one _).trans (((hΦt s (hsub s hs)).2.2.2 z).trans (hEs s (hsub s hs)))
    rw [sub_zero, abs_of_nonneg ht.1] at h
    calc ‖β‖ * ‖∫ s in (0 : ℝ)..t, blkL sn (Φ z s)‖ ≤ 1 * (E * t) :=
          mul_le_mul hβ h (norm_nonneg _) zero_le_one
      _ = t * E := by ring
  · rw [hrep t ht z, hrep t ht z', show ∀ a b : Pos d →L[ℝ] Pos d, β • a - β • b = β • (a - b)
      from fun a b => (smul_sub β a b).symm,
      ← intervalIntegral.integral_sub ((hcont z).intervalIntegrable _ _)
        ((hcont z').intervalIntegrable _ _), norm_smul]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C * E * E * E * t * ‖z - z'‖)
      (f := fun s => blkL sn (Φ z s) - blkL sn (Φ z' s)) (a := 0) (b := t) fun s hs => by
        rw [← map_sub]
        refine (norm_blkL_le norm_snd_le_one _).trans ((hJ s (hsub s hs) z z').trans ?_)
        have := hst s hs
        have hn := norm_nonneg (z - z')
        have hE0 : 0 ≤ E := (Real.exp_pos _).le
        gcongr
    rw [sub_zero, abs_of_nonneg ht.1] at h
    calc ‖β‖ * ‖∫ s in (0 : ℝ)..t, (blkL sn (Φ z s) - blkL sn (Φ z' s))‖
        ≤ 1 * (C * E * E * E * t * ‖z - z'‖ * t) := mul_le_mul hβ h (norm_nonneg _) zero_le_one
      _ = C * E * E * E * t ^ 2 * ‖z - z'‖ := by ring

/-- Two-sided flows of a field with position row `v` on `[0,T]`: quantitative bounds on the
velocity column of `D Y s t`, with `τ = |t - s|`. -/
theorem velblock_twoSided (hF : IsC1FieldM H D L) {C : ℝ} (hC : 0 ≤ C)
    (hDL : ∀ s y y', ‖D s y - D s y'‖ ≤ C * ‖y - y'‖) {T : ℝ} {Y : ℝ → ℝ → Phase d → Phase d}
    (hY : IsFlowOf H T Y) (hH1 : ∀ r ∈ Icc (0 : ℝ) T, ∀ p, (H r p).1 = p.2) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) (z z' : Phase d) :
    ‖blkL (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) (fderiv ℝ (Y s t) z)‖ ≤
        |t - s| * Real.exp (L * T) ∧
      ‖blkL (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) (fderiv ℝ (Y s t) z) -
          blkL (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) (fderiv ℝ (Y s t) z')‖ ≤
        C * Real.exp (L * T) * Real.exp (L * T) * Real.exp (L * T) * (t - s) ^ 2 * ‖z - z'‖ ∧
      ‖fderiv ℝ (Y s t) z - fderiv ℝ (Y s t) z'‖ ≤
        C * Real.exp (L * T) * Real.exp (L * T) * Real.exp (L * T) * |t - s| * ‖z - z'‖ := by
  have hL := hF.L_nonneg
  set fs := ContinuousLinearMap.fst ℝ (Pos d) (Pos d) with hfs
  set sn := ContinuousLinearMap.snd ℝ (Pos d) (Pos d) with hsn
  have hblk0 : ∀ r ∈ Icc (0 : ℝ) T, ∀ y, fs.comp (D r y) = sn := by
    intro r hr y
    have h1 : HasFDerivAt (fun p => (H r p).1) (fs.comp (D r y)) y :=
      fs.hasFDerivAt.comp y (hF.hasDeriv r y)
    have he : (fun p => (H r p).1) = fun p : Phase d => sn p := funext fun p => hH1 r hr p
    rw [he] at h1
    exact h1.unique sn.hasFDerivAt
  have key : ∀ (σ Tσ : ℝ), (σ = 1 ∨ σ = -1) → 0 ≤ Tσ → Tσ ≤ T →
      (∀ τ ∈ Icc (0 : ℝ) Tσ, s + σ * τ ∈ Icc (0 : ℝ) T) → ∀ τ ∈ Icc (0 : ℝ) Tσ,
      ‖blkL fs (fderiv ℝ (Y s (s + σ * τ)) z)‖ ≤ τ * Real.exp (L * T) ∧
      ‖blkL fs (fderiv ℝ (Y s (s + σ * τ)) z) - blkL fs (fderiv ℝ (Y s (s + σ * τ)) z')‖ ≤
        C * Real.exp (L * T) * Real.exp (L * T) * Real.exp (L * T) * τ ^ 2 * ‖z - z'‖ ∧
      ‖fderiv ℝ (Y s (s + σ * τ)) z - fderiv ℝ (Y s (s + σ * τ)) z'‖ ≤
        C * Real.exp (L * T) * Real.exp (L * T) * Real.exp (L * T) * τ * ‖z - z'‖ := by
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
      rw [show σ • D (s + σ * r) y - σ • D (s + σ * r) y' = σ • (D (s + σ * r) y - D (s + σ * r) y')
        from (smul_sub _ _ _).symm, norm_smul, hσ', one_mul]
      exact hDL _ _ _
    have hblk : ∀ r ∈ Icc (0 : ℝ) Tσ, ∀ y, fs.comp (σ • D (s + σ * r) y) = σ • sn := by
      intro r hr' y
      rw [ContinuousLinearMap.comp_smul, hblk0 _ (hr r hr') y]
    obtain ⟨h1, h2, h3⟩ := velblock_forward hR hC hDL' hTσ hu (le_of_eq hσ') hblk τ hτ z z'
    have he : Real.exp (L * Tσ) ≤ Real.exp (L * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hTσT hL)
    have hn := norm_nonneg (z - z')
    have hp := Real.exp_pos (L * Tσ)
    have hτ0 := hτ.1
    refine ⟨h1.trans (by gcongr), h2.trans (by gcongr), h3.trans (by gcongr)⟩
  rcases le_total s t with hst | hst
  · have h := key 1 (T - s) (Or.inl rfl) (by linarith [hs.2]) (by linarith [hs.1])
      (fun τ hτ => ⟨by linarith [hs.1, hτ.1], by linarith [hτ.2]⟩) (t - s)
      ⟨by linarith, by linarith [ht.2]⟩
    simp only [one_mul, add_sub_cancel] at h
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - s)]
    exact h
  · have h := key (-1) s (Or.inr rfl) hs.1 hs.2
      (fun τ hτ => ⟨by linarith [hτ.2], by linarith [hs.2, hτ.1]⟩) (s - t)
      ⟨by linarith, by linarith [ht.1]⟩
    have e1 : s + -1 * (s - t) = t := by ring
    rw [e1] at h
    rw [abs_of_nonpos (by linarith : t - s ≤ 0), neg_sub,
      show (t - s) ^ 2 = (s - t) ^ 2 by ring]
    exact h

end Generic

end KineticRiesz.Impl.LaneC.LemFieldderAux

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.Holtsmark

variable {d : ℕ}

/-- Quantitative variation bounds for the two-time flow (PRD-33): for `u, w ∈ [0,T]`,
`‖∂_v X_{u,w}(z)‖ ≤ Cq |u-w|`, `‖∂_v X_{u,w}(z) - ∂_v X_{u,w}(z')‖ ≤ Cq (u-w)² ‖z-z'‖` and
`‖D Z_{u,w}(z) - D Z_{u,w}(z')‖ ≤ Cq |u-w| ‖z-z'‖`. -/
theorem flowAt_velJac_quant (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) :
    ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ u ∈ Icc (0 : ℝ) T, ∀ w' ∈ Icc (0 : ℝ) T, ∀ z z',
      ‖blkL (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) (fderiv ℝ (flowAt Z u w') z)‖ ≤
          Cq * |u - w'| ∧
      ‖blkL (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) (fderiv ℝ (flowAt Z u w') z) -
          blkL (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) (fderiv ℝ (flowAt Z u w') z')‖ ≤
        Cq * (u - w') ^ 2 * ‖z - z'‖ ∧
      ‖fderiv ℝ (flowAt Z u w') z - fderiv ℝ (flowAt Z u w') z'‖ ≤ Cq * |u - w'| * ‖z - z'‖ := by
  obtain ⟨C, H, D, Y, hIs, hY, hZY, hHf, -, hDL⟩ := zf_holtsmark hd hK2 hs hKb hr hw hsol hZ
  set E := Real.exp ((1 + (C : ℝ)) * T) with hE
  refine ⟨E + (C : ℝ) * E * E * E, by positivity, fun u hu w' hw' z z' => ?_⟩
  have hfa0 : flowAt Z u w' = Y (projIcc 0 (T : ℝ) T.2 w') (projIcc 0 (T : ℝ) T.2 u) :=
    funext fun z => by simp only [flowAt, hZY]
  have hpu : ((projIcc 0 (T : ℝ) T.2 u : Icc (0 : ℝ) T) : ℝ) = u :=
    congrArg Subtype.val (projIcc_of_mem T.2 hu)
  have hpw : ((projIcc 0 (T : ℝ) T.2 w' : Icc (0 : ℝ) T) : ℝ) = w' :=
    congrArg Subtype.val (projIcc_of_mem T.2 hw')
  have hfa : flowAt Z u w' = Y w' u := by rw [hfa0, hpu, hpw]
  have hH1 : ∀ r ∈ Icc (0 : ℝ) T, ∀ p, (H r p).1 = p.2 := fun r hr p => by rw [hHf r hr p]
  obtain ⟨h1, h2, h3⟩ := velblock_twoSided hIs C.2 hDL hY hH1 hw' hu z z'
  rw [hfa]
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hK0 : 0 ≤ (C : ℝ) * E * E * E := by positivity
  have hn := norm_nonneg (z - z')
  have ha := abs_nonneg (u - w')
  rw [← hE] at h1 h2 h3
  refine ⟨h1.trans (by nlinarith), h2.trans ?_, h3.trans ?_⟩
  · have hsq := sq_nonneg (u - w')
    gcongr ?_ * _ * _
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  · gcongr ?_ * _ * _
    exact le_add_of_nonneg_left (Real.exp_pos _).le

end KineticRiesz.Impl.LaneC.LemFieldderAux
