module

public import KineticRiesz.Impl.LaneC.LemFieldderVelJac

/-!
# The position row of the flow Jacobian is a near-shear: `∂X_{u,t} = (I, -(t-u) I) + O((t-u)²)`

Consumer: sec:geometry eq:weighted (S5), through the change of variables
`z ↦ (x, (x - X_{u,t}(z))/τ)`, which is antilipschitz uniformly for small `τ`. The source states
`∂_x Y = Id + O(τ²)`, `∂_v Y = -τ Id + O(τ³)` (l.2049-2051).
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Interval

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.Holtsmark

variable {d : ℕ}

section Generic

variable {H : ℝ → Phase d → Phase d} {D : ℝ → Phase d → Phase d →L[ℝ] Phase d} {L : ℝ}

/-- Forward flows: `‖fst ∘ DΦ_t - fst - (β t) snd‖ ≤ L e^{LT} t²`. -/
theorem row_forward (hF : IsC1FieldM H D L) {T : ℝ} (hT : 0 ≤ T) {u : Phase d → ℝ → Phase d}
    (hu : ∀ z, ContinuousOn (u z) (Icc 0 T) ∧
      ∀ t ∈ Icc (0 : ℝ) T, u z t = z + ∫ s in (0 : ℝ)..t, H s (u z s))
    {β : ℝ} (hβ : ‖β‖ ≤ 1)
    (hblk : ∀ s ∈ Icc (0 : ℝ) T, ∀ y, (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp (D s y) =
      β • ContinuousLinearMap.snd ℝ (Pos d) (Pos d)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ z,
      ‖(ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp (fderiv ℝ (fun z => u z t) z) -
          ContinuousLinearMap.fst ℝ (Pos d) (Pos d) -
          (β * t) • ContinuousLinearMap.snd ℝ (Pos d) (Pos d)‖ ≤
        L * Real.exp (L * T) * t ^ 2 := by
  have hL := hF.L_nonneg
  have : CompleteSpace (Phase d →L[ℝ] Phase d) := FiniteDimensional.complete ℝ _
  have : CompleteSpace (Phase d →L[ℝ] Pos d) := FiniteDimensional.complete ℝ _
  obtain ⟨Φ, hΦ, hΦt⟩ := hF.flow_c1 hT hu
  set fs := ContinuousLinearMap.fst ℝ (Pos d) (Pos d) with hfs
  set sn := ContinuousLinearMap.snd ℝ (Pos d) (Pos d) with hsn
  set E := Real.exp (L * T) with hE
  have hEs : ∀ s ∈ Icc (0 : ℝ) T, Real.exp (L * s) ≤ E := fun s hs =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hL)
  intro t ht z
  have hsub : ∀ s ∈ Ι (0 : ℝ) t, s ∈ Icc (0 : ℝ) T := fun s hs => by
    rw [uIoc_of_le ht.1] at hs; exact ⟨hs.1.le, hs.2.trans ht.2⟩
  -- `‖Φ_s - id‖ ≤ L E s`
  have hid : ∀ s ∈ Icc (0 : ℝ) T, ‖Φ z s - ContinuousLinearMap.id ℝ (Phase d)‖ ≤ L * E * s := by
    intro s hs
    rw [(hΦ z).2 s hs, add_sub_cancel_left]
    have hsub' : ∀ r ∈ Ι (0 : ℝ) s, r ∈ Icc (0 : ℝ) T := fun r hr => by
      rw [uIoc_of_le hs.1] at hr; exact ⟨hr.1.le, hr.2.trans hs.2⟩
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := L * E)
      (f := fun r => (D r (u z r)).comp (Φ z r)) (a := 0) (b := s) fun r hr =>
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hF.bound _ _)
          (((hΦt r (hsub' r hr)).2.2.2 z).trans (hEs r (hsub' r hr))) (norm_nonneg _) hL)
    rwa [sub_zero, abs_of_nonneg hs.1] at h
  have hi := hF.intvl_comp_on hT (hu z).1 (hΦ z).1 ht
  have hcs : Continuous fun s => sn.comp (Φ z s - ContinuousLinearMap.id ℝ (Phase d)) :=
    (ContinuousLinearMap.compL ℝ (Phase d) (Phase d) (Pos d) sn).continuous.comp
      ((hΦ z).1.sub continuous_const)
  -- the row identity
  have hrow : fs.comp (Φ z t) - fs - (β * t) • sn =
      β • ∫ s in (0 : ℝ)..t, sn.comp (Φ z s - ContinuousLinearMap.id ℝ (Phase d)) := by
    have h1 : fs.comp (Φ z t) = fs + ∫ s in (0 : ℝ)..t, β • sn.comp (Φ z s) := by
      rw [(hΦ z).2 t ht]
      have := (ContinuousLinearMap.compL ℝ (Phase d) (Phase d) (Pos d) fs).intervalIntegral_comp_comm hi
      simp only [ContinuousLinearMap.compL_apply] at this
      rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_id, ← this]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      have hs' : s ∈ Icc (0 : ℝ) T := by
        rw [uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩
      simp only
      rw [← ContinuousLinearMap.comp_assoc, hblk s hs' (u z s), ContinuousLinearMap.smul_comp]
    have h2 : ∫ s in (0 : ℝ)..t, sn.comp (Φ z s) =
        t • sn + ∫ s in (0 : ℝ)..t, sn.comp (Φ z s - ContinuousLinearMap.id ℝ (Phase d)) := by
      have hc : ∫ _ in (0 : ℝ)..t, sn = t • sn := by simp [intervalIntegral.integral_const]
      rw [← hc, ← intervalIntegral.integral_add intervalIntegrable_const (hcs.intervalIntegrable _ _)]
      · refine intervalIntegral.integral_congr fun s _ => ?_
        simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id]
        abel
    rw [h1, intervalIntegral.integral_smul, h2, smul_add, smul_smul]
    simp only [sub_zero, smul_eq_mul]
    abel
  have hfd : fderiv ℝ (fun z => u z t) z = Φ z t := ((hΦt t ht).1 z).fderiv
  rw [hfd, hrow, norm_smul]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := L * E * t)
    (f := fun s => sn.comp (Φ z s - ContinuousLinearMap.id ℝ (Phase d))) (a := 0) (b := t)
    fun s hs => by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_snd_le _ _ _)
        (norm_nonneg _)).trans ?_
      rw [one_mul]
      refine (hid s (hsub s hs)).trans ?_
      have hst : s ≤ t := by rw [uIoc_of_le ht.1] at hs; exact hs.2
      have hE0 : 0 ≤ E := (Real.exp_pos _).le
      gcongr
  rw [sub_zero, abs_of_nonneg ht.1] at h
  calc ‖β‖ * ‖∫ s in (0 : ℝ)..t, sn.comp (Φ z s - ContinuousLinearMap.id ℝ (Phase d))‖
      ≤ 1 * (L * E * t * t) := mul_le_mul hβ h (norm_nonneg _) zero_le_one
    _ = L * E * t ^ 2 := by ring

/-- Two-sided flows of a field with position row `v` on `[0,T]`. -/
theorem row_twoSided (hF : IsC1FieldM H D L) {T : ℝ} {Y : ℝ → ℝ → Phase d → Phase d}
    (hY : IsFlowOf H T Y) (hH1 : ∀ r ∈ Icc (0 : ℝ) T, ∀ p, (H r p).1 = p.2) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) (z : Phase d) :
    ‖(ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp (fderiv ℝ (Y s t) z) -
        ContinuousLinearMap.fst ℝ (Pos d) (Pos d) -
        (t - s) • ContinuousLinearMap.snd ℝ (Pos d) (Pos d)‖ ≤
      L * Real.exp (L * T) * (t - s) ^ 2 := by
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
      ‖fs.comp (fderiv ℝ (Y s (s + σ * τ)) z) - fs - (σ * τ) • sn‖ ≤
        L * Real.exp (L * T) * τ ^ 2 := by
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
    have hblk : ∀ r ∈ Icc (0 : ℝ) Tσ, ∀ y, fs.comp (σ • D (s + σ * r) y) = σ • sn := by
      intro r hr' y
      rw [ContinuousLinearMap.comp_smul, hblk0 _ (hr r hr') y]
    have h := row_forward hR hTσ hu (le_of_eq hσ') hblk τ hτ z
    refine h.trans ?_
    have he : Real.exp (L * Tσ) ≤ Real.exp (L * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hTσT hL)
    have := sq_nonneg τ
    gcongr
  rcases le_total s t with hst | hst
  · have h := key 1 (T - s) (Or.inl rfl) (by linarith [hs.2]) (by linarith [hs.1])
      (fun τ hτ => ⟨by linarith [hs.1, hτ.1], by linarith [hτ.2]⟩) (t - s)
      ⟨by linarith, by linarith [ht.2]⟩
    simpa using h
  · have h := key (-1) s (Or.inr rfl) hs.1 hs.2
      (fun τ hτ => ⟨by linarith [hτ.2], by linarith [hs.2, hτ.1]⟩) (s - t)
      ⟨by linarith, by linarith [ht.1]⟩
    have e1 : s + -1 * (s - t) = t := by ring
    have e2 : (-1 : ℝ) * (s - t) = t - s := by ring
    have e3 : (s - t) ^ 2 = (t - s) ^ 2 := by ring
    rw [e1, e2, e3] at h
    exact h

end Generic

/-- The two-time flow: for `u, t ∈ [0,T]`,
`‖fst ∘ DZ_{u,t}(z) - fst - (u-t) snd‖ ≤ Cr (u-t)²` (Jacobian of the position) and
`‖X_{u,t}(z) - x - (u-t) v‖ ≤ Cr (u-t)²` (position). -/
theorem flowAt_row (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) :
    ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ z,
      ‖(ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp (fderiv ℝ (flowAt Z u t) z) -
          ContinuousLinearMap.fst ℝ (Pos d) (Pos d) -
          (u - t) • ContinuousLinearMap.snd ℝ (Pos d) (Pos d)‖ ≤ Cr * (u - t) ^ 2 ∧
      ‖(flowAt Z u t z).1 - z.1 - (u - t) • z.2‖ ≤ Cr * (u - t) ^ 2 := by
  obtain ⟨C, H, D, Y, hIs, hY, hZY, hHf, hHb, -⟩ := zf_holtsmark hd hK2 hs hKb hr hw hsol hZ
  have hL := hIs.L_nonneg
  set Cr := (1 + (C : ℝ)) * Real.exp ((1 + (C : ℝ)) * T) + C with hCr
  refine ⟨Cr, by positivity, fun u hu t ht z => ?_⟩
  have hfa : flowAt Z u t = Y t u := by
    funext z
    have hpu : ((projIcc 0 (T : ℝ) T.2 u : Icc (0 : ℝ) T) : ℝ) = u :=
      congrArg Subtype.val (projIcc_of_mem T.2 hu)
    have hpt : ((projIcc 0 (T : ℝ) T.2 t : Icc (0 : ℝ) T) : ℝ) = t :=
      congrArg Subtype.val (projIcc_of_mem T.2 ht)
    simp only [flowAt, hZY, hpu, hpt]
  have hH1 : ∀ r ∈ Icc (0 : ℝ) T, ∀ p, (H r p).1 = p.2 := fun r hr p => by rw [hHf r hr p]
  have hsq := sq_nonneg (u - t)
  rw [hfa]
  refine ⟨(row_twoSided hIs hY hH1 ht hu z).trans (by nlinarith [Real.exp_pos ((1 + (C : ℝ)) * T)]), ?_⟩
  -- position: `X_u - x - (u-t) v = ∫_t^u (V_r - v) dr`
  have he := (hY t ht z).2 u hu
  have hcont : ContinuousOn (fun r => H r (Y t r z)) (Icc 0 (T : ℝ)) :=
    hIs.cont.comp_continuousOn (continuousOn_id.prodMk (hY t ht z).1)
  have hsub : uIcc t u ⊆ Icc 0 (T : ℝ) := uIcc_subset_Icc ht hu
  have hii : IntervalIntegrable (fun r => H r (Y t r z)) volume t u :=
    (hcont.mono hsub).intervalIntegrable
  have hfst : (Y t u z).1 - z.1 = ∫ r in t..u, (H r (Y t r z)).1 := by
    rw [he]
    have := (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).intervalIntegral_comp_comm hii
    simp only [ContinuousLinearMap.coe_fst'] at this
    rw [this]
    simp
  -- velocity drift along the path
  have hdrift : ∀ r ∈ uIcc t u, ‖(Y t r z).2 - z.2‖ ≤ C * |u - t| := by
    intro r hr'
    have hr0 := hsub hr'
    have he' := (hY t ht z).2 r hr0
    have hsub' : uIcc t r ⊆ Icc 0 (T : ℝ) := uIcc_subset_Icc ht hr0
    have hii' : IntervalIntegrable (fun r => H r (Y t r z)) volume t r :=
      (hcont.mono hsub').intervalIntegrable
    have e : (Y t r z).2 - z.2 = ∫ ρ in t..r, (H ρ (Y t ρ z)).2 := by
      rw [he']
      have := (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).intervalIntegral_comp_comm hii'
      simp only [ContinuousLinearMap.coe_snd'] at this
      rw [this]
      simp
    rw [e]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (C : ℝ))
      fun ρ _ => hHb ρ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ C.2
    rw [uIcc] at hr'
    rcases le_total t u with h | h
    · rw [min_eq_left h, max_eq_right h] at hr'
      rw [abs_of_nonneg (by linarith [hr'.1]), abs_of_nonneg (by linarith)]; linarith [hr'.2]
    · rw [min_eq_right h, max_eq_left h] at hr'
      rw [abs_of_nonpos (by linarith [hr'.2]), abs_of_nonpos (by linarith)]; linarith [hr'.1]
  have hpos : (Y t u z).1 - z.1 - (u - t) • z.2 = ∫ r in t..u, ((Y t r z).2 - z.2) := by
    rw [hfst, intervalIntegral.integral_sub _ intervalIntegrable_const,
      intervalIntegral.integral_const]
    · congr 1
      refine intervalIntegral.integral_congr fun r hr' => ?_
      show (H r (Y t r z)).1 = (Y t r z).2
      rw [hHf r (hsub hr')]
    · have hc2 : ContinuousOn (fun r => (Y t r z).2) (Icc 0 (T : ℝ)) :=
        continuous_snd.comp_continuousOn (hY t ht z).1
      exact (hc2.mono hsub).intervalIntegrable
  rw [hpos]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun r hr' =>
    hdrift r (uIoc_subset_uIcc hr')).trans ?_
  have : (C : ℝ) * |u - t| * |u - t| = C * (u - t) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  rw [this]
  have hE0 := (Real.exp_pos ((1 + (C : ℝ)) * T)).le
  nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ (1 + (C : ℝ)) * Real.exp ((1 + (C : ℝ)) * T)) hsq]

end KineticRiesz.Impl.LaneC.LemFieldderAux
