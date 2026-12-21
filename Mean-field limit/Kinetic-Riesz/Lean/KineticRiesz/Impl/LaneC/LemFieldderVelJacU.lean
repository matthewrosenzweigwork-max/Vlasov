module

public import KineticRiesz.Impl.LaneC.LemFieldderVelJac
public import KineticRiesz.Impl.LaneC.LemFieldderShiftDiff

/-!
# The time derivative of the velocity Jacobian: `∂_u ∂_v X_{u,w} = ∂_v V_{u,w}`

Consumer: lane B's S4 (eq:ED, u-derivative of `E_i^{ij}(u)`, l.1986-1996), and the provider's
third range. The position row of the linearized equation is `Ẋ' = V'`, so
`fst ∘ DZ ∘ inr = ∫ snd ∘ DZ ∘ inr`. The fundamental theorem of calculus applies because the
integrand is continuous in time. No time regularity of the force derivative is needed.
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

/-- Forward flows: `τ ↦ fst ∘ D(u τ) ∘ inr` has derivative `β • snd ∘ D(u τ) ∘ inr` on `[0,T]`. -/
theorem velblock_deriv_forward (hF : IsC1FieldM H D L) {T : ℝ} (hT : 0 ≤ T)
    {u : Phase d → ℝ → Phase d}
    (hu : ∀ z, ContinuousOn (u z) (Icc 0 T) ∧
      ∀ t ∈ Icc (0 : ℝ) T, u z t = z + ∫ s in (0 : ℝ)..t, H s (u z s))
    {β : ℝ}
    (hblk : ∀ s ∈ Icc (0 : ℝ) T, ∀ y, (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp (D s y) =
      β • ContinuousLinearMap.snd ℝ (Pos d) (Pos d)) (z : Phase d) :
    ∀ τ ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun τ => blkL (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))
          (fderiv ℝ (fun z => u z τ) z))
        (β • blkL (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)) (fderiv ℝ (fun z => u z τ) z))
        (Icc 0 T) τ := by
  have : CompleteSpace (Phase d →L[ℝ] Phase d) := FiniteDimensional.complete ℝ _
  have : CompleteSpace (Pos d →L[ℝ] Pos d) := FiniteDimensional.complete ℝ _
  obtain ⟨Φ, hΦ, hΦt⟩ := hF.flow_c1 hT hu
  set fs := ContinuousLinearMap.fst ℝ (Pos d) (Pos d) with hfs
  set sn := ContinuousLinearMap.snd ℝ (Pos d) (Pos d) with hsn
  have hfd : ∀ s ∈ Icc (0 : ℝ) T, fderiv ℝ (fun z => u z s) z = Φ z s := fun s hs =>
    ((hΦt s hs).1 z).fderiv
  have hrep : ∀ t ∈ Icc (0 : ℝ) T,
      blkL fs (Φ z t) = β • ∫ s in (0 : ℝ)..t, blkL sn (Φ z s) := by
    intro t ht
    have hi := hF.intvl_comp_on hT (hu z).1 (hΦ z).1 ht
    rw [(hΦ z).2 t ht, map_add, blkL_fst_id, zero_add,
      ← ContinuousLinearMap.intervalIntegral_comp_comm _ hi, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs' : s ∈ Icc (0 : ℝ) T := by
      rw [uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩
    simp only [blkL_apply, ContinuousLinearMap.comp_assoc]
    rw [← ContinuousLinearMap.comp_assoc fs (D s (u z s)), hblk s hs' (u z s),
      ContinuousLinearMap.smul_comp]
  have hcont : Continuous fun s => blkL sn (Φ z s) := (blkL sn).continuous.comp (hΦ z).1
  intro τ hτ
  have hI : HasDerivWithinAt (fun τ => β • ∫ s in (0 : ℝ)..τ, blkL sn (Φ z s))
      (β • blkL sn (Φ z τ)) (Icc 0 T) τ :=
    ((hcont.integral_hasStrictDerivAt 0 τ).hasDerivAt.const_smul β).hasDerivWithinAt
  rw [hfd τ hτ]
  refine hI.congr (fun s hs => ?_) ?_
  · rw [hfd s hs, hrep s hs]
  · rw [hfd τ hτ, hrep τ hτ]

/-- Two-sided flows of a field with position row `v` on `[0,T]`:
`t ↦ fst ∘ D Y s t (z) ∘ inr` has derivative `snd ∘ D Y s t (z) ∘ inr` on `[0,T]`. -/
theorem velblock_deriv_twoSided (hF : IsC1FieldM H D L) {T : ℝ} {Y : ℝ → ℝ → Phase d → Phase d}
    (hY : IsFlowOf H T Y) (hH1 : ∀ r ∈ Icc (0 : ℝ) T, ∀ p, (H r p).1 = p.2) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) T) (z : Phase d) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun t => blkL (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) (fderiv ℝ (Y s t) z))
      (blkL (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)) (fderiv ℝ (Y s t) z)) (Icc 0 T) t := by
  set fs := ContinuousLinearMap.fst ℝ (Pos d) (Pos d) with hfs
  set sn := ContinuousLinearMap.snd ℝ (Pos d) (Pos d) with hsn
  have hblk0 : ∀ r ∈ Icc (0 : ℝ) T, ∀ y, fs.comp (D r y) = sn := by
    intro r hr y
    have h1 : HasFDerivAt (fun p => (H r p).1) (fs.comp (D r y)) y :=
      fs.hasFDerivAt.comp y (hF.hasDeriv r y)
    have he : (fun p => (H r p).1) = fun p : Phase d => sn p := funext fun p => hH1 r hr p
    rw [he] at h1
    exact h1.unique sn.hasFDerivAt
  -- one side `σ`, in the reparametrised time `τ`
  have side : ∀ (σ Tσ : ℝ), (σ = 1 ∨ σ = -1) → 0 ≤ Tσ →
      (∀ τ ∈ Icc (0 : ℝ) Tσ, s + σ * τ ∈ Icc (0 : ℝ) T) → ∀ τ ∈ Icc (0 : ℝ) Tσ,
      HasDerivWithinAt (fun τ => blkL fs (fderiv ℝ (Y s (s + σ * τ)) z))
        (σ • blkL sn (fderiv ℝ (Y s (s + σ * τ)) z)) (Icc 0 Tσ) τ := by
    intro σ Tσ hσ hTσ hr τ hτ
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
    exact velblock_deriv_forward hR hTσ hu hblk z τ hτ
  set G : ℝ → (Pos d →L[ℝ] Pos d) := fun t => blkL fs (fderiv ℝ (Y s t) z) with hG
  have hfor : HasDerivWithinAt G (blkL sn (fderiv ℝ (Y s t) z)) (Icc s T) t := by
    by_cases hst : s ≤ t
    · have h := side 1 (T - s) (Or.inl rfl) (by linarith [hs.2])
        (fun τ hτ => ⟨by linarith [hs.1, hτ.1], by linarith [hτ.2]⟩) (t - s)
        ⟨by linarith, by linarith [ht.2]⟩
      have hm : MapsTo (fun t' => t' - s) (Icc s T) (Icc 0 (T - s)) := fun t' ht' =>
        ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
      have hc := h.scomp t ((hasDerivAt_id t).sub_const s).hasDerivWithinAt hm
      simp only [one_mul, add_sub_cancel, one_smul, Function.comp_def] at hc
      exact hc
    · exact HasFDerivWithinAt.of_notMem_closure (by rw [closure_Icc]; exact fun h => hst h.1)
  have hbak : HasDerivWithinAt G (blkL sn (fderiv ℝ (Y s t) z)) (Icc 0 s) t := by
    by_cases hst : t ≤ s
    · have h := side (-1) s (Or.inr rfl) hs.1
        (fun τ hτ => ⟨by linarith [hτ.2], by linarith [hs.2, hτ.1]⟩) (s - t)
        ⟨by linarith, by linarith [ht.1]⟩
      have hm : MapsTo (fun t' => s - t') (Icc 0 s) (Icc 0 s) := fun t' ht' =>
        ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
      have hc := h.scomp t ((hasDerivAt_const t s).sub (hasDerivAt_id t)).hasDerivWithinAt hm
      have e : ∀ t', s + -1 * (s - t') = t' := fun t' => by ring
      simp only [e, Function.comp_def, zero_sub, smul_smul] at hc
      norm_num at hc
      exact hc
    · exact HasFDerivWithinAt.of_notMem_closure (by rw [closure_Icc]; exact fun h => hst h.2)
  have hU := hbak.union hfor
  rwa [Icc_union_Icc_eq_Icc hs.1 hs.2] at hU

end Generic

/-- `Z_{u,u} = id`. -/
theorem flowAt_self {T : ℝ≥0} {K : Pos d → Pos d} {f : ℝ → Phase d → ℝ}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) (u : ℝ) (z : Phase d) :
    flowAt Zf u u z = z :=
  (hZ _ z).1

/-- `∂_v` of the position (`fst`) or velocity (`snd`) component equals the block of the Jacobian. -/
theorem fderiv_comp_inr_eq {g : Phase d → Phase d} {p : Phase d →L[ℝ] Pos d} {x v : Pos d}
    (hg : DifferentiableAt ℝ g (x, v)) :
    fderiv ℝ (fun v' : Pos d => p (g (x, v'))) v = blkL p (fderiv ℝ g (x, v)) := by
  rw [blkL_apply]
  exact (p.hasFDerivAt.comp v (hg.hasFDerivAt.comp v
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) x v))).fderiv

/-- **`∂_u ∂_v X_{u,w} = ∂_v V_{u,w}`** (for lane B's S4): for `w ∈ [0,T]`, the map
`u ↦ ∂_v X_{u,w}(x,v)` has derivative `∂_v V_{u,w}(x,v)` within `[0,T]` at every `u ∈ [0,T]`.
The derivative is jointly continuous in `(u, w)`. -/
theorem flowAt_velJac_hasDerivWithinAt (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) (x v : Pos d) :
    (∀ w' ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => fderiv ℝ (fun v' : Pos d => (flowAt Z u w' (x, v')).1) v)
        (fderiv ℝ (fun v' : Pos d => (flowAt Z u w' (x, v')).2) v) (Icc 0 (T : ℝ)) u) ∧
    Continuous (fun q : ℝ × ℝ => fderiv ℝ (fun v' : Pos d => (flowAt Z q.1 q.2 (x, v')).2) v) := by
  obtain ⟨C, H, D, Y, hIs, hY, hZY, hHf, -, -⟩ := zf_holtsmark hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨hD, -, hJ, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have e1 : ∀ a b, fderiv ℝ (fun v' : Pos d => (flowAt Z a b (x, v')).1) v =
      blkL (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) (fderiv ℝ (flowAt Z a b) (x, v)) :=
    fun a b => fderiv_comp_inr_eq (p := ContinuousLinearMap.fst ℝ (Pos d) (Pos d))
      (hD a b (x, v)).differentiableAt
  have e2 : ∀ a b, fderiv ℝ (fun v' : Pos d => (flowAt Z a b (x, v')).2) v =
      blkL (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)) (fderiv ℝ (flowAt Z a b) (x, v)) :=
    fun a b => fderiv_comp_inr_eq (p := ContinuousLinearMap.snd ℝ (Pos d) (Pos d))
      (hD a b (x, v)).differentiableAt
  refine ⟨fun w' hw' u hu => ?_, ?_⟩
  · have hfa : ∀ u ∈ Icc (0 : ℝ) T, flowAt Z u w' = Y w' u := by
      intro u hu
      funext z
      have hpu : ((projIcc 0 (T : ℝ) T.2 u : Icc (0 : ℝ) T) : ℝ) = u :=
        congrArg Subtype.val (projIcc_of_mem T.2 hu)
      have hpw : ((projIcc 0 (T : ℝ) T.2 w' : Icc (0 : ℝ) T) : ℝ) = w' :=
        congrArg Subtype.val (projIcc_of_mem T.2 hw')
      simp only [flowAt, hZY, hpu, hpw]
    have hH1 : ∀ r ∈ Icc (0 : ℝ) T, ∀ p, (H r p).1 = p.2 := fun r hr p => by rw [hHf r hr p]
    have h := velblock_deriv_twoSided hIs hY hH1 hw' (x, v) u hu
    rw [e2, hfa u hu]
    refine h.congr (fun u' hu' => ?_) ?_
    · rw [e1, hfa u' hu']
    · rw [e1, hfa u hu]
  · have hc : Continuous fun q : ℝ × ℝ => fderiv ℝ (flowAt Z q.1 q.2) (x, v) :=
      hJ.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
    have : (fun q : ℝ × ℝ => fderiv ℝ (fun v' : Pos d => (flowAt Z q.1 q.2 (x, v')).2) v) =
        fun q => blkL (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)) (fderiv ℝ (flowAt Z q.1 q.2) (x, v)) :=
      funext fun q => e2 q.1 q.2
    rw [this]
    exact (blkL _).continuous.comp hc

end KineticRiesz.Impl.LaneC.LemFieldderAux
