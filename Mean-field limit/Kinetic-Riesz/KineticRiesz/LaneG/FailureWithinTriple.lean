module

public import KineticRiesz.LaneG.FailureDataDisp
public import KineticRiesz.LaneG.FailureWithinGroup
public import KineticRiesz.LaneG.FailureCentralTriple
public import KineticRiesz.LaneG.PerturbTriples
public import KineticRiesz.LaneG.PerturbAsymp
public import KineticRiesz.LaneG.FailureCentralMeas
public import KineticRiesz.LaneG.FailureAllowedMeas

/-!
# th:failure, sub-chain (v), node Fv1 (triples, `d = 1`): within-group endpoint distances `≥ c h`

Source l.6382-6385 ("its analogue for triples", eq:motion, lower bound on limiting velocity gaps).
For admissible, dispersing data (`IsFailData1Disp`, LANES 47/48), every group of the central
configuration of th:failure keeps its members at distance at least `c h` at both endpoints
`t = ±h` of the exact motion, eventually in `n`, uniformly over allowed centres.

UNCONDITIONAL (the dispersal predicate is a premise on `δ`, discharged by D's joint d = 1 lemma).
Consumer: Fv5e (within-group energy contribution `O(N^{-1} h^{-s})`, l.6386-6387).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology KineticRiesz.LaneG KineticRiesz.LaneG.Scaling

/-- The chosen group orbit, when one exists. -/
theorem groupOrbitOf_spec_of_exists {d m : ℕ} {s c : ℝ} {X : Config d m}
    (h : ∃ w : ℝ → Config d m, IsGroupOrbit s c w ∧ w 0 = X) :
    IsGroupOrbit s c (groupOrbitOf s c X) ∧ groupOrbitOf s c X 0 = X := by
  have hc := Classical.choose_spec h
  unfold groupOrbitOf
  simp only [h, ↓reduceDIte]
  exact hc

/-- The exact flow equals the unique collision-free solution on its interval. -/
theorem exactFlowAt_eq_of_unique {d N : ℕ} {F : Config d N → Config d N} {a b : ℝ}
    {Z : Config d N} {x : ℝ → Config d N} (hx : IsCFSolutionIcc F a b Z x)
    (huniq : ∀ x', IsCFSolutionIcc F a b Z x' → ∀ t ∈ Icc a b, x' t = x t) {t : ℝ}
    (ht : t ∈ Icc a b) : exactFlowAt F a b t Z = x t := by
  unfold exactFlowAt
  split_ifs with h'
  · exact huniq _ (Classical.choose_spec h') t ht
  · exact absurd ⟨x, hx⟩ h'

/-- Dispersal of a scaled triple orbit: from `c₀ (1 + |τ|)` at unit coupling to `c₀ |t|` at
coupling `ε` (sec:triple scaling `u(τ) = (ℓ⁻¹ x, v)(ℓ τ)`, `ℓ = ε^{1/s}`). -/
theorem disp_orbit_lower {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {Y : Config 1 2}
    (hU : ∀ u : ℝ → Config 1 3, IsGroupOrbit s 1 u → u 0 = meanZeroLift Y →
      ∀ τ : ℝ, ∀ a b : Fin 3, a ≠ b → c₀ * (1 + |τ|) ≤ ‖(u τ a).1 - (u τ b).1‖)
    {w : ℝ → Config 1 3} (hw : IsGroupOrbit s ε w)
    (hw0 : w 0 = fun a => (ε ^ (1 / s) • (meanZeroLift Y a).1, (meanZeroLift Y a).2))
    (t : ℝ) (a b : Fin 3) (hab : a ≠ b) :
    c₀ * |t| ≤ ‖(w t a).1 - (w t b).1‖ := by
  set ℓ := ε ^ (1 / s) with hℓdef
  have hℓ : 0 < ℓ := Real.rpow_pos_of_pos hε _
  have hu := Impl.LaneG.Perturb.isGroupOrbit_unit hs hε hw
  have hu0 : (fun τ => scaleMap ℓ⁻¹ 1 (w (ℓ * τ))) 0 = meanZeroLift Y := by
    simp only [mul_zero, hw0]
    funext a
    simp [scaleMap, smul_smul, inv_mul_cancel₀ hℓ.ne']
  have h := hU _ hu hu0 (t / ℓ) a b hab
  have e : ℓ * (t / ℓ) = t := by field_simp
  rw [← hℓdef] at h
  simp only [scaleMap, e] at h
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hℓ, abs_div,
    abs_of_pos hℓ] at h
  have h1 : c₀ * |t| ≤ ℓ * (c₀ * (1 + |t| / ℓ)) := by
    have : ℓ * (c₀ * (1 + |t| / ℓ)) = ℓ * c₀ + c₀ * |t| := by field_simp
    rw [this]; nlinarith
  calc c₀ * |t| ≤ ℓ * (c₀ * (1 + |t| / ℓ)) := h1
    _ ≤ ℓ * (ℓ⁻¹ * ‖(w t a).1 - (w t b).1‖) := mul_le_mul_of_nonneg_left h hℓ.le
    _ = ‖(w t a).1 - (w t b).1‖ := by field_simp

/-- The internal central phase of a triple at coupling `lam` among `N` particles (the map of
`internalLaw` for `d = 1`). -/
@[expose] def tripleInt (s lam : ℝ) (N : ℕ) (Y : Config 1 2) : Config 1 (grpSize 1) :=
  castCfg (by simp [grpSize])
    (fun a => (((lam / N) ^ (1 / s)) • (meanZeroLift Y a).1, (meanZeroLift Y a).2) : Config 1 3)

/-- Fv1 (triples), deterministic form: for dispersing admissible data, eventually in `n`, for all
allowed centres and central phases in the support of `χ`, the exact motion keeps the members of
each group at distance `≥ c h` at both endpoints `t = ±h`. -/
theorem triple_within_endpoint {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {δ : FailData 1}
    (hδ : IsFailData 1 s δ) (hDisp : IsFailData1Disp s δ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ (C P : Fin n → Pos 1) (Y : Fin n → Config 1 2),
      IsAllowedCenters 1 s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize 1) n C P →
      (∀ i, Y i ∈ tsupport δ.χ) →
      ∀ t : ℝ, (t = -stepH δ.H (grpSize 1 * n) ∨ t = stepH δ.H (grpSize 1 * n)) →
      ∀ (i : Fin n) (a b : Fin (grpSize 1)), a ≠ b →
        c * stepH δ.H (grpSize 1 * n) ≤
          ‖(exactFlowAt (odeField s lam) (-stepH δ.H (grpSize 1 * n)) (stepH δ.H (grpSize 1 * n)) t
              (grpConfig C P (fun i => groupOrbitOf s (lam / (grpSize 1 * n : ℕ))
                (tripleInt s lam (grpSize 1 * n) (Y i))) 0) (finProdFinEquiv (a, i))).1 -
            (exactFlowAt (odeField s lam) (-stepH δ.H (grpSize 1 * n)) (stepH δ.H (grpSize 1 * n)) t
              (grpConfig C P (fun i => groupOrbitOf s (lam / (grpSize 1 * n : ℕ))
                (tripleInt s lam (grpSize 1 * n) (Y i))) 0) (finProdFinEquiv (b, i))).1‖ := by
  obtain ⟨c₀, hc₀, hU⟩ := hDisp
  have hδ' := hδ
  obtain ⟨hρC, hρP, -, -, -, -, -, -, -, -, -, htri, -, hC₀, hR₀, -, -, hDH, -⟩ := hδ'
  obtain ⟨-, -, -, hχc, hsub, -, -⟩ := htri rfl
  obtain ⟨hD1, hDH', hH1⟩ := hDH hs
  have hD : 0 < δ.D := by
    have : (0 : ℝ) < 1 / ((1 : ℕ) : ℝ) := by norm_num
    linarith
  have hDs : δ.D * s < 1 := by
    have := lt_trans hDH' hH1
    rwa [lt_div_iff₀ hs] at this
  have hs' : (0 < s ∧ s < ((1 : ℕ) : ℝ)) ∨ (s = 0 ∧ 2 ≤ 1) := Or.inl ⟨hs, by simpa using hs1⟩
  have hU' : tripleNbhd 1 s = Classical.choose ((lem_perturb 1 s hs').2 rfl) := by
    unfold tripleNbhd
    split_ifs with h
    · rfl
    · exact absurd ⟨hs', rfl⟩ h
  obtain ⟨-, hall⟩ := Classical.choose_spec ((lem_perturb 1 s hs').2 rfl)
  set K : Set (Config 1 3) := meanZeroLift '' tsupport δ.χ with hKdef
  have hK : IsCompact K := (HasCompactSupport.isCompact hχc).image continuous_meanZeroLift
  have hKU : K ⊆ Classical.choose ((lem_perturb 1 s hs').2 rfl) := hU' ▸ hsub
  have hK0 : ∀ X ∈ K, IsMeanZero X := by
    rintro X ⟨Y, -, rfl⟩
    exact isMeanZero_meanZeroLift Y
  obtain ⟨hex, Cst, hCst, N₀, hN⟩ := hall lam hlam δ.D δ.H ⟨hDH, fun h => absurd h hs.ne'⟩ δ.ρC δ.ρP
    δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ hρC hρP hC₀ hR₀ (fun h => absurd h hs.ne') K hK hKU hK0
  have hgN : Tendsto (fun n : ℕ => grpSize 1 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by unfold grpSize; norm_num)) tendsto_id
  have hrate := (Impl.LaneG.Perturb.tendsto_accelA_mul_stepH (d := 1) hs (by simpa using hs1) hD hDH' hDs).comp
    hgN
  have hsmall : ∀ᶠ n : ℕ in atTop,
      accelA 1 s δ.D (grpSize 1 * n) * stepH δ.H (grpSize 1 * n) < c₀ / (4 * Cst) :=
    hrate.eventually (gt_mem_nhds (by positivity))
  refine ⟨c₀ / 2, by positivity, ?_⟩
  filter_upwards [hsmall, eventually_ge_atTop N₀, hgN.eventually_gt_atTop 0]
    with n hn hnN hpos
  intro C P Y hall' hY t ht i a b hab
  set N : ℕ := grpSize 1 * n with hNdef
  set h := stepH δ.H N with hhdef
  have hh : 0 < h := Real.rpow_pos_of_pos (by exact_mod_cast hpos) _
  have hNpos : 0 < N := hpos
  have hc : 0 < lam / (N : ℝ) := div_pos hlam (by exact_mod_cast hNpos)
  -- the chosen group orbits are the triple orbits of `lem_perturb`
  have hw : ∀ i, IsGroupOrbit s (lam / (N : ℝ)) (groupOrbitOf s (lam / (N : ℕ)) (tripleInt s lam N (Y i))) ∧
      groupOrbitOf s (lam / (N : ℕ)) (tripleInt s lam N (Y i)) 0 = tripleInt s lam N (Y i) := by
    intro i
    obtain ⟨w', hw'⟩ := hex N hNpos (meanZeroLift (Y i)) ⟨Y i, hY i, rfl⟩
    exact groupOrbitOf_spec_of_exists ⟨w', hw'.1, hw'.2⟩
  have hT : ∀ i, ∃ X ∈ K, IsTripleOrbit s lam (3 * n)
      (meanZeroLift (Y i)) (groupOrbitOf s (lam / (N : ℕ)) (tripleInt s lam N (Y i))) ∧ True := by
    intro i
    exact ⟨meanZeroLift (Y i), ⟨Y i, hY i, rfl⟩, ⟨(hw i).1, (hw i).2⟩, trivial⟩
  obtain ⟨x, hx, huniq, hbound⟩ := (hN n (by omega)).1 C P
    (fun i => groupOrbitOf s (lam / (N : ℕ)) (tripleInt s lam N (Y i))) hall'
    (fun i => ⟨meanZeroLift (Y i), ⟨Y i, hY i, rfl⟩, (hw i).1, (hw i).2⟩)
  have htI : t ∈ Icc (-h) h := by
    rcases ht with rfl | rfl
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨by linarith, le_rfl⟩
  have habs : |t| = h := by
    rcases ht with rfl | rfl
    · rw [abs_neg, abs_of_pos hh]
    · exact abs_of_pos hh
  have e : exactFlowAt (odeField s lam) (-h) h t (grpConfig C P
      (fun i => groupOrbitOf s (lam / (N : ℕ)) (tripleInt s lam N (Y i))) 0) = x t :=
    exactFlowAt_eq_of_unique hx huniq htI
  rw [e]
  have hlow : c₀ * |t| ≤ ‖(groupOrbitOf s (lam / (N : ℕ)) (tripleInt s lam N (Y i)) t a).1 -
      (groupOrbitOf s (lam / (N : ℕ)) (tripleInt s lam N (Y i)) t b).1‖ :=
    disp_orbit_lower hs hc hc₀ (hU (Y i) (hY i)) (hw i).1 (hw i).2 t a b hab
  have hA0 : 0 ≤ accelA 1 s δ.D N := Impl.LaneG.Perturb.accelA_nonneg N
  have hsm : 4 * Cst * |t| * accelA 1 s δ.D N ≤ c₀ := by
    rw [habs]
    have := hn
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith
  have := grp_within_dist_endpoint (fun j => (hbound t htI j).1) i a b hlow hsm
  rw [habs] at this
  exact this

theorem continuous_tripleInt (s lam : ℝ) (N : ℕ) : Continuous (tripleInt s lam N) := by
  unfold tripleInt castCfg
  have := continuous_meanZeroLift (d := 1)
  fun_prop

theorem sum_tripleInt (s lam : ℝ) (N : ℕ) (Y : Config 1 2) :
    ∑ a, tripleInt s lam N Y a = 0 := by
  have h := isMeanZero_meanZeroLift Y
  change (∑ a : Fin 3, (((lam / N) ^ (1 / s)) • (meanZeroLift Y a).1, (meanZeroLift Y a).2)) = 0
  rw [Prod.ext_iff]
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.fst_zero, Prod.snd_zero, ← Finset.smul_sum]
  exact ⟨by rw [h.1, smul_zero], h.2⟩

/-- Almost surely the internal phases of the triples lie in the image of the support of `χ`. -/
theorem ae_internalLaw_mem_tripleInt {s : ℝ} {δ : FailData 1} (hδ : IsFailData 1 s δ) (lam : ℝ)
    (N : ℕ) : ∀ᵐ X ∂(internalLaw δ s lam N), X ∈ tripleInt s lam N '' tsupport δ.χ := by
  have hδ' := hδ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, htri, -⟩ := hδ'
  obtain ⟨hχs, -, -, hχc, -, -, -⟩ := htri rfl
  have hKm : MeasurableSet (tripleInt s lam N '' tsupport δ.χ) :=
    ((HasCompactSupport.isCompact hχc).image (continuous_tripleInt s lam N)).isClosed.measurableSet
  rw [internalLaw_one]
  change ∀ᵐ X ∂(((volume : Measure (Config 1 2)).withDensity fun Y => ENNReal.ofReal (δ.χ Y)).map
    (tripleInt s lam N)), X ∈ tripleInt s lam N '' tsupport δ.χ
  rw [ae_map_iff (p := fun X => X ∈ tripleInt s lam N '' tsupport δ.χ)
      (continuous_tripleInt s lam N).measurable.aemeasurable hKm,
    ae_withDensity_iff hχs.continuous.measurable.ennreal_ofReal]
  refine ae_of_all _ fun Y hY => ⟨Y, ?_, rfl⟩
  apply subset_tsupport
  intro h0
  exact hY (by rw [h0, ENNReal.ofReal_zero])

/-- Fv1 (triples), almost-sure form under the central law of th:failure (`d = 1`, `0 < s < 1`):
eventually in `n`, almost surely, at both endpoints `t = ±h` of the exact motion, the members of
each group are at distance at least `c h`. -/
theorem ae_triple_within_endpoint {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {δ : FailData 1}
    (hδ : IsFailData 1 s δ) (hDisp : IsFailData1Disp s δ) {lam : ℝ} (hlam : 0 < lam) (j : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ᵐ Z ∂(centralLaw (cpLaw δ j) (internalLaw δ s lam (grpSize 1 * n))
          (fun C P => IsAllowedCenters 1 s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize 1) n C P)
          (fun X => groupOrbitOf s (lam / (grpSize 1 * n : ℕ)) X)),
        ∀ t : ℝ, (t = -stepH δ.H (grpSize 1 * n) ∨ t = stepH δ.H (grpSize 1 * n)) →
        ∀ (i : Fin n) (a b : Fin (grpSize 1)), a ≠ b →
          c * stepH δ.H (grpSize 1 * n) ≤
            ‖(exactFlowAt (odeField s lam) (-stepH δ.H (grpSize 1 * n)) (stepH δ.H (grpSize 1 * n)) t Z
                (finProdFinEquiv (a, i))).1 -
              (exactFlowAt (odeField s lam) (-stepH δ.H (grpSize 1 * n)) (stepH δ.H (grpSize 1 * n)) t Z
                (finProdFinEquiv (b, i))).1‖ := by
  obtain ⟨c, hc, hev⟩ := triple_within_endpoint hs hs1 hδ hDisp hlam
  refine ⟨c, hc, ?_⟩
  filter_upwards [hev] with n hn
  have hs' : (0 < s ∧ s < ((1 : ℕ) : ℝ)) ∨ (s = 0 ∧ 2 ≤ 1) := Or.inl ⟨hs, by simpa using hs1⟩
  have := isProbabilityMeasure_cpLaw hδ j
  have := isProbabilityMeasure_internalLaw hs' hδ lam (grpSize 1 * n)
  have hδ' := hδ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, htri, -⟩ := hδ'
  obtain ⟨-, -, -, hχc, -, -, -⟩ := htri rfl
  set N : ℕ := grpSize 1 * n
  refine ae_centralLaw_of_meas (by unfold grpSize; norm_num) (cpLaw δ j) (internalLaw δ s lam N)
    (fun C P => IsAllowedCenters 1 s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize 1) n C P)
    (measurableSet_allowed_pos hs _ _ _ _ _ _ _ _ _ _)
    (tripleInt s lam N '' tsupport δ.χ)
    ((HasCompactSupport.isCompact hχc).image (continuous_tripleInt s lam N)).isClosed.measurableSet
    (by rintro X ⟨Y, -, rfl⟩; exact sum_tripleInt s lam N Y)
    (ae_internalLaw_mem_tripleInt hδ lam N)
    (fun X => groupOrbitOf s (lam / (N : ℕ)) X) (fun X => groupOrbitOf_apply_zero s _ X) _ ?_
  intro C P X hall hX
  choose Y hY hYe using hX
  have hXe : X = fun i => tripleInt s lam N (Y i) := funext fun i => (hYe i).symm
  subst hXe
  exact hn C P Y hall hY

end KineticRiesz.Impl.LaneG.Failure
