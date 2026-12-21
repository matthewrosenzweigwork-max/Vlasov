module

public import KineticRiesz.Impl.LaneH.G4b.Exit
public import KineticRiesz.Impl.LaneH.G4b.FirstExit

/-! # Lane H CONDITIONAL helper: lem:gavg node G4b-4 (C4 window: no exit on the whole window; l.7758-7762)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C. CONDITIONAL on `hstab` (RemStability v5, byte-copied from
the G4b interface v2): a distinct name, never a provider, no closure count. Consumer: G4b-5/6 and the assembly of
`idealMajorant_of_local_stab`.
* `frame_pt`, `pos_of_supp`, `supp_of_pos`: the frame support of a component transported by the total flow `Y` is read
  off the positions `ℓ⁻¹(Y(uℓ)w).1 − ℓ⁻¹c − u p` of `w ∈ tsupport (comp 0)`.
* `noexit_window_of_stab`: `noexit_of_stab` without the exit hypothesis. The positions start in the reference support
  `K` (`h0`), and `first_exit` (C1/C2: first exit over all components, attained) with `noexit_of_stab` at `δ₀/2`
  excludes an exit from `thickening δ₀ K`. So for every window `[T₁,T₂] ∋ 0` in `[-A,A]` on which the total solution
  and its components exist, each frame component is `δ`-close to `G u` in `C^k` and its support is `δ`-close to
  `Φ u (tsupport (G 0))`, eventually in `L`, uniformly in the centres of the event. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.G4b

open Set MeasureTheory Filter Topology Metric KineticRiesz KineticRiesz.Impl.LaneH.RemStab

variable {d : ℕ}

theorem frame_pt {ℓ : ℝ} (hℓ : 0 < ℓ) (c p : Pos d) (u : ℝ) (x : Phase d) :
    ((ℓ • (ℓ⁻¹ • x.1 - ℓ⁻¹ • c - u • p + ℓ⁻¹ • c + u • p), x.2 - p + p) : Phase d) = x := by
  have e : ℓ⁻¹ • x.1 - ℓ⁻¹ • c - u • p + ℓ⁻¹ • c + u • p = ℓ⁻¹ • x.1 := by abel
  rw [e, smul_inv_smul₀ hℓ.ne', sub_add_cancel]

theorem pos_of_supp {ℓ : ℝ} (hℓ : 0 < ℓ) (c p : Pos d) {φ : ℝ → Phase d → ℝ}
    {Y : ℝ → Phase d → Phase d} {u : ℝ} (hYc : Continuous (Y (u * ℓ)))
    (hconst : ∀ w, φ (u * ℓ) (Y (u * ℓ) w) = φ 0 w) {S : Set (Pos d)} (hS : IsClosed S)
    (hsupp : ∀ z, frameScale ℓ c p φ u z ≠ 0 → z.1 ∈ S) :
    ∀ w ∈ tsupport (φ 0), ℓ⁻¹ • (Y (u * ℓ) w).1 - ℓ⁻¹ • c - u • p ∈ S := by
  intro w hw
  have hcont : Continuous (fun w => ℓ⁻¹ • (Y (u * ℓ) w).1 - ℓ⁻¹ • c - u • p) := by
    have := hYc.fst
    fun_prop
  have hsub : Function.support (φ 0) ⊆ (fun w => ℓ⁻¹ • (Y (u * ℓ) w).1 - ℓ⁻¹ • c - u • p) ⁻¹' S := by
    intro w' hw'
    refine hsupp (ℓ⁻¹ • (Y (u * ℓ) w').1 - ℓ⁻¹ • c - u • p, (Y (u * ℓ) w').2 - p) ?_
    simp only [frameScale]
    rw [frame_pt hℓ c p u, hconst]
    exact mul_ne_zero (pow_ne_zero _ hℓ.ne') hw'
  exact closure_minimal hsub (hS.preimage hcont) hw

theorem supp_of_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (c p : Pos d) {φ : ℝ → Phase d → ℝ}
    {Y : ℝ → Phase d → Phase d} {u : ℝ}
    (hrep : ∀ x, φ (u * ℓ) x ≠ 0 → ∃ w, φ 0 w ≠ 0 ∧ Y (u * ℓ) w = x) {S : Set (Pos d)}
    (hpos : ∀ w ∈ tsupport (φ 0), ℓ⁻¹ • (Y (u * ℓ) w).1 - ℓ⁻¹ • c - u • p ∈ S) :
    ∀ z, frameScale ℓ c p φ u z ≠ 0 → z.1 ∈ S := by
  intro z hz
  simp only [frameScale] at hz
  obtain ⟨w, hw, hYw⟩ := hrep _ (right_ne_zero_of_mul hz)
  have h := hpos w (subset_tsupport _ hw)
  rw [hYw, inv_smul_smul₀ hℓ.ne'] at h
  have e : z.1 + ℓ⁻¹ • c + u • p - ℓ⁻¹ • c - u • p = z.1 := by abel
  rwa [e] at h

/-- C4 window, CONDITIONAL on `hstab` (RemStability v5). Not a provider. -/
theorem noexit_window_of_stab (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d)
    {G : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hG0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G 0) ∧ HasCompactSupport (G 0) ∧ IsProbDensity (G 0))
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → LaneH.IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ)
    (hstab : ∀ (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (κ : ℝ)
      (f₀ : Phase d → ℝ) (hf₀ : IsProbDensity f₀)
      (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀) (hcpt : HasCompactSupport f₀)
      (a b : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) (f : ℝ → Phase d → ℝ) (hf : IsSmoothRieszSol s κ f₀ a b f)
      (Φ : ℝ → Phase d → Phase d) (hΦ : IsSmoothCharFlow s κ f a b Φ)
      (U : Set (Pos d)) (hU : IsOpen U)
      (hKU : closure {x | ∃ t ∈ Icc a b, ∃ z ∈ tsupport f₀, (Φ t z).1 = x} ⊆ U)
      (χ : Pos d → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχU : tsupport χ ⊆ U)
      (hχc : HasCompactSupport χ)
      (hχ1 : ∃ V : Set (Pos d), IsOpen V ∧
        closure {x | ∃ t ∈ Icc a b, ∃ z ∈ tsupport f₀, (Φ t z).1 = x} ⊆ V ∧ ∀ x ∈ V, χ x = 1)
      (G : ℕ → ℝ → Pos d → Pos d)
      (hGx : ∀ j t, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G j t) U)
      (hGt : ∀ j, ∀ x ∈ U, Continuous (fun t => G j t x))
      (hGbd : ∀ j k : ℕ, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x ∈ U, ‖iteratedFDeriv ℝ k (G j t) x‖ ≤ C)
      (hG : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc a b, ∀ x ∈ U,
        ‖iteratedFDeriv ℝ k (G j t) x‖ < ε),
      (∀ (aj bj : ℕ → ℝ), (∀ j, a ≤ aj j ∧ aj j ≤ 0 ∧ 0 ≤ bj j ∧ bj j ≤ b) →
        ∀ F : ℕ → ℝ → Phase d → ℝ,
        (∀ᶠ j in atTop, IsPerturbedRieszSol s κ (fun t x => χ x • G j t x) f₀ (aj j) (bj j) (F j)) →
        ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc (aj j) (bj j), ∀ z, ∀ i ≤ k,
          ‖iteratedFDeriv ℝ i (F j t) z - iteratedFDeriv ℝ i (f t) z‖ < ε) ∧
      ∀ (aj bj : ℕ → ℝ), (∀ j, a ≤ aj j ∧ aj j ≤ 0 ∧ 0 ≤ bj j ∧ bj j ≤ b) →
        ∀ (F : ℕ → ℝ → Phase d → ℝ) (Ψ : ℕ → ℝ → Phase d → Phase d),
        (∀ᶠ j in atTop, IsPerturbedRieszSol s κ (fun t x => χ x • G j t x) f₀ (aj j) (bj j) (F j)) →
        (∀ᶠ j in atTop, IsSmoothCharFlowExt s κ (fun t x => χ x • G j t x) (F j) (aj j) (bj j) (Ψ j)) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc (aj j) (bj j), ∀ z ∈ tsupport f₀,
          ‖Ψ j t z - Φ t z‖ < ε)
    {D C₀ R₀ r P : ℝ} (hD : 1 / (d : ℝ) < D) (hDs : D < 1 / s) (hC₀ : 0 ≤ C₀) (hR₀ : 0 < R₀)
    (hr : 2 * r ≤ R₀) {A : ℝ} (hA : 0 ≤ A) :
    ∀ δ : ℝ, 0 < δ → ∀ k : ℕ, ∀ᶠ L : ℕ in atTop, ∀ ϖ : Fin L → Pos d × Pos d,
      LaneH.CenterEvent ((L : ℝ) ^ (-D)) C₀ R₀ ϖ → (∀ j, ‖(ϖ j).1‖ ≤ r) → (∀ j, ‖(ϖ j).2‖ ≤ P) →
      ∀ (T₁ T₂ a b : ℝ) (g₀ : Phase d → ℝ) (f : ℝ → Phase d → ℝ) (comp : Fin L → ℝ → Phase d → ℝ)
        (Y : ℝ → Phase d → Phase d),
      T₁ ≤ 0 → 0 ≤ T₂ → -A ≤ T₁ → T₂ ≤ A → a ≤ T₁ * (L : ℝ) ^ (-1 / s) → T₂ * (L : ℝ) ^ (-1 / s) ≤ b →
      IsSmoothRieszSol s 1 g₀ a b f →
      (∀ t ∈ Icc a b, ∀ z, f t z = (1 / (L : ℝ)) * ∑ i, comp i t z) →
      (∀ i t, IsProbDensity (comp i t)) →
      (∀ i t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (comp i t)) →
      (∀ i, Continuous (fun q : ℝ × Phase d => comp i q.1 q.2)) →
      (∀ i, ∀ m N : ℕ, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ z, ∀ i' ≤ m,
        ‖z‖ ^ N * ‖iteratedFDeriv ℝ i' (comp i t) z‖ ≤ C) →
      (∀ i, ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => comp i u z)
        (-(fderiv ℝ (comp i t) z (z.2, rieszFieldSmooth s (f t) z.1))) (Icc a b) t) →
      (∀ i, frameScale ((L : ℝ) ^ (-1 / s)) (ϖ i).1 (ϖ i).2 (comp i) 0 = G 0) →
      Continuous (fun q : ℝ × Phase d => Y q.1 q.2) →
      (∀ i, ∀ t ∈ Icc a b, ∀ w, comp i t (Y t w) = comp i 0 w) →
      (∀ i, ∀ t ∈ Icc a b, ∀ x, comp i t x ≠ 0 → ∃ w, comp i 0 w ≠ 0 ∧ Y t w = x) →
      (∀ i, HasCompactSupport (comp i 0)) →
      ∀ j, ∀ u ∈ Icc T₁ T₂,
        (∀ z, ∀ i ≤ k, ‖iteratedFDeriv ℝ i (frameScale ((L : ℝ) ^ (-1 / s)) (ϖ j).1 (ϖ j).2 (comp j) u) z -
          iteratedFDeriv ℝ i (G u) z‖ < δ) ∧
        ∀ z, frameScale ((L : ℝ) ^ (-1 / s)) (ϖ j).1 (ϖ j).2 (comp j) u z ≠ 0 →
          ∃ w ∈ tsupport (G 0), ‖z - Φ u w‖ < δ := by
  obtain ⟨δ₀, hδ₀, hcore⟩ := noexit_of_stab hd hs hsd hG0 hG hstab hD hDs hC₀ hR₀ hr (P := P) hA
  intro δ hδ k
  obtain ⟨hGu, hΦ⟩ := hG (-A) A (by linarith) hA
  have hΦ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) G (-A) A Φ := hΦ
  set K : Set (Pos d) := closure {x | ∃ t ∈ Icc (-A) A, ∃ w ∈ tsupport (G 0), (Φ t w).1 = x} with hKdef
  have hδ' : 0 < min δ (δ₀ / 2) := lt_min hδ (half_pos hδ₀)
  filter_upwards [hcore (min δ (δ₀ / 2)) hδ' k, eventually_ge_atTop 1] with L hL hL1
  intro ϖ hEv hc hp T₁ T₂ a b g₀ f comp Y hT₁ hT₂ hAT₁ hT₂A haT hTb hfs hsum hpd hsm hcc hdec heq h0 hYc
    hconst hrep hcs
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  set ℓ : ℝ := (L : ℝ) ^ (-1 / s) with hℓdef
  have hℓ : 0 < ℓ := Real.rpow_pos_of_pos hLpos _
  have hmem : ∀ u ∈ Icc T₁ T₂, u * ℓ ∈ Icc a b := fun u hu =>
    ⟨haT.trans (mul_le_mul_of_nonneg_right hu.1 hℓ.le),
      (mul_le_mul_of_nonneg_right hu.2 hℓ.le).trans hTb⟩
  have hYct : ∀ t, Continuous (Y t) := fun t => hYc.comp (continuous_const.prodMk continuous_id)
  -- the core on sub-windows
  have hcoreW : ∀ S₁ S₂ : ℝ, T₁ ≤ S₁ → S₁ ≤ 0 → 0 ≤ S₂ → S₂ ≤ T₂ →
      (∀ i, ∀ u ∈ Icc S₁ S₂, ∀ z, frameScale ℓ (ϖ i).1 (ϖ i).2 (comp i) u z ≠ 0 →
        z.1 ∈ cthickening δ₀ K) →
      ∀ j, ∀ u ∈ Icc S₁ S₂,
        (∀ z, ∀ i ≤ k, ‖iteratedFDeriv ℝ i (frameScale ℓ (ϖ j).1 (ϖ j).2 (comp j) u) z -
          iteratedFDeriv ℝ i (G u) z‖ < min δ (δ₀ / 2)) ∧
        ∀ z, frameScale ℓ (ϖ j).1 (ϖ j).2 (comp j) u z ≠ 0 →
          ∃ w ∈ tsupport (G 0), ‖z - Φ u w‖ < min δ (δ₀ / 2) := by
    intro S₁ S₂ h1 h2 h3 h4 hW
    exact hL ϖ hEv hc hp S₁ S₂ a b g₀ f comp h2 h3 (hAT₁.trans h1) (h4.trans hT₂A)
      (haT.trans (mul_le_mul_of_nonneg_right h1 hℓ.le)) ((mul_le_mul_of_nonneg_right h4 hℓ.le).trans hTb)
      hfs hsum hpd hsm hcc hdec heq h0 hW
  -- positions
  set pos : Fin L → ℝ → Phase d → Pos d := fun i u w =>
    ℓ⁻¹ • (Y (u * ℓ) w).1 - ℓ⁻¹ • (ϖ i).1 - u • (ϖ i).2 with hposdef
  have hpos : ∀ i, Continuous (fun q : ℝ × Phase d => pos i q.1 q.2) := by
    intro i
    have h1 : Continuous (fun q : ℝ × Phase d => Y (q.1 * ℓ) q.2) :=
      hYc.comp ((continuous_fst.mul continuous_const).prodMk continuous_snd)
    have h2 := h1.fst
    simp only [hposdef]
    fun_prop
  -- frame supports at a time of the window, through the positions
  have hsupp : ∀ i, ∀ u ∈ Icc T₁ T₂, ∀ S : Set (Pos d),
      (∀ w ∈ tsupport (comp i 0), pos i u w ∈ S) →
      ∀ z, frameScale ℓ (ϖ i).1 (ϖ i).2 (comp i) u z ≠ 0 → z.1 ∈ S := fun i u hu S hS =>
    supp_of_pos hℓ (ϖ i).1 (ϖ i).2 (hrep i _ (hmem u hu)) hS
  have hposS : ∀ i, ∀ u ∈ Icc T₁ T₂, ∀ S : Set (Pos d), IsClosed S →
      (∀ z, frameScale ℓ (ϖ i).1 (ϖ i).2 (comp i) u z ≠ 0 → z.1 ∈ S) →
      ∀ w ∈ tsupport (comp i 0), pos i u w ∈ S := fun i u hu S hSc hS =>
    pos_of_supp hℓ (ϖ i).1 (ϖ i).2 (hYct _) (hconst i _ (hmem u hu)) hSc hS
  -- the reference positions lie in `K`
  have hKmem : ∀ u ∈ Icc (-A) A, ∀ w ∈ tsupport (G 0), (Φ u w).1 ∈ K := fun u hu w hw =>
    subset_closure ⟨u, hu, w, hw, rfl⟩
  have hu0 : (0 : ℝ) ∈ Icc T₁ T₂ := ⟨hT₁, hT₂⟩
  have h0pos : ∀ i, ∀ w ∈ tsupport (comp i 0), pos i 0 w ∈ thickening δ₀ K := by
    intro i w hw
    refine self_subset_thickening hδ₀ K (hposS i 0 hu0 K isClosed_closure (fun z hz => ?_) w hw)
    rw [h0 i] at hz
    have h00 : (0 : ℝ) ∈ Icc (-A) A := ⟨by linarith, hA⟩
    have := hKmem 0 h00 z (subset_tsupport _ hz)
    rwa [hΦ'.1 z] at this
  -- no exit
  have hnoexit := first_exit pos hpos (fun i => tsupport (comp i 0)) (fun i => hcs i) hT₁ hT₂ h0pos
    (fun S₁ S₂ h1 h2 h3 h4 hW i u hu w hw => by
      have hu' : u ∈ Icc T₁ T₂ := ⟨h1.trans hu.1, hu.2.trans h4⟩
      have hC := hcoreW S₁ S₂ h1 h2 h3 h4 (fun i' u' hu' => hsupp i' u'
        ⟨h1.trans hu'.1, hu'.2.trans h4⟩ _ (hW i' u' hu')) i u hu
      refine cthickening_subset_thickening' hδ₀ (half_lt_self hδ₀) K
        (hposS i u hu' _ isClosed_cthickening (fun z hz => ?_) w hw)
      obtain ⟨w', hw', hzw⟩ := hC.2 z hz
      have hAu : u ∈ Icc (-A) A := ⟨hAT₁.trans hu'.1, hu'.2.trans hT₂A⟩
      refine mem_cthickening_of_dist_le z.1 (Φ u w').1 (δ₀ / 2) K (hKmem u hAu w' hw') ?_
      calc dist z.1 (Φ u w').1 ≤ dist z (Φ u w') := by rw [Prod.dist_eq]; exact le_max_left _ _
        _ = ‖z - Φ u w'‖ := dist_eq_norm _ _
        _ ≤ δ₀ / 2 := hzw.le.trans (min_le_right _ _))
  intro j u hu
  have hC := hcoreW T₁ T₂ le_rfl hT₁ hT₂ le_rfl (fun i u' hu' => hsupp i u' hu' _
    (fun w hw => thickening_subset_cthickening _ _ (hnoexit i u' hu' w hw))) j u hu
  refine ⟨fun z i hi => (hC.1 z i hi).trans_le (min_le_left _ _), fun z hz => ?_⟩
  obtain ⟨w, hw, h⟩ := hC.2 z hz
  exact ⟨w, hw, h.trans_le (min_le_left _ _)⟩

end KineticRiesz.Impl.LaneH.G4b
