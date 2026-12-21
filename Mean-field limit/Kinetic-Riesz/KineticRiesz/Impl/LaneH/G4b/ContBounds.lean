module

public import KineticRiesz.Impl.LaneH.G4b.ExitWindow
public import KineticRiesz.Impl.LaneH.G4b.ContStatic
public import KineticRiesz.Impl.LaneH.G4b.CompSmooth
public import KineticRiesz.Impl.LaneH.G4b.Cutoff

/-! # Lane H CONDITIONAL helper: lem:gavg node G4b-5(b) (uniform bounds for the continuation criterion)

Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C. CONDITIONAL on `hstab` (RemStability v5, byte-copied from
the G4b interface v2): a distinct name, never a provider, no closure count. Consumer: G4b-5(c) (continuation with
lem_local (5), `hloc5`) and the assembly of `idealMajorant_of_local_stab`.
Source: l.7736-7766 ("The uniform field estimates and the remark exclude such an exit", continuation on `[-h,h]`).
Route (CHECKPOINT R8, C's V1): `noexit_window_of_stab` at `δ = 1`, `k = 7`, applied on the window
`[a/ℓ, b/ℓ] ⊆ [-A,A]` of ANY solution on `[a,b] ∋ 0` (so the window lies in the existence interval), gives every frame
component within `1` of `G u` in `C^7` and its support within `1` of `Φ u (tsupport (G 0))`. Reading the total solution
back from the frames (`ContStatic.eq_frame`, `bounds_of_frame`; field bound = lane D's staged FieldQuant, provenance
in ContStatic) gives one support radius `R` and one `C^6` field bound `B`, for all such `a, b, f, t`, which depend only
on `L, ϖ` (and the fixed data). `a = b = 0` (no component flow) is read off `g⁰` directly.
* `frameScale_packet_zero`: the frame of a packet at `u = 0` is `G 0`.
* `contBounds_of_stab` (CONDITIONAL). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.G4b

open Set MeasureTheory Filter Topology Metric KineticRiesz KineticRiesz.Impl.LaneH.RemStab

variable {d : ℕ}

theorem frameScale_packet_zero {ℓ : ℝ} (hℓ : 0 < ℓ) (G0 : Phase d → ℝ) (c p : Pos d) {φ : ℝ → Phase d → ℝ}
    (hφ : φ 0 = fun z => ℓ ^ (-(d : ℝ)) * G0 (ℓ⁻¹ • (z.1 - c), z.2 - p)) :
    frameScale ℓ c p φ 0 = G0 := by
  funext y
  simp only [frameScale, zero_mul, zero_smul, add_zero]
  rw [hφ]
  have e : ℓ • (y.1 + ℓ⁻¹ • c) - c = ℓ • y.1 := by
    rw [smul_add, smul_inv_smul₀ hℓ.ne']; abel
  simp only
  rw [e, inv_smul_smul₀ hℓ.ne', add_sub_cancel_right, ← mul_assoc, Real.rpow_neg hℓ.le, Real.rpow_natCast,
    mul_inv_cancel₀ (pow_ne_zero _ hℓ.ne'), one_mul]

/-- G4b-5(b), CONDITIONAL on `hstab` (RemStability v5). Not a provider. -/
theorem contBounds_of_stab (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d)
    {G : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hG0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G 0) ∧ HasCompactSupport (G 0) ∧ IsProbDensity (G 0))
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → LaneH.IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ)
    (hM : ∃ M : ℝ, ∀ z ∈ tsupport (G 0), ∀ t, ‖(Φ t z).2‖ ≤ M)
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
    ∀ᶠ L : ℕ in atTop, ∀ ϖ : Fin L → Pos d × Pos d,
      LaneH.CenterEvent ((L : ℝ) ^ (-D)) C₀ R₀ ϖ → (∀ j, ‖(ϖ j).1‖ ≤ r) → (∀ j, ‖(ϖ j).2‖ ≤ P) →
      ∃ R B : ℝ, ∀ (a b : ℝ) (f : ℝ → Phase d → ℝ), a ≤ 0 → 0 ≤ b →
        -(A * (L : ℝ) ^ (-1 / s)) ≤ a → b ≤ A * (L : ℝ) ^ (-1 / s) →
        IsSmoothRieszSol s 1 (LaneH.gZero (G 0) ((L : ℝ) ^ (-1 / s)) ϖ) a b f →
        ∀ t ∈ Icc a b, tsupport (f t) ⊆ closedBall 0 R ∧
          ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B := by
  have hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs, hsd⟩
  obtain ⟨K, -, hK⟩ := bounds_of_frame (d := d) hs'
  obtain ⟨hGu, hΦ⟩ := hG (-A) A (by linarith) hA
  have hGsol : IsSmoothRieszSol s 1 (G 0) (-A) A G := hGu.1
  have hGe : IsSmoothRieszSolExt s 1 (fun _ _ => 0) (G 0) (-A) A G := hGsol
  have hΦ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) G (-A) A Φ := hΦ
  obtain ⟨CG, hCG⟩ := hGe.decay 7 0
  obtain ⟨Mv, hMv⟩ := hM
  obtain ⟨RK, hRK⟩ := isBounded_iff_forall_norm_le.1
    (isCompact_refSupport hs' hGsol hG0.2.1 (by linarith) hA hΦ).isBounded
  have hGbd : ∀ u ∈ Icc (-A) A, ∀ j ≤ 7, ∀ y, ‖iteratedFDeriv ℝ j (G u) y‖ ≤ max CG 0 := by
    intro u hu j hj y
    have h := hCG u hu y j hj
    rw [pow_zero, one_mul] at h
    exact h.trans (le_max_left _ _)
  have hKpt : ∀ u ∈ Icc (-A) A, ∀ w ∈ tsupport (G 0), ‖(Φ u w).1‖ ≤ max RK 0 := fun u hu w hw =>
    (hRK _ (subset_closure ⟨u, hu, w, hw, rfl⟩)).trans (le_max_left _ _)
  have h0A : (0 : ℝ) ∈ Icc (-A) A := ⟨by linarith, hA⟩
  filter_upwards [noexit_window_of_stab hd hs hsd hG0 hG hstab hD hDs hC₀ hR₀ hr (P := P) hA 1 one_pos 7,
    eventually_ge_atTop 1] with L hL hL1
  intro ϖ hEv hc hp
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hℓ : 0 < (L : ℝ) ^ (-1 / s) := Real.rpow_pos_of_pos hLpos _
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hc ⟨0, hL1⟩)
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hp ⟨0, hL1⟩)
  generalize hℓdef : (L : ℝ) ^ (-1 / s) = ℓ at hℓ hL ⊢
  refine ⟨ℓ * (max RK 0 + 1) + r + A * ℓ * P + ((max Mv 0 + 1) + P),
    K * ((ℓ ^ d)⁻¹ * (ℓ⁻¹ + 1) ^ 7 * (max CG 0 + 1) *
      volume.real (closedBall (0 : Pos d) (ℓ * (max RK 0 + 1) + r + A * ℓ * P + ((max Mv 0 + 1) + P))) *
      (1 + (ℓ * (max RK 0 + 1) + r + A * ℓ * P + ((max Mv 0 + 1) + P))) ^ ((d : ℝ) + 2)),
    fun a b f ha hb haA hbA hf t ht => ?_⟩
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) (LaneH.gZero (G 0) ℓ ϖ) a b f := hf
  have htA : |t| ≤ A * ℓ := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hφs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f t) :=
    KineticRiesz.Impl.LaneD.SpatialDecay.contDiff_slice ht hf'.smooth
  have hφd : ∀ k L' : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L' * ‖iteratedFDeriv ℝ k (f t) z‖ ≤ C := fun k L' => by
    obtain ⟨C, hC⟩ := hf'.decay k L'
    exact ⟨C, fun z => hC t ht z k le_rfl⟩
  have hBnd := hK (L := L) hℓ ϖ
  have hR1 : (0 : ℝ) ≤ max RK 0 + 1 := by positivity
  have hR2 : (0 : ℝ) ≤ max Mv 0 + 1 := by positivity
  have hMψ : (0 : ℝ) ≤ max CG 0 + 1 := by positivity
  rcases eq_or_lt_of_le (ha.trans hb) with hab | hab
  · -- `a = b = 0`: `f 0 = g⁰`, frame profiles `G 0`
    have ht0 : t = 0 := by
      have h1 := ht.1; have h2 := ht.2
      linarith
    refine hBnd (fun _ => G 0) t r P A (max CG 0 + 1) (max RK 0 + 1) (max Mv 0 + 1) (fun _ => hG0.1) hMψ
      (fun _ j hj y => (hGbd 0 h0A j hj y).trans (by linarith)) hR1 hR2 (fun _ y hy => ?_) hr0 hP0 hA hc hp htA
      (f t) hφs hφd (fun z => ?_)
    · have hy' := subset_tsupport _ hy
      have h1 := hKpt 0 h0A y hy'
      have h2 := hMv y hy' 0
      rw [hΦ'.1 y] at h1 h2
      exact ⟨by linarith [le_max_left RK 0], by linarith [le_max_left Mv 0]⟩
    · rw [ht0, hf'.initial]
      simp only [LaneH.gZero]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := eq_frame hℓ (ϖ i).1 (ϖ i).2
        (fun _ z => ℓ ^ (-(d : ℝ)) * G 0 (ℓ⁻¹ • (z.1 - (ϖ i).1), z.2 - (ϖ i).2))
        0 z
      rw [zero_div, frameScale_packet_zero hℓ (G 0) (ϖ i).1 (ϖ i).2 rfl] at h
      exact h
  · -- `a < b`: components along the total flow
    set gc : Fin L → Phase d → ℝ := fun j z => ℓ ^ (-(d : ℝ)) * G 0 (ℓ⁻¹ • (z.1 - (ϖ j).1), z.2 - (ϖ j).2)
      with hgcdef
    have hgcK : ∀ j, HasCompactSupport (gc j) := by
      intro j
      refine HasCompactSupport.intro
        (K := (fun w : Phase d => (ℓ • w.1 + (ϖ j).1, w.2 + (ϖ j).2)) '' tsupport (G 0))
        (hG0.2.1.isCompact.image (by fun_prop)) fun z hz => ?_
      by_contra hne
      apply hz
      refine ⟨(ℓ⁻¹ • (z.1 - (ϖ j).1), z.2 - (ϖ j).2), subset_tsupport _ ?_, ?_⟩
      · intro h0
        apply hne
        show ℓ ^ (-(d : ℝ)) * G 0 (ℓ⁻¹ • (z.1 - (ϖ j).1), z.2 - (ϖ j).2) = 0
        rw [h0, mul_zero]
      · simp only [smul_inv_smul₀ hℓ.ne', sub_add_cancel, Prod.mk.eta]
    have hgcs : ∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gc j) := fun j =>
      contDiff_const.mul (hG0.1.comp (((contDiff_fst.sub contDiff_const).const_smul ℓ⁻¹).prodMk
        (contDiff_snd.sub contDiff_const)))
    obtain ⟨Y, Yi, hYc, -, hinv, -, hYflow, -, hsum, hcomp⟩ :=
      comp_transport hs' (gc := gc) (fun z => rfl) (fun j => isProbDensity_packet hG0.2.2 hℓ (ϖ j)) hgcs hgcK
        hab ha hb hf
    have hYe : IsSmoothCharFlowExt s 1 (fun _ _ => 0) f a b Y := hYflow
    have hY0 : ∀ z, Yi 0 z = z := fun z => by
      have h := (hinv 0).1 z
      rwa [hYe.1 z] at h
    have hcomp0 : ∀ i, (fun z => gc i (Yi 0 z)) = gc i := fun i => funext fun z => by rw [hY0]
    have hWin := hL ϖ hEv hc hp (a / ℓ) (b / ℓ) a b _ f (fun i t z => gc i (Yi t z)) Y
      (div_nonpos_of_nonpos_of_nonneg ha hℓ.le) (div_nonneg hb hℓ.le)
      (by rw [le_div_iff₀ hℓ]; linarith) (by rw [div_le_iff₀ hℓ]; linarith)
      (by rw [div_mul_cancel₀ _ hℓ.ne']) (by rw [div_mul_cancel₀ _ hℓ.ne'])
      hf hsum (fun i => (hcomp i).1) (fun i => (hcomp i).2.1) (fun i => (hcomp i).2.2.1)
      (fun i => (hcomp i).2.2.2.1) (fun i => (hcomp i).2.2.2.2)
      (fun i => frameScale_packet_zero hℓ (G 0) (ϖ i).1 (ϖ i).2 (hcomp0 i)) hYc
      (fun i t _ w => by show gc i (Yi t (Y t w)) = gc i (Yi 0 w); rw [(hinv t).1 w, hY0])
      (fun i t _ x hx => ⟨Yi t x, by show gc i (Yi 0 (Yi t x)) ≠ 0; rw [hY0]; exact hx, (hinv t).2 x⟩)
      (fun i => by show HasCompactSupport (fun z => gc i (Yi 0 z)); rw [hcomp0 i]; exact hgcK i)
    have hu : t / ℓ ∈ Icc (a / ℓ) (b / ℓ) :=
      ⟨div_le_div_of_nonneg_right ht.1 hℓ.le, div_le_div_of_nonneg_right ht.2 hℓ.le⟩
    have huA : t / ℓ ∈ Icc (-A) A := by
      have h' : |t / ℓ| ≤ A := by
        rw [abs_div, abs_of_pos hℓ, div_le_iff₀ hℓ]; exact htA
      exact abs_le.1 h'
    refine hBnd (fun i => frameScale ℓ (ϖ i).1 (ϖ i).2 (fun t z => gc i (Yi t z)) (t / ℓ)) t r P A
      (max CG 0 + 1) (max RK 0 + 1) (max Mv 0 + 1) (fun i => ?_) hMψ (fun i j hj y => ?_) hR1 hR2
      (fun i y hy => ?_) hr0 hP0 hA hc hp htA (f t) hφs hφd (fun z => ?_)
    · rw [frameScale_eq_affine hℓ]
      exact contDiff_const.mul (((hcomp i).2.1 _).comp ((frameLm ℓ).contDiff.add contDiff_const))
    · have h1 := (hWin i (t / ℓ) hu).1 y j hj
      have h2 := hGbd (t / ℓ) huA j hj y
      calc ‖iteratedFDeriv ℝ j (frameScale ℓ (ϖ i).1 (ϖ i).2 (fun t z => gc i (Yi t z)) (t / ℓ)) y‖
          = ‖(iteratedFDeriv ℝ j (frameScale ℓ (ϖ i).1 (ϖ i).2 (fun t z => gc i (Yi t z)) (t / ℓ)) y -
              iteratedFDeriv ℝ j (G (t / ℓ)) y) + iteratedFDeriv ℝ j (G (t / ℓ)) y‖ := by
            rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
        _ ≤ 1 + max CG 0 := add_le_add h1.le h2
        _ = max CG 0 + 1 := add_comm _ _
    · obtain ⟨w, hw, hyw⟩ := (hWin i (t / ℓ) hu).2 y hy
      have h1 := hKpt (t / ℓ) huA w hw
      have h2 := hMv w hw (t / ℓ)
      have hn1 : ‖(y - Φ (t / ℓ) w).1‖ ≤ ‖y - Φ (t / ℓ) w‖ := norm_fst_le _
      have hn2 : ‖(y - Φ (t / ℓ) w).2‖ ≤ ‖y - Φ (t / ℓ) w‖ := norm_snd_le _
      have e1 : y.1 = (y - Φ (t / ℓ) w).1 + (Φ (t / ℓ) w).1 := by simp
      have e2 : y.2 = (y - Φ (t / ℓ) w).2 + (Φ (t / ℓ) w).2 := by simp
      constructor
      · rw [e1]
        exact (norm_add_le _ _).trans (by linarith [le_max_left RK 0])
      · rw [e2]
        exact (norm_add_le _ _).trans (by linarith [le_max_left Mv 0])
    · rw [hsum t ht z]
      congr 1
      exact Finset.sum_congr rfl fun i _ => eq_frame hℓ (ϖ i).1 (ϖ i).2 (fun t z => gc i (Yi t z)) t z

end KineticRiesz.Impl.LaneH.G4b
