module

public import KineticRiesz.Impl.LaneH.G4b.ContBounds
public import KineticRiesz.Impl.LaneH.G4b.CompSmooth
public import KineticRiesz.Impl.LaneH.G4b.Cutoff
public import KineticRiesz.Impl.LaneH.RemStab.Gronwall

/-! # Lane H CONDITIONAL helper: lem:gavg node G4b-6 (components, closeness and support: IdealMajorant fields 3-6)

Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C. `idealComp_of_stab` is CONDITIONAL on `hstab`
(RemStability v5, byte-copied from the G4b interface v2): a distinct name, never a provider, no closure count.
Consumer: the assembly of `idealMajorant_of_local_stab`. Source: eq:ideal, l.7726-7734 (closeness, support), l.7764-7765
(summation), proof l.7736-7766.
For every `δ > 0`, eventually in `L`, for every centre configuration of the event and EVERY solution `f` on `[-h,h]`
(`h = Aℓ`), the components `comp_j(t) = g_j ∘ Yi t` along the total flow (`comp_transport`) sum to `f`, are probability
densities, and in the frame are `δ`-close to `G u` (sup norm) with supports `δ`-close to `tsupport (G u)`
(`noexit_window_of_stab` on the window `[-A,A]`, `k = 0`, i.e. V1: the window lies in the existence interval).
* `flow_continuous` (unconditional): a flow of a uniformly Lipschitz time-dependent field has continuous time slices
  (Gronwall, staged `RemStab.traj_dist_le`), used for `ref_tsupport` (`Φ u (tsupport (G 0)) ⊆ tsupport (G u)`).
* `frameScale_eval`: `frameScale` at the frame point of `(ℓ y, v)`. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.G4b

open Set MeasureTheory Filter Topology Metric KineticRiesz KineticRiesz.Impl.LaneH.RemStab
open scoped NNReal

variable {d : ℕ}

theorem flow_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : ℝ → E → E} {K : ℝ≥0}
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hV : ∀ t ∈ Icc a b, LipschitzWith K (V t)) {Φ : ℝ → E → E}
    (hΦ : ∀ z, ∀ t ∈ Icc a b, HasDerivWithinAt (fun u => Φ u z) (V t (Φ t z)) (Icc a b) t)
    (h0 : ∀ z, Φ 0 z = z) : ∀ t ∈ Icc a b, Continuous (Φ t) := by
  intro t ht
  refine (LipschitzWith.of_dist_le' (K := 1 + K * |t| * Real.exp (K * |t|)) fun z z' => ?_).continuous
  have key := traj_dist_le (V := V) (W := fun u y => V u (y - (z - z'))) (K := K) (δ := K * ‖z - z'‖)
    (φ := fun u => Φ u z) (ψ := fun u => Φ u z' + (z - z')) ha hb hV (hΦ z)
    (fun u hu => by simpa using (hΦ z' u hu).add_const (z - z'))
    (fun u hu => by
      simp only [add_sub_cancel_right]
      have := (hV u hu).dist_le_mul (Φ u z') (Φ u z' + (z - z'))
      rw [dist_eq_norm, dist_eq_norm, sub_add_cancel_left, norm_neg] at this
      exact this)
    (by simp [h0]) t ht
  have hg := gronwallBound_zero_le K.2 (mul_nonneg K.2 (norm_nonneg (z - z'))) (abs_nonneg t)
  have hk : ‖(Φ t z' + (z - z')) - Φ t z‖ ≤ K * ‖z - z'‖ * |t| * Real.exp (K * |t|) := key.trans hg
  have e : Φ t z - Φ t z' = (z - z') - ((Φ t z' + (z - z')) - Φ t z) := by abel
  rw [dist_eq_norm, dist_eq_norm, e]
  calc ‖(z - z') - ((Φ t z' + (z - z')) - Φ t z)‖ ≤ ‖z - z'‖ + ‖(Φ t z' + (z - z')) - Φ t z‖ :=
        norm_sub_le _ _
    _ ≤ ‖z - z'‖ + K * ‖z - z'‖ * |t| * Real.exp (K * |t|) := add_le_add le_rfl hk
    _ = (1 + K * |t| * Real.exp (K * |t|)) * ‖z - z'‖ := by ring

theorem frameScale_eval {ℓ : ℝ} (c p : Pos d) (φ : ℝ → Phase d → ℝ) (u : ℝ) (y v : Pos d) :
    frameScale ℓ c p φ u ((y - ℓ⁻¹ • c - u • p, v - p) : Phase d) = ℓ ^ d * φ (u * ℓ) (ℓ • y, v) := by
  have e1 : y - ℓ⁻¹ • c - u • p + ℓ⁻¹ • c + u • p = y := by abel
  simp only [frameScale]
  rw [e1, sub_add_cancel]

theorem norm_iteratedFDeriv_zero_sub (φ ψ : Phase d → ℝ) (y : Phase d) :
    ‖iteratedFDeriv ℝ 0 φ y - iteratedFDeriv ℝ 0 ψ y‖ = |φ y - ψ y| := by
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
  simp only [Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]

/-- G4b-6, CONDITIONAL on `hstab` (RemStability v5). Not a provider. -/
theorem idealComp_of_stab (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d)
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
    (hr : 2 * r ≤ R₀) {A : ℝ} (hA : 0 < A) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ L : ℕ in atTop, ∀ ϖ : Fin L → Pos d × Pos d,
      LaneH.CenterEvent ((L : ℝ) ^ (-D)) C₀ R₀ ϖ → (∀ j, ‖(ϖ j).1‖ ≤ r) → (∀ j, ‖(ϖ j).2‖ ≤ P) →
      ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 (LaneH.gZero (G 0) ((L : ℝ) ^ (-1 / s)) ϖ)
        (-(A * (L : ℝ) ^ (-1 / s))) (A * (L : ℝ) ^ (-1 / s)) f →
      ∃ comp : Fin L → ℝ → Phase d → ℝ,
        (∀ t ∈ Icc (-(A * (L : ℝ) ^ (-1 / s))) (A * (L : ℝ) ^ (-1 / s)), ∀ z,
          f t z = (1 / (L : ℝ)) * ∑ j, comp j t z) ∧
        (∀ j, ∀ t ∈ Icc (-(A * (L : ℝ) ^ (-1 / s))) (A * (L : ℝ) ^ (-1 / s)), IsProbDensity (comp j t)) ∧
        (∀ j, ∀ u ∈ Icc (-A) A, ∀ (y v : Pos d),
          |((L : ℝ) ^ (-1 / s)) ^ d * comp j (u * (L : ℝ) ^ (-1 / s)) ((L : ℝ) ^ (-1 / s) • y, v) -
            G u (y - ((L : ℝ) ^ (-1 / s))⁻¹ • (ϖ j).1 - u • (ϖ j).2, v - (ϖ j).2)| ≤ δ) ∧
        (∀ j, ∀ u ∈ Icc (-A) A, ∀ (y v : Pos d),
          comp j (u * (L : ℝ) ^ (-1 / s)) ((L : ℝ) ^ (-1 / s) • y, v) ≠ 0 →
          ∃ w ∈ tsupport (G u),
            ‖((y - ((L : ℝ) ^ (-1 / s))⁻¹ • (ϖ j).1 - u • (ϖ j).2, v - (ϖ j).2) : Phase d) - w‖ ≤ δ) := by
  have hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs, hsd⟩
  obtain ⟨hGu, hΦ⟩ := hG (-A) A (by linarith) hA.le
  have hGsol : IsSmoothRieszSol s 1 (G 0) (-A) A G := hGu.1
  have hΦ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) G (-A) A Φ := hΦ
  have h0A : (0 : ℝ) ∈ Icc (-A) A := ⟨by linarith, hA.le⟩
  obtain ⟨K, hK, -⟩ := RemStab.perturbed_phaseField hs' (RemStab.perturbed_of_smooth hGsol)
    (H := fun _ _ => (0 : Pos d)) (KH := 0) (fun _ _ => LipschitzWith.const 0)
    (fun _ => continuousOn_const)
  have hΦc : ∀ u ∈ Icc (-A) A, Continuous (Φ u) :=
    flow_continuous (V := fun t (z : Phase d) =>
      (z.2, (1 : ℝ) • rieszFieldSmooth s (G t) z.1 + (fun _ _ => (0 : Pos d)) t z.1))
      (by linarith) hA.le hK (fun z t ht => hΦ'.2 z t ht) hΦ'.1
  intro δ hδ
  filter_upwards [noexit_window_of_stab hd hs hsd hG0 hG hstab hD hDs hC₀ hR₀ hr (P := P) hA.le δ hδ 0,
    eventually_ge_atTop 1] with L hL hL1
  intro ϖ hEv hc hp f hf
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hℓ : 0 < (L : ℝ) ^ (-1 / s) := Real.rpow_pos_of_pos hLpos _
  generalize hℓdef : (L : ℝ) ^ (-1 / s) = ℓ at hℓ hL hf ⊢
  have hAℓ : 0 < A * ℓ := mul_pos hA hℓ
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
      (by linarith) (by linarith) hAℓ.le hf
  have hYe : IsSmoothCharFlowExt s 1 (fun _ _ => 0) f (-(A * ℓ)) (A * ℓ) Y := hYflow
  have hY0 : ∀ z, Yi 0 z = z := fun z => by
    have h := (hinv 0).1 z
    rwa [hYe.1 z] at h
  have hcomp0 : ∀ i, (fun z => gc i (Yi 0 z)) = gc i := fun i => funext fun z => by rw [hY0]
  have hWin := hL ϖ hEv hc hp (-A) A (-(A * ℓ)) (A * ℓ) _ f (fun i t z => gc i (Yi t z)) Y
    (by linarith) hA.le le_rfl le_rfl (le_of_eq (neg_mul A ℓ).symm) le_rfl
    hf hsum (fun i => (hcomp i).1) (fun i => (hcomp i).2.1) (fun i => (hcomp i).2.2.1)
    (fun i => (hcomp i).2.2.2.1) (fun i => (hcomp i).2.2.2.2)
    (fun i => frameScale_packet_zero hℓ (G 0) (ϖ i).1 (ϖ i).2 (hcomp0 i)) hYc
    (fun i t _ w => by show gc i (Yi t (Y t w)) = gc i (Yi 0 w); rw [(hinv t).1 w, hY0])
    (fun i t _ x hx => ⟨Yi t x, by show gc i (Yi 0 (Yi t x)) ≠ 0; rw [hY0]; exact hx, (hinv t).2 x⟩)
    (fun i => by show HasCompactSupport (fun z => gc i (Yi 0 z)); rw [hcomp0 i]; exact hgcK i)
  refine ⟨fun i t z => gc i (Yi t z), hsum, fun j t _ => (hcomp j).1 t, ?_, ?_⟩
  · intro j u hu y v
    have h := (hWin j u hu).1 ((y - ℓ⁻¹ • (ϖ j).1 - u • (ϖ j).2, v - (ϖ j).2)) 0 le_rfl
    rw [norm_iteratedFDeriv_zero_sub, frameScale_eval] at h
    exact h.le
  · intro j u hu y v hne
    have hne' : frameScale ℓ (ϖ j).1 (ϖ j).2 (fun t z => gc j (Yi t z)) u
        ((y - ℓ⁻¹ • (ϖ j).1 - u • (ϖ j).2, v - (ϖ j).2)) ≠ 0 := by
      rw [frameScale_eval]
      exact mul_ne_zero (pow_ne_zero _ hℓ.ne') hne
    obtain ⟨w, hw, hyw⟩ := (hWin j u hu).2 _ hne'
    exact ⟨Φ u w, ref_tsupport hGsol hΦ h0A hΦc u hu w hw, hyw.le⟩

end KineticRiesz.Impl.LaneH.G4b
