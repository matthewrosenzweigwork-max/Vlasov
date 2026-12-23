module

public import KineticRiesz.Impl.LaneA.LocalSupport
public import KineticRiesz.Impl.LaneD.FieldPackage
public import KineticRiesz.Impl.LaneD.TimeCont
public import KineticRiesz.Impl.LaneD.LocalKappaFree
public import KineticRiesz.Frozen.Shared.IsSmoothCharFlow
public import KineticRiesz.Frozen.Shared.IsSmoothRieszSol
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# lem:local, node L6 (κ → 0), part F: characteristics of one solution (lane F)

Source: proof of lem:local, l.9807-9811. Route PRD-21 (RD-L6).

The setting is a solution `f` on `[a, b]` with `a < b`. The field is extended to all times by
clamping, as in `extField`. The kinetic field is `kinF κ F t (x, v) = (v, κ F t x)`, and `Y` is a
global flow of it (A's `IsGFlow`).

- `charFlow_of_gflow`: `Y` is an `IsSmoothCharFlow` of `f` on `[a, b]`.
- `charFlow_unique`: every `IsSmoothCharFlow` of a solution `f'` that has the same field on
  `[a, b]` equals `Y` on `[a, b]`. This is G's condition (b), uniqueness of the characteristic ODE.
- `sol_eq_comp_inv`: `f t z = g (K_t t z)`, where `K_t` is the flow of the reflected field
  `reflF (kinF κ F) t`. A shows that `K_t t` inverts `Y t`. This is G's condition (c).
- `gflow_free_close` and `inv_free_close` give the order-0 closeness:
  `‖Y t z - freeFlow t z‖ ≤ |κ| B (T + T²)` and `‖K_t t z - freeFlow (-t) z‖ ≤ |κ| B (T + T²)`
  whenever `‖F‖ ≤ B` and `|t| ≤ T`.

Proof-internal helpers; no frozen statement.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneD.LocalKappa

open Set MeasureTheory Filter Topology
open scoped NNReal
open KineticRiesz KineticRiesz.LaneA.LocalFlow KineticRiesz.LaneA.LocalUniq

variable {d : ℕ}

/-- The field of a solution on `[a, b]`, extended to all times by clamping. -/
@[expose] noncomputable def extField (s : ℝ) {a b : ℝ} (hab : a ≤ b) (f : ℝ → Phase d → ℝ) :
    ℝ → Pos d → Pos d :=
  fun t => rieszFieldSmooth s (f (projIcc a b hab t))

/-- The kinetic field `(x, v) ↦ (v, κ F t x)`. -/
@[expose] def kinF (κ : ℝ) (F : ℝ → Pos d → Pos d) : ℝ → Phase d → Phase d :=
  fun t p => (p.2, κ • F t p.1)

theorem extField_of_mem (s : ℝ) {a b : ℝ} (hab : a ≤ b) (f : ℝ → Phase d → ℝ) {t : ℝ}
    (ht : t ∈ Icc a b) : extField s hab f t = rieszFieldSmooth s (f t) := by
  simp only [extField, projIcc_of_mem hab ht]

theorem extField_eq (s : ℝ) {a b : ℝ} (hab : a ≤ b) (f : ℝ → Phase d → ℝ) (t : ℝ) :
    ∃ t' ∈ Icc a b, extField s hab f t = rieszFieldSmooth s (f t') :=
  ⟨projIcc a b hab t, (projIcc a b hab t).2, rfl⟩

/-- The extended field of a solution is jointly `C^∞` with all derivatives bounded. -/
theorem extField_reg {s κ a b : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hab : a < b)
    {g : Phase d → ℝ} {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s κ g a b f) :
    IsJC (extField s hab.le f) ∧
      ∀ j : ℕ, ∃ C : ℝ, ∀ t x, ‖iteratedFDeriv ℝ j (extField s hab.le f t) x‖ ≤ C := by
  have hf' : IsSmoothRieszSolExt s κ (fun _ _ => 0) g a b f := hf
  have hsl : ∀ i : Icc a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f i) := fun i => by
    have := hf'.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (s := univ)
      (fun z _ => (show ((i : ℝ), z) ∈ Icc a b ×ˢ (univ : Set (Phase d)) from ⟨i.2, mem_univ z⟩))
    exact contDiffOn_univ.1 this
  have hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ (i : Icc a b) z,
      ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f i) z‖ ≤ C := fun k L => by
    obtain ⟨C, hC⟩ := hf'.decay k L
    exact ⟨C, fun i z => hC i i.2 z k le_rfl⟩
  refine ⟨⟨fun t => KineticRiesz.Impl.LaneD.FieldPackage.contDiff_rieszFieldSmooth hs hsl hdec
      (projIcc a b hab.le t), fun j =>
    KineticRiesz.Impl.LaneD.TimeCont.continuous_iteratedFDeriv_rieszFieldSmooth_projIcc hs hab
      hf'.smooth hf'.decay j⟩, fun j => ?_⟩
  obtain ⟨B, hB⟩ := KineticRiesz.Impl.LaneD.FieldPackage.bdd_iteratedFDeriv_rieszFieldSmooth
    hs hsl hdec j
  exact ⟨B, fun t x => hB _ x⟩

theorem kinF_bdd {F : ℝ → Pos d → Pos d} (hF : IsJC F)
    (hFb : ∀ j : ℕ, ∃ C : ℝ, ∀ t x, ‖iteratedFDeriv ℝ j (F t) x‖ ≤ C) (κ : ℝ) :
    IsSmoothBddField (kinF κ F) :=
  kin_isSmoothBddField hF hFb κ

theorem kinF_continuous {F : ℝ → Pos d → Pos d} (hFc : Continuous (fun p : ℝ × Pos d => F p.1 p.2))
    (κ : ℝ) : Continuous (fun p : ℝ × Phase d => kinF κ F p.1 p.2) :=
  continuous_snd.snd.prodMk ((hFc.comp (continuous_fst.prodMk continuous_snd.fst)).const_smul κ)

theorem kinF_lipschitz {F : ℝ → Pos d → Pos d} (hF : IsJC F)
    (hFb : ∀ j : ℕ, ∃ C : ℝ, ∀ t x, ‖iteratedFDeriv ℝ j (F t) x‖ ≤ C) (κ : ℝ) :
    ∃ K : ℝ≥0, ∀ t, LipschitzWith K (kinF κ F t) := by
  have hH := kinF_bdd hF hFb κ
  obtain ⟨C, hC⟩ := hH.2.2 1 le_rfl
  refine ⟨Real.toNNReal C, fun t => LipschitzWith.of_dist_le_mul fun p q => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact (lipschitz_of_iteratedFDeriv_one (hH.1 t) (hC t) p q).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _))

/-- Uniqueness for an ODE with a globally Lipschitz field on `[a, b] ∋ 0`, for one-sided
derivatives within `[a, b]`. -/
theorem eqOn_of_hasDerivWithinAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E → E} {K : ℝ≥0} (hv : ∀ t, LipschitzWith K (v t)) {a b : ℝ} (ha : a ≤ 0)
    (hb : 0 ≤ b) {f g : ℝ → E} (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (v t (f t)) (Icc a b) t)
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (v t (g t)) (Icc a b) t) (h0 : f 0 = g 0) :
    EqOn f g (Icc a b) := by
  have hfc : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).continuousWithinAt
  have hgc : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).continuousWithinAt
  have hsR : Icc 0 b ⊆ Icc a b := Icc_subset_Icc ha le_rfl
  have hsL : Icc a 0 ⊆ Icc a b := Icc_subset_Icc le_rfl hb
  have hR : EqOn f g (Icc 0 b) := by
    refine ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ) (K := K)
      (fun t _ => (hv t).lipschitzOnWith) (hfc.mono hsR) (fun t ht => ?_) (fun _ _ => mem_univ _)
      (hgc.mono hsR) (fun t ht => ?_) (fun _ _ => mem_univ _) h0
    · exact (hf t (hsR (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨by linarith [ht.1], ht.2⟩)
    · exact (hg t (hsR (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨by linarith [ht.1], ht.2⟩)
  have hL : EqOn f g (Icc a 0) := by
    refine ODE_solution_unique_of_mem_Icc_left (s := fun _ => univ) (K := K)
      (fun t _ => (hv t).lipschitzOnWith) (hfc.mono hsL) (fun t ht => ?_) (fun _ _ => mem_univ _)
      (hgc.mono hsL) (fun t ht => ?_) (fun _ _ => mem_univ _) h0
    · exact (hf t (hsL (Ioc_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨ht.1, by linarith [ht.2]⟩)
    · exact (hg t (hsL (Ioc_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨ht.1, by linarith [ht.2]⟩)
  intro t ht
  rcases le_total 0 t with h | h
  · exact hR ⟨h, ht.2⟩
  · exact hL ⟨ht.1, h⟩

theorem gflow_hasDerivAt {H : ℝ → Phase d → Phase d}
    (hHc : Continuous (fun p : ℝ × Phase d => H p.1 p.2)) {Y : ℝ → Phase d → Phase d}
    (hY : IsGFlow H Y) (z : Phase d) (t : ℝ) :
    HasDerivAt (fun u => Y u z) (H t (Y t z)) t := by
  have hcurv : Continuous (fun u => H u (Y u z)) := hHc.comp (continuous_id.prodMk (hY.1 z))
  have h := (hcurv.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add z
  have e : (fun u => Y u z) = fun u => z + ∫ r in (0 : ℝ)..u, H r (Y r z) :=
    funext fun u => hY.2 u z
  rw [e]
  exact h

/-- The global flow of the kinetic field is a characteristic flow of `f` on `[a, b]`. -/
theorem charFlow_of_gflow {s κ a b : ℝ} {f : ℝ → Phase d → ℝ} {F : ℝ → Pos d → Pos d}
    (hFc : Continuous (fun p : ℝ × Pos d => F p.1 p.2))
    (hFf : ∀ t ∈ Icc a b, F t = rieszFieldSmooth s (f t)) {Y : ℝ → Phase d → Phase d}
    (hY : IsGFlow (kinF κ F) Y) : IsSmoothCharFlow s κ f a b Y := by
  unfold IsSmoothCharFlow IsSmoothCharFlowExt
  refine ⟨gflow_zero hY, fun z t ht => ?_⟩
  have h := (gflow_hasDerivAt (kinF_continuous hFc κ) hY z t).hasDerivWithinAt (s := Icc a b)
  simpa [kinF, hFf t ht] using h

/-- G's condition (b): a characteristic flow of a solution with the same field on `[a, b]`
is the global flow `Y` on `[a, b]`. -/
theorem charFlow_unique {s κ a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) {f' : ℝ → Phase d → ℝ}
    {F : ℝ → Pos d → Pos d} (hFc : Continuous (fun p : ℝ × Pos d => F p.1 p.2))
    (hFf : ∀ t ∈ Icc a b, F t = rieszFieldSmooth s (f' t)) {K : ℝ≥0}
    (hL : ∀ t, LipschitzWith K (kinF κ F t)) {Y : ℝ → Phase d → Phase d}
    (hY : IsGFlow (kinF κ F) Y) {Φ' : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s κ f' a b Φ') : ∀ t ∈ Icc a b, Φ' t = Y t := by
  unfold IsSmoothCharFlow IsSmoothCharFlowExt at hΦ
  intro t ht
  funext z
  refine eqOn_of_hasDerivWithinAt (v := kinF κ F) hL ha hb (f := fun u => Φ' u z)
    (g := fun u => Y u z) (fun u hu => ?_)
    (fun u _ => (gflow_hasDerivAt (kinF_continuous hFc κ) hY z u).hasDerivWithinAt)
    (by simp only [hΦ.1 z, gflow_zero hY]) ht
  have h := hΦ.2 z u hu
  simpa [kinF, hFf u hu] using h

/-- G's condition (c): along the global flow, `f t = g ∘ K_t t`, where `K_t` is the flow of the
reflected field, which inverts `Y t`. -/
theorem sol_eq_comp_inv {s κ a b : ℝ} (hab : a < b) (ha : a ≤ 0) (hb : 0 ≤ b) {g : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s κ g a b f) {F : ℝ → Pos d → Pos d}
    (hF : IsJC F) (hFb : ∀ j : ℕ, ∃ C : ℝ, ∀ t x, ‖iteratedFDeriv ℝ j (F t) x‖ ≤ C)
    (hFf : ∀ t ∈ Icc a b, F t = rieszFieldSmooth s (f t)) {Y : ℝ → Phase d → Phase d}
    (hY : IsGFlow (kinF κ F) Y) {Kf : ℝ → ℝ → Phase d → Phase d}
    (hK : ∀ c, IsGFlow (reflF (kinF κ F) c) (Kf c)) :
    ∀ t ∈ Icc a b, ∀ z, f t z = g (Kf t t z) := by
  have hf' : IsSmoothRieszSolExt s κ (fun _ _ => 0) g a b f := hf
  have hH := kinF_bdd hF hFb κ
  obtain ⟨Cs, hCs⟩ := hH.exists_bounds
  have heq : ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => f u z)
      (-(fderiv ℝ (f t) z (kinF κ F t z))) (Icc a b) t := fun t ht z => by
    have h := hf'.equation t ht z
    simpa [kinF, hFf t ht] using h
  intro t ht z
  set w := Kf t t z with hw
  have hzw : Y t w = z := gflow_right_inv hH.isJC hCs hY t (hK t) z
  have hconst := const_along hab hf'.smooth heq (γ := fun u => Y u w)
    (fun u => gflow_hasDerivAt hH.isJC.continuous hY w u)
  have h1 := hconst t ht
  have h2 := hconst 0 ⟨ha, hb⟩
  rw [← hzw, h1, ← h2, gflow_zero hY, hf'.initial]

/-- Order-0 closeness of the forward characteristics to `freeFlow t` (clause 3b). -/
theorem gflow_free_close {κ B T : ℝ} {F : ℝ → Pos d → Pos d}
    (hFc : Continuous (fun p : ℝ × Pos d => F p.1 p.2)) (hB : ∀ u x, ‖F u x‖ ≤ B)
    {Y : ℝ → Phase d → Phase d} (hY : IsGFlow (kinF κ F) Y) {t : ℝ} (ht : |t| ≤ T) (z : Phase d) :
    ‖Y t z - freeFlow t z‖ ≤ |κ| * B * (T + T ^ 2) := by
  have h := kin_free_close (σ := 1) (G := fun u x => κ • F u x) (B := |κ| * B) (by simp)
    (hFc.const_smul κ)
    (fun u x => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hB u x) (abs_nonneg κ))
    (γ := fun t => Y t z) (hY.1 z) (z := z) (fun r => by
      simp only [one_smul]
      exact hY.2 r z) ht
  simpa [freeFlow] using h

/-- Order-0 closeness of the backward map `K_t t` to `freeFlow (-t)` (direction check for 3c). -/
theorem inv_free_close {κ B T : ℝ} {F : ℝ → Pos d → Pos d}
    (hFc : Continuous (fun p : ℝ × Pos d => F p.1 p.2)) (hB : ∀ u x, ‖F u x‖ ≤ B) {t : ℝ}
    {K : ℝ → Phase d → Phase d} (hK : IsGFlow (reflF (kinF κ F) t) K) (ht : |t| ≤ T)
    (z : Phase d) :
    ‖K t z - freeFlow (-t) z‖ ≤ |κ| * B * (T + T ^ 2) := by
  have hGc : Continuous (fun p : ℝ × Pos d => -(κ • F (t - p.1) p.2)) :=
    ((hFc.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)).const_smul κ).neg
  have h := kin_free_close (σ := -1) (G := fun u x => -(κ • F (t - u) x)) (B := |κ| * B)
    (by simp) hGc
    (fun u x => by
      rw [norm_neg, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hB _ x) (abs_nonneg κ))
    (γ := fun r => K r z) (hK.1 z) (z := z) (fun r => by
      rw [hK.2 r z]
      congr 1
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp [reflF, kinF]) ht
  simpa [freeFlow] using h

end KineticRiesz.Impl.LaneD.LocalKappa
