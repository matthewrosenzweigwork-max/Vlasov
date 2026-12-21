module

public import KineticRiesz.LaneG.FailureContScale
public import KineticRiesz.Frozen.Shared.IsSmoothCharFlow
public import KineticRiesz.Frozen.LaneH.IsUniqueSmoothSol

/-! # Lane H checked helper: lem:packet P6 (eq:scale with `a = λ^{-1/s}`, `T = 1/a`)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (lem:packet).
Node plan: Workers/H/notes/LEMPACKET_NODES.txt (e8dd0c12…), node P6. Source l.7650-7652: "Finally use eq:scale with
`a = λ^{-1/s}` and `T = 1/a` to return to unit coupling with unchanged velocities"; eq:scale l.5807-5821
(`X(t) = a x(Tt)`, `V(t) = aT v(Tt)`, `λ T² a^{s+2} = 1`). With `T = 1/A` the continuum density is
`G_t(x,v) = A^{-d} g_{t/A}(x/A, v)` (`packetScale A g`), velocities unchanged.
* `isSmoothRieszSol_packetScale`: coupling `λ` on `[t0,t1]` ↦ coupling `λ A^s` on `[A t0, A t1]` (so `λ A^s = 1` gives unit
  coupling); `isSmoothCharFlow_packetScale`: the characteristic flow `(x,v) ↦ (A X(t/A; x/A, v), V(t/A; x/A, v))`;
* `packet_scale_rel`: `A = λ^{-1/s}` gives `λ A^s = 1`;
* `packetScale_inv`: `packetScale A⁻¹ ∘ packetScale A = id`; `isUniqueSmoothSol_packetScale`: uniqueness transfers.
Reuse (provenance): G's staged `LaneG.FailureContScale` (`rieszFieldSmooth_pushDens`, the `T = 1` case, and its proof
pattern for the six `IsSmoothRieszSolExt` fields); D's staged `SpatialDecay`/`FieldPackage`. No frozen statement. -/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.Packet

open Set MeasureTheory Filter Topology
open KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneD.FieldConv
  KineticRiesz.Impl.LaneD.SpatialDecay KineticRiesz.Impl.LaneD.FieldPackage

variable {d : ℕ}

/-- Spatial dilation of a phase density, velocities unchanged: `q ↦ A^{-d} q(x/A, v)`. -/
@[expose] def scaleDatum (A : ℝ) (q : Phase d → ℝ) : Phase d → ℝ :=
  fun z => (A ^ d)⁻¹ * q (A⁻¹ • z.1, z.2)

/-- eq:scale with `T = 1/A`: `G_t = scaleDatum A (g_{t/A})`. -/
@[expose] def packetScale (A : ℝ) (f : ℝ → Phase d → ℝ) : ℝ → Phase d → ℝ :=
  fun t => scaleDatum A (f (t / A))

/-- The flow of eq:scale with `T = 1/A`: `(x,v) ↦ (A X(t/A), V(t/A))` from `(x/A, v)`. -/
@[expose] def flowScale (A : ℝ) (Φ : ℝ → Phase d → Phase d) : ℝ → Phase d → Phase d :=
  fun t z => (A • (Φ (t / A) (A⁻¹ • z.1, z.2)).1, (Φ (t / A) (A⁻¹ • z.1, z.2)).2)

/-- The linear map `(x,v) ↦ (x/A, v)`. -/
@[expose] def scaleLs (d : ℕ) (A : ℝ) : Phase d →L[ℝ] Phase d :=
  (A⁻¹ • ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).prod (ContinuousLinearMap.snd ℝ (Pos d) (Pos d))

theorem scaleLs_apply (A : ℝ) (z : Phase d) : scaleLs d A z = (A⁻¹ • z.1, z.2) := rfl

theorem spatialDensity_scaleDatum (A : ℝ) (q : Phase d → ℝ) (x : Pos d) :
    spatialDensity (scaleDatum A q) x = (A ^ d)⁻¹ * spatialDensity q (A⁻¹ • x) := by
  simp only [spatialDensity, scaleDatum]
  rw [integral_const_mul]

theorem spatialDensity_scaleDatum_eq_pushDens {A : ℝ} (hA : 0 < A) (q : Phase d → ℝ) :
    spatialDensity (scaleDatum A q) = spatialDensity (pushDens (phaseScale d hA.ne' hA.ne') q) := by
  funext x
  rw [spatialDensity_scaleDatum, spatialDensity_pushDens hA]

theorem rieszFieldSmooth_congr_spatialDensity {s : ℝ} {f g : Phase d → ℝ}
    (h : spatialDensity f = spatialDensity g) : rieszFieldSmooth s f = rieszFieldSmooth s g := by
  funext x
  simp only [rieszFieldSmooth, h]

/-- The field of the dilated density: `F[scaleDatum A q](x) = A^{-(s+1)} F[q](x/A)`. -/
theorem rieszFieldSmooth_scaleDatum {s A : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hA : 0 < A)
    {q : Phase d → ℝ} (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k q z‖ ≤ C) (x : Pos d) :
    rieszFieldSmooth s (scaleDatum A q) x = (A ^ (s + 1))⁻¹ • rieszFieldSmooth s q (A⁻¹ • x) := by
  rw [rieszFieldSmooth_congr_spatialDensity (spatialDensity_scaleDatum_eq_pushDens hA q)]
  exact rieszFieldSmooth_pushDens hs hA hq hdec x

theorem norm_scaleLs_le {A : ℝ} (hA : 0 < A) : ‖scaleLs d A‖ ≤ max 1 A⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans (le_max_left _ _)) fun z => ?_
  rw [scaleLs_apply, Prod.norm_def, Prod.norm_def, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hA)]
  refine max_le ?_ ?_
  · exact mul_le_mul (le_max_right _ _) (le_max_left _ _) (norm_nonneg _)
      (zero_le_one.trans (le_max_left _ _))
  · calc ‖z.2‖ = 1 * ‖z.2‖ := (one_mul _).symm
      _ ≤ max 1 A⁻¹ * max ‖z.1‖ ‖z.2‖ :=
        mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _)
          (zero_le_one.trans (le_max_left _ _))

theorem norm_le_scaleLs {A : ℝ} (hA : 0 < A) (z : Phase d) : ‖z‖ ≤ max 1 A * ‖scaleLs d A z‖ := by
  rw [scaleLs_apply, Prod.norm_def, Prod.norm_def, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hA)]
  have h0 : 0 ≤ max 1 A := zero_le_one.trans (le_max_left _ _)
  refine max_le ?_ ?_
  · calc ‖z.1‖ = A * (A⁻¹ * ‖z.1‖) := by field_simp
      _ ≤ max 1 A * max (A⁻¹ * ‖z.1‖) ‖z.2‖ :=
        mul_le_mul (le_max_right _ _) (le_max_left _ _)
          (mul_nonneg (inv_pos.2 hA).le (norm_nonneg _)) h0
  · calc ‖z.2‖ = 1 * ‖z.2‖ := (one_mul _).symm
      _ ≤ max 1 A * max (A⁻¹ * ‖z.1‖) ‖z.2‖ :=
        mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) h0

theorem scaleDatum_eq_comp (A : ℝ) (q : Phase d → ℝ) :
    scaleDatum A q = (A ^ d)⁻¹ • (q ∘ scaleLs d A) := by
  funext z; rfl

theorem contDiff_scaleDatum (A : ℝ) {q : Phase d → ℝ} (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (scaleDatum A q) := by
  rw [scaleDatum_eq_comp]
  exact (hq.comp (scaleLs d A).contDiff).const_smul ((A ^ d)⁻¹ : ℝ)

/-- Weighted derivative bounds transfer to the dilation. -/
theorem decay_scaleDatum {A : ℝ} (hA : 0 < A) {q : Phase d → ℝ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q) {k L : ℕ} {C : ℝ}
    (hC : ∀ z, ∀ j ≤ k, ‖z‖ ^ L * ‖iteratedFDeriv ℝ j q z‖ ≤ C) :
    ∀ z, ∀ j ≤ k, ‖z‖ ^ L * ‖iteratedFDeriv ℝ j (scaleDatum A q) z‖ ≤
      |(A ^ d)⁻¹| * (max 1 A) ^ L * (max 1 A⁻¹) ^ k * C := by
  intro z j hj
  set Ls := scaleLs d A
  set M : ℝ := max 1 A⁻¹
  have hM1 : 1 ≤ M := le_max_left _ _
  have hP0 : 0 ≤ max 1 A := zero_le_one.trans (le_max_left _ _)
  have hC0 : 0 ≤ C := (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)).trans
    (hC 0 0 (Nat.zero_le _))
  have hj' : (j : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  rw [scaleDatum_eq_comp, iteratedFDeriv_const_smul_apply
    ((hq.comp Ls.contDiff).contDiffAt.of_le hj'), norm_smul, Real.norm_eq_abs]
  have h1 : ‖iteratedFDeriv ℝ j (q ∘ Ls) z‖ ≤ ‖iteratedFDeriv ℝ j q (Ls z)‖ * ‖Ls‖ ^ j := by
    rw [Ls.iteratedFDeriv_comp_right hq z hj']
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hz : ‖z‖ ^ L ≤ (max 1 A) ^ L * ‖Ls z‖ ^ L := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_scaleLs hA z) L
  have hMj : ‖Ls‖ ^ j ≤ M ^ k :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_scaleLs_le hA) j).trans (pow_le_pow_right₀ hM1 hj)
  have hX := hC (Ls z) j hj
  calc ‖z‖ ^ L * (|(A ^ d)⁻¹| * ‖iteratedFDeriv ℝ j (q ∘ Ls) z‖)
      ≤ ((max 1 A) ^ L * ‖Ls z‖ ^ L) * (|(A ^ d)⁻¹| * (‖iteratedFDeriv ℝ j q (Ls z)‖ * ‖Ls‖ ^ j)) := by
        gcongr
    _ = |(A ^ d)⁻¹| * (max 1 A) ^ L * ‖Ls‖ ^ j * (‖Ls z‖ ^ L * ‖iteratedFDeriv ℝ j q (Ls z)‖) := by
        ring
    _ ≤ |(A ^ d)⁻¹| * (max 1 A) ^ L * M ^ k * C := by
        have h0 : 0 ≤ |(A ^ d)⁻¹| * (max 1 A) ^ L := mul_nonneg (abs_nonneg _) (pow_nonneg hP0 _)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hMj h0) hX
          (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
          (mul_nonneg h0 (pow_nonneg (zero_le_one.trans hM1) _))

theorem div_mem_Icc_of_mem {A t0 t1 t : ℝ} (hA : 0 < A) (ht : t ∈ Icc (A * t0) (A * t1)) :
    t / A ∈ Icc t0 t1 := by
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hA]; linarith [ht.1]
  · rw [div_le_iff₀ hA]; linarith [ht.2]

/-- P6 (solution part): eq:scale with `T = 1/A` maps a smooth solution with coupling `λ` on `[t0,t1]` to a
smooth solution with coupling `λ A^s` on `[A t0, A t1]`. -/
theorem isSmoothRieszSol_packetScale {s lam A t0 t1 : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (hA : 0 < A) {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s lam f₀ t0 t1 f) :
    IsSmoothRieszSol s (lam * A ^ s) (scaleDatum A f₀) (A * t0) (A * t1) (packetScale A f) := by
  have hf' : IsSmoothRieszSolExt s lam (fun _ _ => 0) f₀ t0 t1 f := hf
  set c : ℝ := (A ^ d)⁻¹ with hc
  set Ls := scaleLs d A with hLsdef
  have hsl : ∀ t ∈ Icc t0 t1, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f t) := fun t ht =>
    contDiff_slice ht hf'.smooth
  have hdecf : ∀ t ∈ Icc t0 t1, ∀ k L : ℕ, ∃ C : ℝ, ∀ z,
      ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f t) z‖ ≤ C := fun t ht k L => by
    obtain ⟨C, hC⟩ := hf'.decay k L
    exact ⟨C, fun z => hC t ht z k le_rfl⟩
  have hdecg : ∀ k L : ℕ, ∃ C : ℝ, ∀ t ∈ Icc (A * t0) (A * t1), ∀ z, ∀ j ≤ k,
      ‖z‖ ^ L * ‖iteratedFDeriv ℝ j (packetScale A f t) z‖ ≤ C := fun k L => by
    obtain ⟨C, hC⟩ := hf'.decay k L
    refine ⟨|(A ^ d)⁻¹| * (max 1 A) ^ L * (max 1 A⁻¹) ^ k * C, fun t ht z j hj => ?_⟩
    have ht' := div_mem_Icc_of_mem hA ht
    exact decay_scaleDatum hA (hsl _ ht') (hC _ ht') z j hj
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- smooth
    have hmap : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × Phase d => (p.1 / A, Ls p.2)) :=
      (contDiff_fst.div_const A).prodMk (Ls.contDiff.comp contDiff_snd)
    have h := hf'.smooth.comp hmap.contDiffOn
      (fun p (hp : p ∈ Icc (A * t0) (A * t1) ×ˢ (univ : Set (Phase d))) =>
        (show (p.1 / A, Ls p.2) ∈ Icc t0 t1 ×ˢ (univ : Set (Phase d)) from
          ⟨div_mem_Icc_of_mem hA hp.1, mem_univ _⟩))
    have e : Function.uncurry (packetScale A f) =
        fun p : ℝ × Phase d => c * (Function.uncurry f ∘ fun p : ℝ × Phase d => (p.1 / A, Ls p.2)) p := by
      funext p; rfl
    rw [e]
    exact contDiffOn_const.mul h
  · -- initial
    show scaleDatum A (f (0 / A)) = scaleDatum A f₀
    rw [zero_div, hf'.initial]
  · -- decay
    exact hdecg
  · -- density integrable
    intro t ht x
    exact (hf'.density_integrable (t / A) (div_mem_Icc_of_mem hA ht) (A⁻¹ • x)).const_mul c
  · -- force integrable
    intro t ht x
    have hφ : ∀ i : Icc (A * t0) (A * t1), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (packetScale A f i) :=
      fun i => contDiff_scaleDatum A (hsl _ (div_mem_Icc_of_mem hA i.2))
    have hdecU : ∀ k L : ℕ, ∃ C : ℝ, ∀ (i : Icc (A * t0) (A * t1)) z,
        ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (packetScale A f i) z‖ ≤ C :=
      fun k L => by
        obtain ⟨C, hC⟩ := hdecg k L
        exact ⟨C, fun i z => hC i i.2 z k le_rfl⟩
    have hGD := (decayAll_gradient_spatialDensity hφ hdecU (d + 2)).single ⟨t, ht⟩
    obtain ⟨β, c', hβ, hc', hk⟩ := abs_rieszPotential_le_kernel hs
    obtain ⟨CG, hCG⟩ := hGD.bound
    exact integrable_conv_integrand (one_le_d hs) (measurable_rieszPotential s) hβ hc' hk
      (N := ((d + 2 : ℕ) : ℝ)) (by push_cast; linarith) hGD.continuous hCG x
  · -- equation
    intro t ht z
    have ht' := div_mem_Icc_of_mem hA ht
    have hE := hf'.equation (t / A) ht' (Ls z)
    have hdiv : HasDerivWithinAt (fun u : ℝ => u / A) (1 / A) (Icc (A * t0) (A * t1)) t :=
      ((hasDerivAt_id t).div_const A).hasDerivWithinAt
    have hmaps : MapsTo (fun u : ℝ => u / A) (Icc (A * t0) (A * t1)) (Icc t0 t1) :=
      fun u hu => div_mem_Icc_of_mem hA hu
    have h := (hE.scomp t hdiv hmaps).const_mul c
    have hfd : HasFDerivAt (fun z => c * f (t / A) (Ls z))
        (c • (fderiv ℝ (f (t / A)) (Ls z)).comp Ls) z := by
      have h1 : HasFDerivAt (fun z : Phase d => Ls z) Ls z := Ls.hasFDerivAt
      have h2 := ((hsl _ ht').differentiable (by simp) (Ls z)).hasFDerivAt.comp z h1
      exact h2.const_mul c
    have hF := rieszFieldSmooth_scaleDatum hs hA (hsl _ ht') (hdecf _ ht') z.1
    have hκ : (lam * A ^ s) * (A ^ (s + 1))⁻¹ = A⁻¹ * lam := by
      rw [Real.rpow_add_one hA.ne']
      have : A ^ s ≠ 0 := (Real.rpow_pos_of_pos hA s).ne'
      field_simp
    refine (h.congr_deriv ?_).congr (fun u _ => rfl) rfl
    show c * ((1 / A) • -(fderiv ℝ (f (t / A)) (Ls z) ((Ls z).2,
          lam • rieszFieldSmooth s (f (t / A)) (Ls z).1 + 0))) =
      -(fderiv ℝ (fun z => c * f (t / A) (Ls z)) z
        (z.2, (lam * A ^ s) • rieszFieldSmooth s (scaleDatum A (f (t / A))) z.1 + 0))
    rw [hF, hfd.fderiv]
    simp only [add_zero, smul_eq_mul, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply]
    have hw : Ls ((z.2, (lam * A ^ s) • (A ^ (s + 1))⁻¹ • rieszFieldSmooth s (f (t / A)) (A⁻¹ • z.1)) :
        Phase d) = A⁻¹ • (((Ls z).2, lam • rieszFieldSmooth s (f (t / A)) (Ls z).1) : Phase d) := by
      rw [scaleLs_apply, scaleLs_apply]
      show (A⁻¹ • z.2, (lam * A ^ s) • (A ^ (s + 1))⁻¹ • rieszFieldSmooth s (f (t / A)) (A⁻¹ • z.1)) =
        (A⁻¹ • z.2, A⁻¹ • lam • rieszFieldSmooth s (f (t / A)) (A⁻¹ • z.1))
      rw [smul_smul, smul_smul, hκ]
    rw [hw, map_smul, smul_eq_mul]
    ring

/-- `packetScale A⁻¹` undoes `packetScale A`. -/
theorem packetScale_inv {A : ℝ} (hA : 0 < A) (f : ℝ → Phase d → ℝ) :
    packetScale A⁻¹ (packetScale A f) = f := by
  funext t z
  simp only [packetScale, scaleDatum, inv_inv, smul_smul, inv_mul_cancel₀ hA.ne', one_smul, Prod.mk.eta]
  rw [div_div, inv_mul_cancel₀ hA.ne', div_one, inv_pow, inv_inv, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hA.ne'), one_mul]

theorem scaleDatum_inv {A : ℝ} (hA : 0 < A) (q : Phase d → ℝ) :
    scaleDatum A⁻¹ (scaleDatum A q) = q := by
  funext z
  simp only [scaleDatum, inv_inv, smul_smul, inv_mul_cancel₀ hA.ne', one_smul, Prod.mk.eta]
  rw [inv_pow, inv_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hA.ne'), one_mul]

/-- P6 (uniqueness part): if `f` is the unique smooth solution with coupling `λ` on `[t0,t1]` and `λ A^s = 1`, then
`packetScale A f` is the unique unit-coupling smooth solution on `[A t0, A t1]` (R-6b form). -/
theorem isUniqueSmoothSol_packetScale {s lam A t0 t1 : ℝ} (hs : 0 < s ∧ s < d) (hA : 0 < A)
    (hrel : lam * A ^ s = 1) {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s lam f₀ t0 t1 f)
    (huniq : ∀ f' : ℝ → Phase d → ℝ, IsSmoothRieszSol s lam f₀ t0 t1 f' → ∀ t ∈ Icc t0 t1, f' t = f t) :
    KineticRiesz.LaneH.IsUniqueSmoothSol s (scaleDatum A f₀) (A * t0) (A * t1) (packetScale A f) := by
  have hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl hs
  refine ⟨?_, fun G' hG' t ht => ?_⟩
  · have h := isSmoothRieszSol_packetScale hs' hA hf
    rwa [hrel] at h
  · have h := isSmoothRieszSol_packetScale hs' (inv_pos.2 hA) hG'
    have hl : 1 * A⁻¹ ^ s = lam := by
      rw [one_mul, Real.inv_rpow hA.le]; exact (eq_inv_of_mul_eq_one_left hrel).symm
    have e0 : A⁻¹ * (A * t0) = t0 := by field_simp
    have e1 : A⁻¹ * (A * t1) = t1 := by field_simp
    rw [hl, e0, e1, scaleDatum_inv hA] at h
    have hu := huniq _ h (t / A) (div_mem_Icc_of_mem hA ht)
    have e : G' t = packetScale A (packetScale A⁻¹ G') t := by
      rw [show packetScale A (packetScale A⁻¹ G') = G' by
        simpa using packetScale_inv (inv_pos.2 hA) G']
    rw [e]
    show scaleDatum A (packetScale A⁻¹ G' (t / A)) = scaleDatum A (f (t / A))
    rw [hu]

/-- P6 (flow part): the characteristic flow transforms by `flowScale A`; velocities are unchanged. -/
theorem isSmoothCharFlow_packetScale {s lam A t0 t1 : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (hA : 0 < A) {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s lam f₀ t0 t1 f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s lam f t0 t1 Φ) :
    IsSmoothCharFlow s (lam * A ^ s) (packetScale A f) (A * t0) (A * t1) (flowScale A Φ) := by
  have hf' : IsSmoothRieszSolExt s lam (fun _ _ => 0) f₀ t0 t1 f := hf
  have hΦ' : IsSmoothCharFlowExt s lam (fun _ _ => 0) f t0 t1 Φ := hΦ
  refine ⟨fun z => ?_, fun z t ht => ?_⟩
  · simp only [flowScale, zero_div, hΦ'.1, smul_smul, mul_inv_cancel₀ hA.ne', one_smul]
  · have ht' := div_mem_Icc_of_mem hA ht
    set w : Phase d := (A⁻¹ • z.1, z.2)
    have hD := hΦ'.2 w (t / A) ht'
    have hdiv : HasDerivWithinAt (fun u : ℝ => u / A) (1 / A) (Icc (A * t0) (A * t1)) t :=
      ((hasDerivAt_id t).div_const A).hasDerivWithinAt
    have hmaps : MapsTo (fun u : ℝ => u / A) (Icc (A * t0) (A * t1)) (Icc t0 t1) :=
      fun u hu => div_mem_Icc_of_mem hA hu
    have h := hD.scomp t hdiv hmaps
    -- apply the linear map (x,v) ↦ (A x, v)
    set P : Phase d →L[ℝ] Phase d :=
      (A • ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).prod (ContinuousLinearMap.snd ℝ (Pos d) (Pos d))
    have hP := P.hasFDerivAt.comp_hasDerivWithinAt t h
    have hsl : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f (t / A)) := contDiff_slice ht' hf'.smooth
    have hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f (t / A)) z‖ ≤ C :=
      fun k L => by
        obtain ⟨C, hC⟩ := hf'.decay k L
        exact ⟨C, fun z => hC _ ht' z k le_rfl⟩
    have hF := rieszFieldSmooth_scaleDatum hs hA hsl hdec (A • (Φ (t / A) w).1)
    have hκ : (lam * A ^ s) * (A ^ (s + 1))⁻¹ = A⁻¹ * lam := by
      rw [Real.rpow_add_one hA.ne']
      have : A ^ s ≠ 0 := (Real.rpow_pos_of_pos hA s).ne'
      field_simp
    refine (hP.congr_deriv ?_).congr (fun u _ => rfl) rfl
    show P ((1 / A) • ((Φ (t / A) w).2, lam • rieszFieldSmooth s (f (t / A)) (Φ (t / A) w).1 + 0)) =
      ((Φ (t / A) w).2, (lam * A ^ s) • rieszFieldSmooth s (scaleDatum A (f (t / A)))
        (A • (Φ (t / A) w).1) + 0)
    rw [hF, smul_smul, hκ, smul_smul, inv_mul_cancel₀ hA.ne', one_smul]
    simp only [add_zero, map_smul]
    show (1 / A) • (A • (Φ (t / A) w).2, lam • rieszFieldSmooth s (f (t / A)) (Φ (t / A) w).1) =
      ((Φ (t / A) w).2, (A⁻¹ * lam) • rieszFieldSmooth s (f (t / A)) (Φ (t / A) w).1)
    rw [Prod.smul_mk, smul_smul, smul_smul, one_div, inv_mul_cancel₀ hA.ne', one_smul]

/-- The source's choice `A = λ^{-1/s}` (l.7650) gives `λ A^s = 1`, i.e. unit coupling after `packetScale A`. -/
theorem packet_scale_rel {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam) : lam * (lam ^ (-1 / s)) ^ s = 1 := by
  rw [← Real.rpow_mul hlam.le, show -1 / s * s = -1 by field_simp, Real.rpow_neg_one,
    mul_inv_cancel₀ hlam.ne']

theorem packet_scale_pos {s lam : ℝ} (hlam : 0 < lam) : 0 < lam ^ (-1 / s) :=
  Real.rpow_pos_of_pos hlam _

end KineticRiesz.Impl.LaneH.Packet
