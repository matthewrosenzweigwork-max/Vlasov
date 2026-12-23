module

public import KineticRiesz.Impl.LaneD.FieldConv
public import KineticRiesz.Frozen.Shared.spatialDensity
public import KineticRiesz.Frozen.Shared.Phase
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# lem:local, node N4a: decay of the spatial density and its gradient (lane D)

Source: proof of lem:local, l.9612-9631 (the bounds `‖⟨x⟩^{L-d} ∂^β ρ‖ ≤ C A` for the spatial density
of a rapidly decreasing phase-space density, used to bound `∂^β F`).

From the frozen `decay` field of `IsSmoothRieszSol` (`‖z‖^L ‖D^j f_t z‖ ≤ C` for all `j, L`) and
smoothness of `f_t`, we get `DecayAll N (spatialDensity f_t)` and `DecayAll N (∇ spatialDensity f_t)`
for every natural `N`, which is the hypothesis of the convolution package `FieldConv`.
All statements are for families `φ i` (in lem:local, `i = t ∈ Icc a b`) with constants uniform in
the index, as in the frozen `decay` field.

* `phaseDecay_of_decay`: the frozen decay form gives `PhaseDecay N`, a product weight bound;
* `decayAll_vint`: `x ↦ ∫ v, Φ (x, v)` decays with all derivatives;
* `decayAll_spatialDensity`, `decayAll_gradient_spatialDensity`;
* `contDiff_slice`: a time slice of a `ContDiffOn (Icc a b ×ˢ univ)` function is `C^∞`.

Proof-internal helpers; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneD.SpatialDecay

open KineticRiesz.Impl.LaneD.FieldConv

variable {d : ℕ} {ι : Type} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Product weight decay on phase space, with all derivatives, uniformly in the index. -/
@[expose] def PhaseDecay (N : ℝ) (Φ : ι → Phase d → F) : Prop :=
  (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Φ i)) ∧ ∀ k : ℕ, ∃ C : ℝ, ∀ i, ∀ z : Phase d,
    ‖iteratedFDeriv ℝ k (Φ i) z‖ ≤ C * ((1 + ‖z.1‖) ^ (-N) * (1 + ‖z.2‖) ^ (-((d : ℝ) + 1)))

/-- Decay of all derivatives on position space, uniformly in the index. -/
@[expose] def DecayAllU (N : ℝ) (G : ι → Pos d → F) : Prop :=
  (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G i)) ∧
    ∀ k : ℕ, ∃ C : ℝ, ∀ i x, ‖iteratedFDeriv ℝ k (G i) x‖ ≤ C * (1 + ‖x‖) ^ (-N)

theorem DecayAllU.single {N : ℝ} {G : ι → Pos d → F} (h : DecayAllU N G) (i : ι) :
    DecayAll N (G i) :=
  ⟨h.1 i, fun k => by obtain ⟨C, hC⟩ := h.2 k; exact ⟨C, hC i⟩⟩

theorem integrable_vweight : Integrable (fun v : Pos d => (1 + ‖v‖) ^ (-((d : ℝ) + 1))) :=
  integrable_one_add_norm (by rw [finrank_euclideanSpace, Fintype.card_fin]; linarith)

/-- `(1 + r)^M ≤ 2^M (1 + r^M)`. -/
theorem one_add_pow_le (M : ℕ) {r : ℝ} (hr : 0 ≤ r) : (1 + r) ^ M ≤ 2 ^ M * (1 + r ^ M) := by
  rcases le_total r 1 with h | h
  · calc (1 + r) ^ M ≤ 2 ^ M := pow_le_pow_left₀ (by linarith) (by linarith) M
      _ ≤ 2 ^ M * (1 + r ^ M) := by
          have : 0 ≤ r ^ M := pow_nonneg hr M
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) M]
  · calc (1 + r) ^ M ≤ (2 * r) ^ M := pow_le_pow_left₀ (by linarith) (by linarith) M
      _ = 2 ^ M * r ^ M := mul_pow 2 r M
      _ ≤ 2 ^ M * (1 + r ^ M) := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) M]

/-- The frozen decay form implies product weight decay of every natural order `N`. -/
theorem phaseDecay_of_decay {φ : ι → Phase d → ℝ}
    (hφ : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ i))
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ i z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (φ i) z‖ ≤ C) (N : ℕ) :
    PhaseDecay (N : ℝ) φ := by
  refine ⟨hφ, fun k => ?_⟩
  set M : ℕ := N + (d + 1)
  obtain ⟨C0, hC0⟩ := hdec k 0
  obtain ⟨CM, hCM⟩ := hdec k M
  refine ⟨2 ^ M * (C0 + CM), fun i z => ?_⟩
  have hx : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
  have hv : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
  have hD := norm_nonneg (iteratedFDeriv ℝ k (φ i) z)
  have h0 := hC0 i z
  rw [pow_zero, one_mul] at h0
  have hM := hCM i z
  have hK : (1 + ‖z‖) ^ M * ‖iteratedFDeriv ℝ k (φ i) z‖ ≤ 2 ^ M * (C0 + CM) := by
    calc (1 + ‖z‖) ^ M * ‖iteratedFDeriv ℝ k (φ i) z‖
        ≤ 2 ^ M * (1 + ‖z‖ ^ M) * ‖iteratedFDeriv ℝ k (φ i) z‖ :=
          mul_le_mul_of_nonneg_right (one_add_pow_le M (norm_nonneg z)) hD
      _ = 2 ^ M * (‖iteratedFDeriv ℝ k (φ i) z‖ + ‖z‖ ^ M * ‖iteratedFDeriv ℝ k (φ i) z‖) := by ring
      _ ≤ 2 ^ M * (C0 + CM) :=
          mul_le_mul_of_nonneg_left (add_le_add h0 hM) (pow_nonneg (by norm_num) M)
  have hax : 0 < 1 + ‖z.1‖ := by positivity
  have hav : 0 < 1 + ‖z.2‖ := by positivity
  have hP : (1 + ‖z.1‖) ^ N * (1 + ‖z.2‖) ^ (d + 1) ≤ (1 + ‖z‖) ^ M := by
    rw [show M = N + (d + 1) from rfl, pow_add (1 + ‖z‖) N (d + 1)]
    exact mul_le_mul (pow_le_pow_left₀ hax.le (by linarith) N)
      (pow_le_pow_left₀ hav.le (by linarith) (d + 1)) (pow_nonneg hav.le _)
      (pow_nonneg (by positivity) _)
  have hPpos : 0 < (1 + ‖z.1‖) ^ N * (1 + ‖z.2‖) ^ (d + 1) := by positivity
  have hw : (1 + ‖z.1‖) ^ (-(N : ℝ)) * (1 + ‖z.2‖) ^ (-((d : ℝ) + 1)) =
      ((1 + ‖z.1‖) ^ N * (1 + ‖z.2‖) ^ (d + 1))⁻¹ := by
    rw [Real.rpow_neg hax.le, Real.rpow_neg hav.le, Real.rpow_natCast,
      show (d : ℝ) + 1 = ((d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, mul_inv]
  rw [hw, ← div_eq_mul_inv, le_div_iff₀ hPpos]
  calc ‖iteratedFDeriv ℝ k (φ i) z‖ * ((1 + ‖z.1‖) ^ N * (1 + ‖z.2‖) ^ (d + 1))
      ≤ ‖iteratedFDeriv ℝ k (φ i) z‖ * (1 + ‖z‖) ^ M := mul_le_mul_of_nonneg_left hP hD
    _ = (1 + ‖z‖) ^ M * ‖iteratedFDeriv ℝ k (φ i) z‖ := mul_comm _ _
    _ ≤ 2 ^ M * (C0 + CM) := hK

/-- Velocity integral. -/
@[expose] noncomputable def vint (Φ : Phase d → F) (x : Pos d) : F := ∫ v, Φ (x, v)

theorem spatialDensity_eq_vint (φ : Phase d → ℝ) : spatialDensity φ = vint φ := rfl

/-- Partial derivative in `x`. -/
@[expose] noncomputable def dx (Φ : Phase d → F) (z : Phase d) : Pos d →L[ℝ] F :=
  (fderiv ℝ Φ z).comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))

/-- The precomposition-by-`inl` map. -/
@[expose] noncomputable def inlL : (Phase d →L[ℝ] F) →L[ℝ] (Pos d →L[ℝ] F) :=
  (ContinuousLinearMap.compL ℝ (Pos d) (Phase d) F).flip (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))

theorem dx_eq (Φ : Phase d → F) : dx Φ = fun z => inlL (fderiv ℝ Φ z) := rfl

theorem PhaseDecay.dx {N : ℝ} {Φ : ι → Phase d → F} (h : PhaseDecay N Φ) :
    PhaseDecay N (fun i => dx (Φ i)) := by
  have hc : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ (Φ i)) :=
    fun i => (h.1 i).fderiv_right (by simp)
  refine ⟨fun i => ?_, fun k => ?_⟩
  · beta_reduce; rw [dx_eq]; exact (inlL (d := d) (F := F)).contDiff.comp (hc i)
  · obtain ⟨C, hC⟩ := h.2 (k + 1)
    refine ⟨‖(inlL : (Phase d →L[ℝ] F) →L[ℝ] (Pos d →L[ℝ] F))‖ * C, fun i z => ?_⟩
    beta_reduce
    rw [dx_eq]
    have h1 := ContinuousLinearMap.norm_iteratedFDeriv_comp_left
      (inlL : (Phase d →L[ℝ] F) →L[ℝ] (Pos d →L[ℝ] F)) ((hc i).contDiffAt (x := z)) (n := k)
      (by exact_mod_cast le_top)
    rw [norm_iteratedFDeriv_fderiv] at h1
    calc ‖iteratedFDeriv ℝ k (fun z => inlL (fderiv ℝ (Φ i) z)) z‖
        ≤ ‖(inlL : (Phase d →L[ℝ] F) →L[ℝ] (Pos d →L[ℝ] F))‖ * ‖iteratedFDeriv ℝ (k + 1) (Φ i) z‖ :=
          h1
      _ ≤ ‖(inlL : (Phase d →L[ℝ] F) →L[ℝ] (Pos d →L[ℝ] F))‖ *
            (C * ((1 + ‖z.1‖) ^ (-N) * (1 + ‖z.2‖) ^ (-((d : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left (hC i z) (ContinuousLinearMap.opNorm_nonneg _)
      _ = _ := by ring

theorem PhaseDecay.bound {N : ℝ} {Φ : ι → Phase d → F} (h : PhaseDecay N Φ) :
    ∃ C : ℝ, ∀ i, ∀ z : Phase d,
      ‖Φ i z‖ ≤ C * ((1 + ‖z.1‖) ^ (-N) * (1 + ‖z.2‖) ^ (-((d : ℝ) + 1))) := by
  obtain ⟨C, hC⟩ := h.2 0
  exact ⟨C, fun i z => by simpa only [norm_iteratedFDeriv_zero] using hC i z⟩

theorem integrable_section {N : ℝ} {Φ : ι → Phase d → F} (h : PhaseDecay N Φ) (i : ι)
    (x : Pos d) : Integrable (fun v => Φ i (x, v)) := by
  obtain ⟨C, hC⟩ := h.bound
  refine (integrable_vweight.const_mul (C * (1 + ‖x‖) ^ (-N))).mono'
    ((h.1 i).continuous.comp (Continuous.prodMk_right x)).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  have := hC i (x, v)
  simp only at this
  linarith [mul_assoc C ((1 + ‖x‖) ^ (-N)) ((1 + ‖v‖) ^ (-((d : ℝ) + 1)))]

theorem norm_vint_le {N : ℝ} {Φ : Phase d → F} {C : ℝ}
    (hC : ∀ z : Phase d, ‖Φ z‖ ≤ C * ((1 + ‖z.1‖) ^ (-N) * (1 + ‖z.2‖) ^ (-((d : ℝ) + 1))))
    (x : Pos d) :
    ‖vint Φ x‖ ≤ C * (∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) * (1 + ‖x‖) ^ (-N) := by
  unfold vint
  calc ‖∫ v, Φ (x, v)‖ ≤ ∫ v : Pos d, C * (1 + ‖x‖) ^ (-N) * (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := by
        refine norm_integral_le_of_norm_le (integrable_vweight.const_mul _)
          (ae_of_all _ fun v => ?_)
        have := hC (x, v)
        simp only at this
        linarith [mul_assoc C ((1 + ‖x‖) ^ (-N)) ((1 + ‖v‖) ^ (-((d : ℝ) + 1)))]
    _ = _ := by rw [integral_const_mul]; ring

theorem hasFDerivAt_vint [CompleteSpace F] {N : ℝ} (hN : 0 ≤ N) {Φ : ι → Phase d → F}
    (h : PhaseDecay N Φ) (i : ι) (x₀ : Pos d) :
    HasFDerivAt (vint (Φ i)) (vint (dx (Φ i)) x₀) x₀ := by
  have hdiff : Differentiable ℝ (Φ i) := (h.1 i).differentiable (by simp)
  obtain ⟨C1, hC1⟩ := h.dx.bound
  have hC1' : 0 ≤ C1 := by
    have h0 := (norm_nonneg _).trans (hC1 i (0, 0))
    have hp : 0 < (1 + ‖(0 : Phase d).1‖) ^ (-N) * (1 + ‖(0 : Phase d).2‖) ^ (-((d : ℝ) + 1)) := by
      positivity
    exact nonneg_of_mul_nonneg_left h0 hp
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun x v => dx (Φ i) (x, v))
    (ball_mem_nhds x₀ one_pos)
    (Eventually.of_forall fun x => (integrable_section h i x).1)
    (integrable_section h i x₀) (integrable_section h.dx i x₀).1
    (bound := fun v => C1 * (1 + ‖v‖) ^ (-((d : ℝ) + 1)))
    (ae_of_all _ fun v x _ => ?_) (integrable_vweight.const_mul _)
    (ae_of_all _ fun v x _ => ?_)
  · have := hC1 i (x, v)
    simp only at this
    have hw1 := weight_le_one (d := d) hN x
    have hw0 := weight_nonneg (d := d) (-((d : ℝ) + 1) * -1) v
    calc ‖dx (Φ i) (x, v)‖ ≤ C1 * ((1 + ‖x‖) ^ (-N) * (1 + ‖v‖) ^ (-((d : ℝ) + 1))) := this
      _ ≤ C1 * (1 * (1 + ‖v‖) ^ (-((d : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw1
            (Real.rpow_nonneg (by positivity) _)) hC1'
      _ = C1 * (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := by ring
  · have h2 := (hdiff (x, v)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x v)
    exact h2

theorem fderiv_vint [CompleteSpace F] {N : ℝ} (hN : 0 ≤ N) {Φ : ι → Phase d → F}
    (h : PhaseDecay N Φ) (i : ι) : fderiv ℝ (vint (Φ i)) = vint (dx (Φ i)) :=
  funext fun x => (hasFDerivAt_vint hN h i x).fderiv

theorem contDiff_vint_nat {N : ℝ} (hN : 0 ≤ N) (n : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {Φ : ι → Phase d → F}, PhaseDecay N Φ → ∀ i, ContDiff ℝ n (vint (Φ i)) := by
  induction n with
  | zero =>
    intro F _ _ _ Φ h i
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.2 fun x => (hasFDerivAt_vint hN h i x).continuousAt
  | succ n ih =>
    intro F _ _ _ Φ h i
    exact (contDiff_succ_iff_hasFDerivAt (n := n)).2
      ⟨_, ih h.dx i, fun x => hasFDerivAt_vint hN h i x⟩

theorem iteratedFDeriv_vint_bound {N : ℝ} (hN : 0 ≤ N) (k : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {Φ : ι → Phase d → F}, PhaseDecay N Φ →
      ∃ C : ℝ, ∀ i x, ‖iteratedFDeriv ℝ k (vint (Φ i)) x‖ ≤ C * (1 + ‖x‖) ^ (-N) := by
  induction k with
  | zero =>
    intro F _ _ _ Φ h
    obtain ⟨C, hC⟩ := h.bound
    exact ⟨_, fun i x => by rw [norm_iteratedFDeriv_zero]; exact norm_vint_le (hC i) x⟩
  | succ k ih =>
    intro F _ _ _ Φ h
    obtain ⟨C, hC⟩ := ih h.dx
    refine ⟨C, fun i x => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, fderiv_vint hN h i]
    exact hC i x

theorem decayAll_vint [CompleteSpace F] {N : ℝ} (hN : 0 ≤ N) {Φ : ι → Phase d → F}
    (h : PhaseDecay N Φ) : DecayAllU N (fun i => vint (Φ i)) :=
  ⟨fun i => contDiff_infty.2 fun n => contDiff_vint_nat hN n h i,
    fun k => iteratedFDeriv_vint_bound hN k h⟩

/-- Spatial densities of a family of smooth rapidly decreasing phase-space functions (uniform
constants): all derivatives decay to every natural order, uniformly. -/
theorem decayAll_spatialDensity {φ : ι → Phase d → ℝ}
    (hφ : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ i))
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ i z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (φ i) z‖ ≤ C) (N : ℕ) :
    DecayAllU (N : ℝ) (fun i => spatialDensity (φ i)) :=
  decayAll_vint (Nat.cast_nonneg N) (phaseDecay_of_decay hφ hdec N)

theorem decayAll_gradient {N : ℝ} {ρ : ι → Pos d → ℝ} (h : DecayAllU N ρ) :
    DecayAllU N (fun i => gradient (ρ i)) := by
  have he : ∀ i, gradient (ρ i) = (InnerProductSpace.toDual ℝ (Pos d)).symm ∘ fderiv ℝ (ρ i) :=
    fun _ => rfl
  have hc : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ (ρ i)) :=
    fun i => (h.1 i).fderiv_right (by simp)
  refine ⟨fun i => ?_, fun k => ?_⟩
  · beta_reduce; rw [he]; exact (InnerProductSpace.toDual ℝ (Pos d)).symm.contDiff.comp (hc i)
  · obtain ⟨C, hC⟩ := h.2 (k + 1)
    refine ⟨C, fun i x => ?_⟩
    beta_reduce
    rw [he, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, norm_iteratedFDeriv_fderiv]
    exact hC i x

theorem decayAll_gradient_spatialDensity {φ : ι → Phase d → ℝ}
    (hφ : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ i))
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ i z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (φ i) z‖ ≤ C) (N : ℕ) :
    DecayAllU (N : ℝ) (fun i => gradient (spatialDensity (φ i))) :=
  decayAll_gradient (decayAll_spatialDensity hφ hdec N)

/-- A time slice of a function that is `C^∞` on `Icc a b ×ˢ univ` is `C^∞`. -/
theorem contDiff_slice {a b t : ℝ} (ht : t ∈ Icc a b) {f : ℝ → Phase d → ℝ}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry f) (Icc a b ×ˢ univ)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f t) := by
  have h := hf.comp_contDiff (contDiff_const.prodMk contDiff_id)
    (fun z => (mk_mem_prod ht (mem_univ z) : ((t, z) : ℝ × Phase d) ∈ Icc a b ×ˢ univ))
  exact h

end KineticRiesz.Impl.LaneD.SpatialDecay
