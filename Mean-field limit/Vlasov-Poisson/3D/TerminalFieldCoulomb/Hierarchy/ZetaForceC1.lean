import Mathlib
import TerminalFieldCoulomb.Hierarchy.AuxFlowVolume

/-!
# `C¹` regularity, force bound, Liouville and boxes for the ζ/j-regularized auxiliary flow
(supporting estimate `hier_smooth_regularity`, partial; manuscript the corresponding source passage)

Source (the corresponding source passage). "After subtracting the Brownian velocity increments, the smooth auxiliary flow
preserves phase volume. … The density given the noise history is the transported initial
density. It and its phase derivatives are bounded and supported in the boxes
`|vᵢ − √(2ν)Wᵢ(s)| ≤ C`, `|xᵢ − √(2ν)∫₀ˢ Wᵢ| ≤ C` by integration of the bounded regularized
acceleration."

Formal content, for `0 < ζ`, `0 < a`, a continuous positive threshold `b` (only continuous in
time) and a `C¹` prescribed field `E` with jointly continuous `D_xE` (e.g. `E_j`):
* `hasFDerivAt_clip`: `D c_β(y) = D c_1(β⁻¹ y)`, jointly continuous in `(β, y)` for `β > 0`;
* `zetaAuxForceDeriv`, `hasFDerivAt_zetaAuxForce`, `continuous_uncurry_zetaAuxForceDeriv`: the
  force `x ↦ F(t,x)` is differentiable with derivative jointly continuous in `(t, x)`;
* `exists_bound_zetaAuxForce`: `|Fᵢ| ≤ C_ψ(ζ⁻² + a⁻²) + M + 2b(s)` if `|E| ≤ M`;
* `isC1Field_zetaNoiseShift`: the `IsC1Field` discharge of the noise-shifted field;
  `measurePreserving_zetaAuxPath`: the path map `y₀ ↦ Y(y₀)(t)` preserves phase volume;
* `zetaAuxPath_transported_density`: a measure-preserving inverse `Ψ_t` exists and the law at time
  `t` given the noise has density `G₀ ∘ Ψ_t`;
* `norm_pos_sub_noise_le`: the position box `|X(t) − X(0) − tV(0) − ∫₀ᵗ noise_v| ≤ C_F t²`
  (the velocity box is `norm_vel_sub_noise_le`).

Still open in this node: second-order variational bounds, bounds on phase derivatives of the
transported density, polynomial-weight integrability of the densities, marked `H_k` and fluxes,
the forward equation and the time-integrated `L^q` identity.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology Metric MeasureTheory
open scoped NNReal ContDiff
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {ψ : Space → ℝ} {ξ : ℝ → ℝ} {N : ℕ}

/-- `D c_β(y) = D c_1(β⁻¹ y)` for `β > 0`. -/
theorem hasFDerivAt_clip (hξ : IsClipProfile ξ) {β : ℝ} (hβ : 0 < β) (y : Space) :
    HasFDerivAt (clip ξ β) (fderiv ℝ (clip ξ 1) (β⁻¹ • y)) y := by
  have e : clip ξ β = fun y => β • clip ξ 1 (β⁻¹ • y) := funext (clip_scale β hβ)
  have hd : HasFDerivAt (clip ξ 1) (fderiv ℝ (clip ξ 1) (β⁻¹ • y)) (β⁻¹ • y) :=
    ((contDiff_clip_one hξ).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hl : HasFDerivAt (fun y : Space => β⁻¹ • y) (β⁻¹ • ContinuousLinearMap.id ℝ Space) y :=
    (hasFDerivAt_id y).const_smul β⁻¹
  have h := (hd.comp y hl).const_smul β
  rw [e]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun h' => ?_)
  simp [smul_smul, mul_inv_cancel₀ hβ.ne']

theorem contDiff_zetaPairForce (hψ : IsRadialMollifier ψ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    (N : ℕ) (i : Fin N) : ContDiff ℝ ∞ fun x : Cfg N => zetaPairForce ψ ζ a N x i := by
  unfold zetaPairForce
  refine ContDiff.const_smul _ (ContDiff.sum fun j _ => ?_)
  have hl : ContDiff ℝ ∞ fun x : Cfg N => x i - x j :=
    (contDiff_apply ℝ Space i).sub (contDiff_apply ℝ Space j)
  exact (((hψ.contDiff_kernelSmooth hζ).of_le (WithTop.coe_le_coe.2 le_top)).comp hl).sub
    (((hψ.contDiff_kernelSmooth ha).of_le (WithTop.coe_le_coe.2 le_top)).comp hl)

theorem contDiff_empSmoothField_apply (hψ : IsRadialMollifier ψ) {a : ℝ} (ha : 0 < a) (N : ℕ)
    (i : Fin N) : ContDiff ℝ ∞ fun x : Cfg N => empSmoothField ψ a N x (x i) :=
  contDiff_pi.1 (contDiff_empSmoothField hψ ha N) i

/-- The spatial derivative of the `i`-th component of the ζ-regularized auxiliary force. -/
noncomputable def zetaAuxForceDerivI (ψ : Space → ℝ) (ξ : ℝ → ℝ) (ζ a : ℝ) (b : ℝ → ℝ)
    (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space) (N : ℕ) (t : ℝ) (x : Cfg N)
    (i : Fin N) : Cfg N →L[ℝ] Space :=
  fderiv ℝ (fun z : Cfg N => zetaPairForce ψ ζ a N z i) x +
    (DE t (x i)).comp (ContinuousLinearMap.proj i) +
    (fderiv ℝ (clip ξ 1) ((b t)⁻¹ • (empSmoothField ψ a N x (x i) - E t (x i)))).comp
      (fderiv ℝ (fun z : Cfg N => empSmoothField ψ a N z (z i)) x -
        (DE t (x i)).comp (ContinuousLinearMap.proj i))

/-- The spatial derivative `D_x F(t, x)` of the ζ-regularized auxiliary force. -/
noncomputable def zetaAuxForceDeriv (ψ : Space → ℝ) (ξ : ℝ → ℝ) (ζ a : ℝ) (b : ℝ → ℝ)
    (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space) (N : ℕ) (t : ℝ) (x : Cfg N) :
    Cfg N →L[ℝ] Cfg N :=
  ContinuousLinearMap.pi fun i => zetaAuxForceDerivI ψ ξ ζ a b E DE N t x i

/-- **`C¹` of the ζ/j-regularized auxiliary force in `x`** (the corresponding source passage): for a `C¹` prescribed field
`E` (e.g. `E_j`), `0 < ζ`, `0 < a`, and a continuous positive threshold `b` (only continuous in
`s`), the force `x ↦ F(t, x)` has derivative `zetaAuxForceDeriv` at every `(t, x)`. -/
theorem hasFDerivAt_zetaAuxForce (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ}
    (hζ : 0 < ζ) (ha : 0 < a) {b : ℝ → ℝ} (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE) (N : ℕ) (t : ℝ)
    (x : Cfg N) :
    HasFDerivAt (fun x : Cfg N => fun i => zetaAuxForce ψ ξ ζ a b E N t x i)
      (zetaAuxForceDeriv ψ ξ ζ a b E DE N t x) x := by
  refine hasFDerivAt_pi.2 fun i => ?_
  have hP : HasFDerivAt (fun z : Cfg N => zetaPairForce ψ ζ a N z i)
      (fderiv ℝ (fun z : Cfg N => zetaPairForce ψ ζ a N z i) x) x :=
    ((contDiff_zetaPairForce hψ hζ ha N i).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hA : HasFDerivAt (fun z : Cfg N => empSmoothField ψ a N z (z i))
      (fderiv ℝ (fun z : Cfg N => empSmoothField ψ a N z (z i)) x) x :=
    ((contDiff_empSmoothField_apply hψ ha N i).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hEi : HasFDerivAt (fun z : Cfg N => E t (z i))
      ((DE t (x i)).comp (ContinuousLinearMap.proj i)) x :=
    (hE.hasFDerivAt t (x i)).comp x (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Space) i).hasFDerivAt
  have hC := (hasFDerivAt_clip hξ (hbpos t) (empSmoothField ψ a N x (x i) - E t (x i))).comp x
    (hA.sub hEi)
  exact (hP.add hEi).add hC

theorem continuous_uncurry_zetaAuxForceDeriv (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ)
    {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a) {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE)
    (N : ℕ) : Continuous (uncurry (zetaAuxForceDeriv ψ ξ ζ a b E DE N)) := by
  have hI : ∀ i, Continuous fun p : ℝ × Cfg N => zetaAuxForceDerivI ψ ξ ζ a b E DE N p.1 p.2 i := by
    intro i
    have hxi : Continuous fun p : ℝ × Cfg N => p.2 i := (continuous_apply i).comp continuous_snd
    have hDEi : Continuous fun p : ℝ × Cfg N => DE p.1 (p.2 i) :=
      hE.continuous_deriv.comp (continuous_fst.prodMk hxi)
    have hEi : Continuous fun p : ℝ × Cfg N => E p.1 (p.2 i) :=
      hE.continuous.comp (continuous_fst.prodMk hxi)
    have hDP : Continuous fun p : ℝ × Cfg N =>
        fderiv ℝ (fun z : Cfg N => zetaPairForce ψ ζ a N z i) p.2 :=
      ((contDiff_zetaPairForce hψ hζ ha N i).continuous_fderiv (by simp)).comp continuous_snd
    have hDA : Continuous fun p : ℝ × Cfg N =>
        fderiv ℝ (fun z : Cfg N => empSmoothField ψ a N z (z i)) p.2 :=
      ((contDiff_empSmoothField_apply hψ ha N i).continuous_fderiv (by simp)).comp continuous_snd
    have hAv : Continuous fun p : ℝ × Cfg N => empSmoothField ψ a N p.2 (p.2 i) :=
      (contDiff_empSmoothField_apply hψ ha N i).continuous.comp continuous_snd
    have hbinv : Continuous fun p : ℝ × Cfg N => (b p.1)⁻¹ :=
      (hb.comp continuous_fst).inv₀ fun p => (hbpos p.1).ne'
    have hDc : Continuous fun p : ℝ × Cfg N =>
        fderiv ℝ (clip ξ 1) ((b p.1)⁻¹ • (empSmoothField ψ a N p.2 (p.2 i) - E p.1 (p.2 i))) :=
      ((contDiff_clip_one hξ).continuous_fderiv (by simp)).comp (hbinv.smul (hAv.sub hEi))
    have hproj : Continuous fun _ : ℝ × Cfg N =>
        (ContinuousLinearMap.proj i : Cfg N →L[ℝ] Space) := continuous_const
    exact (hDP.add (hDEi.clm_comp hproj)).add (hDc.clm_comp (hDA.sub (hDEi.clm_comp hproj)))
  refine continuous_clm_apply.2 fun h => continuous_pi fun i => ?_
  simp only [uncurry, zetaAuxForceDeriv, ContinuousLinearMap.pi_apply]
  exact (hI i).clm_apply continuous_const

/-! ### Force bound, Liouville instance and boxes -/

theorem norm_pairAvg_le {g : Space → Space} {K : ℝ} (hg : ∀ z, ‖g z‖ ≤ K) (N : ℕ) (x : Cfg N)
    (i : Fin N) (S : Finset (Fin N)) : ‖(N : ℝ)⁻¹ • ∑ j ∈ S, g (x i - x j)‖ ≤ K := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hg 0)
  have hN : 0 < (N : ℝ) := by exact_mod_cast Fin.pos i
  have hcard : (S.card : ℝ) ≤ N := by
    have := Finset.card_le_univ S
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (N : ℝ)⁻¹ * ‖∑ j ∈ S, g (x i - x j)‖ ≤ (N : ℝ)⁻¹ * (S.card * K) := by
        gcongr
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum fun j _ => hg _).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ)⁻¹ * (N * K) := by gcongr
    _ = K := by field_simp

/-- **Force bound** (the corresponding source passage: "bounded regularized acceleration"): there is `C_ψ ≥ 0` such that
for `0 < ζ`, `0 < a`, `|E| ≤ M` and `b(s) > 0`,
`|F_i(s, x)| ≤ C_ψ (ζ⁻² + a⁻²) + M + 2 b(s)`. -/
theorem exists_bound_zetaAuxForce (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ζ a : ℝ), 0 < ζ → 0 < a → ∀ (b : ℝ → ℝ) (E : ℝ → Space → Space)
      (M : ℝ), (∀ s x, ‖E s x‖ ≤ M) → ∀ (N : ℕ) (s : ℝ), 0 < b s → ∀ (x : Cfg N) (i : Fin N),
        ‖zetaAuxForce ψ ξ ζ a b E N s x i‖ ≤ C * ((ζ ^ 2)⁻¹ + (a ^ 2)⁻¹) + M + 2 * b s := by
  obtain ⟨C, hC0, hC⟩ := hψ.exists_bound_kernelSmooth_zero
  have hk : ∀ c : ℝ, 0 < c → ∀ z, ‖kernelSmooth ψ c z‖ ≤ C * (c ^ 2)⁻¹ := fun c hc z =>
    (hC c hc z).trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ hc.le (le_max_right _ _) 2)) hC0)
  refine ⟨C, hC0, fun ζ a hζ ha b E M hM N s hb x i => ?_⟩
  have hP : ‖zetaPairForce ψ ζ a N x i‖ ≤ C * ((ζ ^ 2)⁻¹ + (a ^ 2)⁻¹) := by
    unfold zetaPairForce
    refine norm_pairAvg_le (g := fun z => kernelSmooth ψ ζ z - kernelSmooth ψ a z)
      (fun z => (norm_sub_le _ _).trans ?_) N x i _
    rw [mul_add]; exact add_le_add (hk ζ hζ z) (hk a ha z)
  unfold zetaAuxForce
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hP (hM _ _)))
    (norm_clipTerm_le hξ hb E a N x i))

/-- The force as a function `ℝ → Cfg N → Cfg N`. -/
noncomputable def zetaAuxForceVec (ψ : Space → ℝ) (ξ : ℝ → ℝ) (ζ a : ℝ) (b : ℝ → ℝ)
    (E : ℝ → Space → Space) (N : ℕ) : ℝ → Cfg N → Cfg N :=
  fun s x i => zetaAuxForce ψ ξ ζ a b E N s x i

/-- **The `IsC1Field` discharge** for the noise-shifted ζ/j-regularized auxiliary field (the corresponding source passage):
for a `C¹` prescribed field `E` and every continuous noise path. -/
theorem isC1Field_zetaNoiseShift (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ}
    (hζ : 0 < ζ) (ha : 0 < a) {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE)
    (N : ℕ) {w : ℝ → Cfg N} (hw : Continuous w) :
    IsC1Field (noiseShiftField (zetaAuxForceVec ψ ξ ζ a b E N) w)
      (noiseShiftDeriv (zetaAuxForceDeriv ψ ξ ζ a b E DE N)) := by
  refine isC1Field_noiseShiftField ?_ (fun T => ?_) (fun t x => ?_)
    (continuous_uncurry_zetaAuxForceDeriv hψ hξ hζ ha hb hbpos hE N) hw
  · exact continuous_snd.comp
      (continuous_zetaAuxDrift hψ hξ hζ ha hb hbpos hE.continuous N |>.comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)) :
        Continuous fun p : ℝ × Cfg N => zetaAuxDrift ψ ξ ζ a b E N p.1 (p.2, 0))
  · obtain ⟨C, hC⟩ := exists_lipschitzWith_zetaAuxDrift hψ hξ hζ ha N
    obtain ⟨KE, hKE⟩ := hE.lipschitz T
    refine ⟨C KE, fun t ht => ?_⟩
    have h := (hC b E t KE (hbpos t) (hKE t ht))
    refine LipschitzWith.of_dist_le_mul fun x x' => ?_
    have h1 := h.dist_le_mul ((x, 0) : PS N) (x', 0)
    have h2 : dist (zetaAuxForceVec ψ ξ ζ a b E N t x) (zetaAuxForceVec ψ ξ ζ a b E N t x') ≤
        dist (zetaAuxDrift ψ ξ ζ a b E N t (x, 0)) (zetaAuxDrift ψ ξ ζ a b E N t (x', 0)) := by
      unfold zetaAuxDrift zetaAuxForceVec
      rw [Prod.dist_eq]
      exact le_max_right _ _
    have h3 : dist ((x, 0) : PS N) (x', 0) = dist x x' := by simp [Prod.dist_eq]
    rw [h3] at h1
    exact h2.trans h1
  · exact hasFDerivAt_zetaAuxForce hψ hξ hζ ha hbpos hE N t x

/-- **Phase-volume preservation** of the ζ/j-regularized auxiliary path map (the corresponding source passage, the corresponding source passage) for a
`C¹` prescribed field: for a fixed continuous noise path and `t ≥ 0`, if `Y(y₀)` is a global
path solution from every initial point, then `y₀ ↦ Y(y₀)(t)` preserves Lebesgue measure. -/
theorem measurePreserving_zetaAuxPath (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ)
    {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a) {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE)
    (N : ℕ) {ν : ℝ} {W : ℝ≥0 → Fin N × Fin 3 → ℝ} (hW : Continuous W) {Y : PS N → ℝ → PS N}
    (hY : ∀ y₀, HRS.IsPathSolution (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) W y₀ ⊤ (Y y₀))
    {t : ℝ} (ht : 0 ≤ t) : MeasurePreserving (fun y₀ => Y y₀ t) volume volume := by
  have hC := isC1Field_zetaNoiseShift hψ hξ hζ ha hb hbpos hE N (continuous_noiseVel ν hW)
  have hFc : Continuous (uncurry (zetaAuxForceVec ψ ξ ζ a b E N)) := by
    have := hC.lip.continuous
    exact continuous_snd.comp (this.comp (continuous_fst.prodMk
      (continuous_snd.prodMk continuous_const)) :
        Continuous fun p : ℝ × Cfg N => noiseShiftField (zetaAuxForceVec ψ ξ ζ a b E N)
          (noiseVel ν W) p.1 (p.2, 0))
  exact measurePreserving_pathSolution hFc hW hC hY ht

/-- **The density given the noise history is the transported initial density** (the corresponding source passage). For a
fixed continuous noise path and `t ≥ 0`, with `Y(y₀)` a global path solution from every initial
point, there is a measure-preserving inverse `Ψ_t` of the path map `y₀ ↦ Y(y₀)(t)`, and for every
initial density `G₀` and observable `g`, `∫ g(Y(y₀)(t)) G₀(y₀) dy₀ = ∫ g(z) G₀(Ψ_t z) dz`, i.e.
the law at time `t` given the noise has density `G₀ ∘ Ψ_t`. -/
theorem zetaAuxPath_transported_density (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ)
    {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a) {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE)
    (N : ℕ) {ν : ℝ} {W : ℝ≥0 → Fin N × Fin 3 → ℝ} (hW : Continuous W) {Y : PS N → ℝ → PS N}
    (hY : ∀ y₀, HRS.IsPathSolution (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) W y₀ ⊤ (Y y₀))
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ Ψ : PS N ≃ₜ PS N, MeasurePreserving Ψ volume volume ∧ (∀ y₀, Ψ (Y y₀ t) = y₀) ∧
      (∀ z, Y (Ψ z) t = z) ∧ ∀ g G₀ : PS N → ℝ,
        ∫ y₀, g (Y y₀ t) * G₀ y₀ = ∫ z, g z * G₀ (Ψ z) := by
  have hC := isC1Field_zetaNoiseShift hψ hξ hζ ha hb hbpos hE N (continuous_noiseVel ν hW)
  have hFc : Continuous (uncurry (zetaAuxForceVec ψ ξ ζ a b E N)) := by
    have := hC.lip.continuous
    exact continuous_snd.comp (this.comp (continuous_fst.prodMk
      (continuous_snd.prodMk continuous_const)) :
        Continuous fun p : ℝ × Cfg N => noiseShiftField (zetaAuxForceVec ψ ξ ζ a b E N)
          (noiseVel ν W) p.1 (p.2, 0))
  set n := HRS.addNoise (noiseVec N ν) W t with hn
  have hΦ : ∀ y₀, Y y₀ t = hC.lip.flow 0 y₀ t + n := fun y₀ =>
    pathSolution_eq_flow_add_noise hFc hW hC (hY y₀) ht (WithTop.coe_lt_top t)
  let Ψ : PS N ≃ₜ PS N := (Homeomorph.subRight n).trans (hC.lip.flowHomeomorph t 0)
  have hΨ : ∀ z, Ψ z = hC.lip.flow t (z - n) 0 := fun z => rfl
  have hmp : MeasurePreserving Ψ volume volume := by
    have := Measure.prod.instIsAddHaarMeasure (volume : Measure (Cfg N)) (volume : Measure (Cfg N))
    exact (measurePreserving_noiseShift_flow hC t 0).comp (measurePreserving_sub_right volume n)
  have h1 : ∀ y₀, Ψ (Y y₀ t) = y₀ := fun y₀ => by
    rw [hΨ, hΦ, add_sub_cancel_right, hC.lip.flow_flow_self]
  have h2 : ∀ z, Y (Ψ z) t = z := fun z => by
    rw [hΦ, hΨ, hC.lip.flow_flow_self, sub_add_cancel]
  refine ⟨Ψ, hmp, h1, h2, fun g G₀ => ?_⟩
  have := hmp.integral_comp Ψ.measurableEmbedding (fun y₀ => g (Y y₀ t) * G₀ y₀)
  rw [← this]
  simp only [h2]

/-- **Position box** (the corresponding source passage): with `|F| ≤ C_F` on `[0, t]`,
`|X(t) − X(0) − t V(0) − ∫₀ᵗ noise_v| ≤ C_F t²`. -/
theorem norm_pos_sub_noise_le {F : ℝ → Cfg N → Cfg N} {ν : ℝ}
    {W : ℝ≥0 → Fin N × Fin 3 → ℝ} (hW : Continuous W) {y₀ : PS N} {τ : WithTop ℝ}
    {y : ℝ → PS N} (hy : HRS.IsPathSolution (fun t y => (y.2, F t y.1)) (noiseVec N ν) W y₀ τ y)
    {t CF : ℝ} (ht : 0 ≤ t) (htτ : (t : WithTop ℝ) < τ) (hF : ∀ s ∈ Icc 0 t, ∀ x, ‖F s x‖ ≤ CF) :
    ‖(y t).1 - y₀.1 - t • y₀.2 - ∫ s in Icc 0 t, noiseVel ν W s‖ ≤ CF * t * t := by
  obtain ⟨hyc, hi, he⟩ := hy.2 t ht htτ
  have hnc := continuous_noiseVel ν hW
  have hvc : ContinuousOn (fun s => (y s).2) (Icc 0 t) := continuous_snd.comp_continuousOn hyc
  have hvi : IntegrableOn (fun s => (y s).2) (Icc 0 t) := hvc.integrableOn_compact isCompact_Icc
  have hni : IntegrableOn (noiseVel ν W) (Icc 0 t) := hnc.integrableOn_Icc
  have e1 : (y t).1 - y₀.1 = ∫ s in Icc 0 t, (y s).2 := by
    have h1 := congrArg Prod.fst he
    rw [show (∑ k, W (Real.toNNReal t) k • noiseVec N ν k) =
      HRS.addNoise (noiseVec N ν) W t from rfl, addNoise_eq] at h1
    simp only [Prod.fst_add, add_zero] at h1
    have hs : (∫ s in Icc 0 t, ((y s).2, F s (y s).1)).1 = ∫ s in Icc 0 t, (y s).2 :=
      ((ContinuousLinearMap.fst ℝ (Cfg N) (Cfg N)).integral_comp_comm hi).symm
    rw [h1, hs]; abel
  have e2 : (y t).1 - y₀.1 - t • y₀.2 - ∫ s in Icc 0 t, noiseVel ν W s =
      ∫ s in Icc 0 t, ((y s).2 - y₀.2 - noiseVel ν W s) := by
    have hci : IntegrableOn (fun _ : ℝ => y₀.2) (Icc 0 t) := integrableOn_const (by simp)
    have i1 : (∫ s in Icc 0 t, ((y s).2 - y₀.2 - noiseVel ν W s)) =
        (∫ s in Icc 0 t, ((y s).2 - y₀.2)) - ∫ s in Icc 0 t, noiseVel ν W s :=
      integral_sub (hvi.sub hci) hni
    have i2 : (∫ s in Icc 0 t, ((y s).2 - y₀.2)) =
        (∫ s in Icc 0 t, (y s).2) - ∫ s in Icc 0 t, y₀.2 := integral_sub hvi hci
    rw [i1, i2, e1, setIntegral_const, Real.volume_real_Icc_of_le ht, sub_zero]
  rw [e2]
  calc ‖∫ s in Icc 0 t, ((y s).2 - y₀.2 - noiseVel ν W s)‖ ≤ (CF * t) * volume.real (Icc 0 t) :=
        norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top fun s hs =>
          (norm_vel_sub_noise_le hy hs.1 ((WithTop.coe_le_coe.2 hs.2).trans_lt htτ)
            fun r hr x => hF r ⟨hr.1, hr.2.trans hs.2⟩ x).trans
            (mul_le_mul_of_nonneg_left hs.2 ((norm_nonneg _).trans (hF 0 ⟨le_rfl, ht⟩ 0)))
    _ = CF * t * t := by rw [Real.volume_real_Icc_of_le ht, sub_zero]

end TerminalFieldCoulomb.Hierarchy
