import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarkedPieces
import TerminalFieldCoulomb.Hierarchy.MarkedGenSplit
import TerminalFieldCoulomb.Hierarchy.AuxEnergyTail
import TerminalFieldCoulomb.Comparison.Instances
import TerminalFieldCoulomb.Comparison.FarField

/-!
# The weight calculus of `eq:normineq` (`cmp_norm_ineq`, the corresponding source passage)

On the marked carrier `Fin k → Phase1` (the carrier of `markedMarginal`), with a `C²`,
nonnegative pair potential `G` with force `KG` (`DG(x) = −⟪KG(x), ·⟫` everywhere):

* `retEnergy N G = e_k`, `retWeight N G = P_k = (1 + e_k/k)^{8k}` (the registered
  `Comparison.energyE` / `Comparison.weightP` composed with `WithLp.toLp`), and
  `logWeight N G = φ = 8k log(1 + e_k/k) = log P_k` (`logWeight_eq_log`, `exp_logWeight`).
* `fderiv_logWeight_vIn`: `∇_{vᵢ}φ · X = 16k ⟪vᵢ, X⟫ / Q`, `Q = k + e_k`.
* `sum_norm_sq_velGrad_logWeight_le`: `|∇_V φ|² ≤ 64k` (uses `Q ≥ k + |V|²`).
* `velLap_logWeight`: `Δ_V φ = 16k(3k/Q − 2|V|²/Q²)`, and `velLap_logWeight_nonneg`: `Δ_V φ ≥ 0`
  (the Laplacian in the form used by `retGen`).
* `dRetEnergy_retField`: with the retained transport field of `𝓛_k` (`retField`, force
  `kLoc = K_ζ − K_a`, odd), the internal force cancels the derivative of the potential,
  `𝓛_k e_k = 2∑ᵢ(vᵢ·xᵢ + Eᵢ·vᵢ)`; `abs_retTransport_logWeight_le`: `|𝓛_k φ| ≤ 8(2 + M_E²) k`.
* `weightBracket_le`: `𝓛_k φ + ν|∇_Vφ|² − ν(1 − 2/q)Δ_Vφ ≤ (8(2 + M_E²) + 64ν) k` (`q ≥ 2`).
* `zetaPotential_weight_hyp`: the ζ-regularized local potential `g*ψ_ζ − g*ψ_a` (the corresponding source passage: "the
  regularized local potential … in both the generator and its internal energy") satisfies all
  hypotheses, with force `kLoc ψ ζ a` at every point including the origin.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology Finset
open scoped RealInnerProductSpace
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence

variable {N k : ℕ} {G : Space → ℝ} {KG : Space → Space}

/-- `e_k` on the marked carrier `Fin k → Phase1` (the registered `Comparison.energyE`). -/
noncomputable def retEnergy (N : ℕ) (G : Space → ℝ) {k : ℕ} (Z : Fin k → Phase1) : ℝ :=
  Comparison.energyE N G (fun i => WithLp.toLp 2 (Z i))

/-- `P_k = (1 + e_k/k)^{8k}` on the marked carrier (the registered `Comparison.weightP`). -/
noncomputable def retWeight (N : ℕ) (G : Space → ℝ) {k : ℕ} (Z : Fin k → Phase1) : ℝ :=
  Comparison.weightP N G (fun i => WithLp.toLp 2 (Z i))

/-- `φ = log P_k = 8k log(1 + e_k/k)`. -/
noncomputable def logWeight (N : ℕ) (G : Space → ℝ) {k : ℕ} (Z : Fin k → Phase1) : ℝ :=
  8 * k * Real.log (1 + retEnergy N G Z / k)

theorem retEnergy_eq (Z : Fin k → Phase1) :
    retEnergy N G Z = ∑ i, (1 + ‖(Z i).1‖ ^ 2 + ‖(Z i).2‖ ^ 2) +
      (2 / (N : ℝ)) * ∑ i, ∑ j ∈ Ioi i, G ((Z i).1 - (Z j).1) := by
  unfold retEnergy Comparison.energyE
  congr 2
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.filter_lt_eq_Ioi]
  rfl

theorem retEnergy_nonneg (hG : ∀ x, 0 ≤ G x) (Z : Fin k → Phase1) : 0 ≤ retEnergy N G Z :=
  Comparison.energyE_nonneg hG _

theorem sum_vel_le_retEnergy (hG : ∀ x, 0 ≤ G x) (Z : Fin k → Phase1) :
    (k : ℝ) + ∑ i, ‖(Z i).2‖ ^ 2 ≤ retEnergy N G Z := by
  rw [retEnergy_eq]
  have h1 : (k : ℝ) + ∑ i, ‖(Z i).2‖ ^ 2 ≤ ∑ i, (1 + ‖(Z i).1‖ ^ 2 + ‖(Z i).2‖ ^ 2) := by
    rw [show (k : ℝ) = ∑ _i : Fin k, (1 : ℝ) by simp, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg ‖(Z i).1‖]
  have h2 : 0 ≤ (2 / (N : ℝ)) * ∑ i, ∑ j ∈ Ioi i, G ((Z i).1 - (Z j).1) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hG _)
  linarith

theorem logWeight_eq_log (Z : Fin k → Phase1) :
    logWeight N G Z = Real.log (retWeight N G Z) := by
  unfold logWeight retWeight Comparison.weightP retEnergy
  rw [Real.log_pow]; push_cast; ring

theorem exp_logWeight (hG : ∀ x, 0 ≤ G x) (Z : Fin k → Phase1) :
    Real.exp (logWeight N G Z) = retWeight N G Z := by
  rw [logWeight_eq_log, retWeight, Real.exp_log (Comparison.weightP_pos hG _)]

/-- The explicit derivative of `e_k`. -/
noncomputable def dRetEnergy (N : ℕ) (KG : Space → Space) {k : ℕ} (Z D : Fin k → Phase1) : ℝ :=
  ∑ i, (2 * ⟪(Z i).1, (D i).1⟫ + 2 * ⟪(Z i).2, (D i).2⟫) -
    (2 / (N : ℝ)) * ∑ i, ∑ j ∈ Ioi i, ⟪KG ((Z i).1 - (Z j).1), (D i).1 - (D j).1⟫

theorem hasDerivAt_retEnergy_line (hGK : ∀ x, HasFDerivAt G (-(innerSL ℝ (KG x))) x)
    (Z D : Fin k → Phase1) :
    HasDerivAt (fun r : ℝ => retEnergy N G (Z + r • D)) (dRetEnergy N KG Z D) 0 := by
  have e : (fun r : ℝ => retEnergy N G (Z + r • D)) = fun r =>
      ∑ i, (1 + ‖(Z i).1 + r • (D i).1‖ ^ 2 + ‖(Z i).2 + r • (D i).2‖ ^ 2) +
      (2 / (N : ℝ)) * ∑ i, ∑ j ∈ Ioi i, G (((Z i).1 - (Z j).1) + r • ((D i).1 - (D j).1)) := by
    funext r
    rw [retEnergy_eq]
    simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd]
    congr 2
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1; rw [smul_sub]; abel
  rw [e, dRetEnergy, sub_eq_add_neg, ← mul_neg, ← Finset.sum_neg_distrib]
  refine HasDerivAt.add (HasDerivAt.fun_sum fun i _ => ?_) (HasDerivAt.const_mul _ ?_)
  · have h1 : ∀ u d : Space, HasDerivAt (fun r : ℝ => ‖u + r • d‖ ^ 2) (2 * ⟪u, d⟫) 0 := by
      intro u d
      have hl : HasDerivAt (fun r : ℝ => u + r • d) d 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add u
      have := hl.norm_sq
      simpa using this
    have := ((h1 (Z i).1 (D i).1).const_add 1).add (h1 (Z i).2 (D i).2)
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun r => rfl)
  · refine HasDerivAt.fun_sum fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hl : HasDerivAt (fun r : ℝ => ((Z i).1 - (Z j).1) + r • ((D i).1 - (D j).1))
        ((D i).1 - (D j).1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((D i).1 - (D j).1)).const_add ((Z i).1 - (Z j).1)
    have hG' : HasFDerivAt G (-(innerSL ℝ (KG ((Z i).1 - (Z j).1))))
        (((Z i).1 - (Z j).1) + (0 : ℝ) • ((D i).1 - (D j).1)) := by
      simpa using hGK ((Z i).1 - (Z j).1)
    exact (hG'.comp_hasDerivAt (0 : ℝ) hl).congr_deriv (by
      rw [neg_apply, innerSL_apply_apply])

theorem contDiff_retEnergy (hG : ContDiff ℝ 2 G) : ContDiff ℝ 2 (retEnergy (k := k) N G) := by
  have e : retEnergy (k := k) N G = fun Z => ∑ i, (1 + ‖(Z i).1‖ ^ 2 + ‖(Z i).2‖ ^ 2) +
      (2 / (N : ℝ)) * ∑ i, ∑ j ∈ Ioi i, G ((Z i).1 - (Z j).1) := funext retEnergy_eq
  rw [e]
  have hp : ∀ i, ContDiff ℝ 2 fun Z : Fin k → Phase1 => Z i := fun i => contDiff_apply ℝ Phase1 i
  refine ContDiff.add (ContDiff.sum fun i _ => ?_) (contDiff_const.mul
    (ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_))
  · exact (contDiff_const.add ((contDiff_fst.comp (hp i)).norm_sq ℝ)).add
      ((contDiff_snd.comp (hp i)).norm_sq ℝ)
  · exact hG.comp ((contDiff_fst.comp (hp i)).sub (contDiff_fst.comp (hp j)))

theorem fderiv_retEnergy_apply (hG : ContDiff ℝ 2 G)
    (hGK : ∀ x, HasFDerivAt G (-(innerSL ℝ (KG x))) x) (Z D : Fin k → Phase1) :
    fderiv ℝ (retEnergy N G) Z D = dRetEnergy N KG Z D :=
  fderiv_apply_of_line ((contDiff_retEnergy hG).differentiable (by norm_num) Z)
    (hasDerivAt_retEnergy_line hGK Z D)

/-! ### The logarithmic profile `t ↦ 8k log(1 + t/k)` -/

/-- `t ↦ 8k log(1 + t/k)`, so that `φ = logProfile k ∘ e_k`. -/
noncomputable def logProfile (k : ℕ) (t : ℝ) : ℝ := 8 * k * Real.log (1 + t / k)

theorem logWeight_eq_comp : logWeight (k := k) N G = logProfile k ∘ retEnergy N G := rfl

theorem logProfile_eventuallyEq (hk : 0 < k) {t₀ : ℝ} (ht : 0 ≤ t₀) :
    logProfile k =ᶠ[𝓝 t₀] fun t => 8 * k * (Real.log (k + t) - Real.log k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hop : ∀ᶠ t in 𝓝 t₀, (0 : ℝ) < k + t :=
    (isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds
      (show (0 : ℝ) < k + t₀ by linarith)
  filter_upwards [hop] with t ht
  unfold logProfile
  rw [show (1 : ℝ) + t / k = (k + t) / k by field_simp, Real.log_div ht.ne' hk'.ne']

theorem hasDerivAt_logForm (hk : 0 < k) {t : ℝ} (ht : (0 : ℝ) < k + t) :
    HasDerivAt (fun t : ℝ => 8 * k * (Real.log (k + t) - Real.log k)) (8 * k / (k + t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (k : ℝ) + t) 1 t := (hasDerivAt_id t).const_add _
  have := ((h1.log ht.ne').sub_const (Real.log k)).const_mul (8 * (k : ℝ))
  convert this using 1
  field_simp

theorem deriv_logProfile_eventuallyEq (hk : 0 < k) {t₀ : ℝ} (ht : 0 ≤ t₀) :
    deriv (logProfile k) =ᶠ[𝓝 t₀] fun t => 8 * k / (k + t) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hop : ∀ᶠ t in 𝓝 t₀, (0 : ℝ) < k + t :=
    (isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds
      (show (0 : ℝ) < k + t₀ by linarith)
  have hop' : ∀ᶠ t in 𝓝 t₀, ∀ᶠ t' in 𝓝 t, (0 : ℝ) < k + t' := hop.eventually_nhds
  filter_upwards [hop, hop'] with t ht ht'
  have heq : logProfile k =ᶠ[𝓝 t] fun t => 8 * k * (Real.log (k + t) - Real.log k) := by
    filter_upwards [ht'] with t'' h''
    unfold logProfile
    rw [show (1 : ℝ) + t'' / k = (k + t'') / k by field_simp, Real.log_div h''.ne' hk'.ne']
  exact ((hasDerivAt_logForm hk ht).congr_of_eventuallyEq heq).deriv

theorem hasDerivAt_logProfile (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (logProfile k) (8 * k / (k + t)) t := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  exact (hasDerivAt_logForm hk (by linarith)).congr_of_eventuallyEq
    (logProfile_eventuallyEq hk ht)

theorem deriv_logProfile (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    deriv (logProfile k) t = 8 * k / (k + t) := (hasDerivAt_logProfile hk ht).deriv

theorem deriv_deriv_logProfile (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    deriv (deriv (logProfile k)) t = -(8 * k / (k + t) ^ 2) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkt : (0 : ℝ) < k + t := by linarith
  rw [(deriv_logProfile_eventuallyEq hk ht).deriv_eq]
  have h1 : HasDerivAt (fun t : ℝ => (k : ℝ) + t) 1 t := (hasDerivAt_id t).const_add _
  have h2 : HasDerivAt (fun y : ℝ => 8 * (k : ℝ) / ((k : ℝ) + y)) _ t :=
    (h1.inv hkt.ne').const_mul (8 * (k : ℝ))
  rw [h2.deriv]
  field_simp

theorem contDiffAt_logProfile (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    ContDiffAt ℝ 2 (logProfile k) t := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkt : (0 : ℝ) < k + t := by linarith
  refine ContDiffAt.congr_of_eventuallyEq ?_ (logProfile_eventuallyEq hk ht)
  exact contDiffAt_const.mul ((Real.contDiffAt_log.2 hkt.ne').comp t
    (contDiffAt_const.add contDiffAt_id) |>.sub contDiffAt_const)

/-! ### The gradient of `φ` -/

variable (hG : ContDiff ℝ 2 G) (hGK : ∀ x, HasFDerivAt G (-(innerSL ℝ (KG x))) x)
  (hG0 : ∀ x, 0 ≤ G x)
include hG hGK hG0

theorem fderiv_logWeight_apply (hk : 0 < k) (Z D : Fin k → Phase1) :
    fderiv ℝ (logWeight N G) Z D = 8 * k / (k + retEnergy N G Z) * dRetEnergy N KG Z D := by
  rw [logWeight_eq_comp, fderiv_comp_real_apply ((contDiff_retEnergy hG).differentiable
    (by norm_num) Z) (hasDerivAt_logProfile hk (retEnergy_nonneg hG0 Z)).differentiableAt,
    deriv_logProfile hk (retEnergy_nonneg hG0 Z), fderiv_retEnergy_apply hG hGK]

omit hG hGK hG0 in
theorem dRetEnergy_vIn (Z : Fin k → Phase1) (i : Fin k) (X : Space) :
    dRetEnergy N KG Z (vIn i X) = 2 * ⟪(Z i).2, X⟫ := by
  have h1 : ∀ j, (vIn i X j).1 = 0 := fun j => by
    rw [vIn_apply]; by_cases h : j = i
    · subst h; simp
    · simp [h]
  unfold dRetEnergy
  simp only [h1, inner_zero_right, mul_zero, zero_add, sub_self, Finset.sum_const_zero,
    sub_zero]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [vIn_apply, hj])
    (by simp)]
  simp [vIn_apply]

/-- `∇_{vᵢ}φ · X = 16k ⟪vᵢ, X⟫ / Q`, `Q = k + e_k` (the corresponding source passage). -/
theorem fderiv_logWeight_vIn (hk : 0 < k) (Z : Fin k → Phase1) (i : Fin k) (X : Space) :
    fderiv ℝ (logWeight N G) Z (vIn i X) = 16 * k * ⟪(Z i).2, X⟫ / (k + retEnergy N G Z) := by
  rw [fderiv_logWeight_apply hG hGK hG0 hk, dRetEnergy_vIn]
  ring

omit hG hGK in
theorem norm_sq_le_sq_add (hk : 0 < k) (Z : Fin k → Phase1) :
    256 * (k : ℝ) ^ 2 * ∑ i, ‖(Z i).2‖ ^ 2 ≤ 64 * k * (k + retEnergy N G Z) ^ 2 := by
  have h := sum_vel_le_retEnergy (N := N) hG0 Z
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set V := ∑ i, ‖(Z i).2‖ ^ 2
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have : 4 * k * V ≤ (k + retEnergy N G Z) ^ 2 := by nlinarith [sq_nonneg ((k : ℝ) - V)]
  nlinarith

/-- **`|∇_V φ|² ≤ 64k`** (the corresponding source passage): the squared norms of the velocity gradients sum to at most `64k`. -/
theorem sum_norm_sq_velGrad_logWeight_le (Z : Fin k → Phase1) :
    ∑ i, ‖(fderiv ℝ (logWeight N G) Z).comp (vIn i)‖ ^ 2 ≤ 64 * k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hQ : 0 < (k : ℝ) + retEnergy N G Z := by linarith [retEnergy_nonneg (N := N) hG0 Z]
  have hb : ∀ i, ‖(fderiv ℝ (logWeight N G) Z).comp (vIn i)‖ ≤
      16 * k * ‖(Z i).2‖ / (k + retEnergy N G Z) := fun i =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun X => by
      rw [ContinuousLinearMap.comp_apply, fderiv_logWeight_vIn hG hGK hG0 hk, Real.norm_eq_abs,
        abs_div, abs_of_pos hQ, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 16 * k)]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by
        have := abs_real_inner_le_norm (Z i).2 X
        have : 0 ≤ (k : ℝ) := hk'.le
        nlinarith) hQ.le
  calc ∑ i, ‖(fderiv ℝ (logWeight N G) Z).comp (vIn i)‖ ^ 2
      ≤ ∑ i, (16 * k * ‖(Z i).2‖ / (k + retEnergy N G Z)) ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hb i) 2
    _ = 256 * (k : ℝ) ^ 2 * (∑ i, ‖(Z i).2‖ ^ 2) / (k + retEnergy N G Z) ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp
        ring
    _ ≤ 64 * k := by
        rw [div_le_iff₀ (by positivity)]
        exact norm_sq_le_sq_add hG0 hk Z

/-! ### The velocity Laplacian of `φ` -/

omit hG0 in
theorem fderiv_fderiv_retEnergy_vel (Z : Fin k → Phase1) (i : Fin k) (c : Fin 3) :
    fderiv ℝ (fderiv ℝ (retEnergy N G)) Z (vIn i (EuclideanSpace.single c 1))
      (vIn i (EuclideanSpace.single c 1)) = 2 := by
  set d := vIn i (EuclideanSpace.single c (1 : ℝ)) with hd
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (retEnergy N G)) Z :=
    ((contDiff_retEnergy hG).fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero Z
  have hD : HasFDerivAt (fun y' => fderiv ℝ (retEnergy N G) y' d)
      ((fderiv ℝ (retEnergy N G) Z).comp (0 : (Fin k → Phase1) →L[ℝ] (Fin k → Phase1)) +
        (fderiv ℝ (fderiv ℝ (retEnergy N G)) Z).flip d) Z :=
    hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const d Z)
  have hline : HasDerivAt (fun r : ℝ => fderiv ℝ (retEnergy N G) (Z + r • d) d) 2 0 := by
    have e : (fun r : ℝ => fderiv ℝ (retEnergy N G) (Z + r • d) d) =
        fun r => 2 * ⟪(Z i).2, EuclideanSpace.single c (1 : ℝ)⟫ + r * 2 := by
      funext r
      rw [fderiv_retEnergy_apply hG hGK, hd, dRetEnergy_vIn]
      simp only [Pi.add_apply, Pi.smul_apply, Prod.snd_add, Prod.smul_snd, vIn_apply,
        Pi.single_eq_same, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
        RCLike.conj_to_real, PiLp.norm_single, norm_one]
      ring
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (2 : ℝ)).const_add
      (2 * ⟪(Z i).2, EuclideanSpace.single c (1 : ℝ)⟫)
  have := fderiv_apply_of_line hD.differentiableAt hline
  rw [hD.fderiv] at this
  simpa using this

/-- `Δ_V φ = 16k (3k/Q − 2|V|²/Q²)`, `Q = k + e_k` (the corresponding source passage); the velocity Laplacian in the form of
`retGen` (`∑ᵢ ∑_c D²φ[eᵢc, eᵢc]`). -/
theorem velLap_logWeight (hk : 0 < k) (Z : Fin k → Phase1) :
    ∑ i, ∑ c, fderiv ℝ (fderiv ℝ (logWeight N G)) Z (Pi.single i (velUnit1 c))
        (Pi.single i (velUnit1 c)) =
      16 * k * (3 * k / (k + retEnergy N G Z) -
        2 * (∑ i, ‖(Z i).2‖ ^ 2) / (k + retEnergy N G Z) ^ 2) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have he0 := retEnergy_nonneg (N := N) hG0 Z
  have hQ : 0 < (k : ℝ) + retEnergy N G Z := by linarith
  have hterm : ∀ i c, fderiv ℝ (fderiv ℝ (logWeight N G)) Z (Pi.single i (velUnit1 c))
      (Pi.single i (velUnit1 c)) = -(8 * k / (k + retEnergy N G Z) ^ 2) *
        (2 * (Z i).2 c) ^ 2 + 8 * k / (k + retEnergy N G Z) * 2 := by
    intro i c
    have hsingle : Pi.single i (velUnit1 c) = vIn i (EuclideanSpace.single c (1 : ℝ)) := rfl
    rw [logWeight_eq_comp, fderiv_fderiv_comp_real_apply
      ((contDiff_retEnergy hG).contDiffAt) (contDiffAt_logProfile hk he0), hsingle,
      deriv_deriv_logProfile hk he0, deriv_logProfile hk he0, fderiv_retEnergy_apply hG hGK,
      dRetEnergy_vIn, fderiv_fderiv_retEnergy_vel hG hGK,
      EuclideanSpace.inner_single_right]
    simp
  simp only [hterm]
  have hv : ∀ i, ∑ c : Fin 3, ((Z i).2 c) ^ 2 = ‖(Z i).2‖ ^ 2 := fun i =>
    (EuclideanSpace.real_norm_sq_eq _).symm
  have : ∀ i, ∑ c : Fin 3, (-(8 * k / (k + retEnergy N G Z) ^ 2) * (2 * (Z i).2 c) ^ 2 +
      8 * k / (k + retEnergy N G Z) * 2) =
      -(32 * k / (k + retEnergy N G Z) ^ 2) * ‖(Z i).2‖ ^ 2 + 48 * k / (k + retEnergy N G Z) := by
    intro i
    rw [← hv i]; simp only [Fin.sum_univ_three]; ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- **`Δ_V φ ≥ 0`** (the corresponding source passage). -/
theorem velLap_logWeight_nonneg (Z : Fin k → Phase1) :
    0 ≤ ∑ i, ∑ c, fderiv ℝ (fderiv ℝ (logWeight N G)) Z (Pi.single i (velUnit1 c))
        (Pi.single i (velUnit1 c)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rw [velLap_logWeight hG hGK hG0 hk]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h := sum_vel_le_retEnergy (N := N) hG0 Z
  have hV : 0 ≤ ∑ i, ‖(Z i).2‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set Q := (k : ℝ) + retEnergy N G Z
  have hQ : 0 < Q := by linarith
  refine mul_nonneg (by positivity) ?_
  rw [sub_nonneg, div_le_div_iff₀ (by positivity) hQ]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : 2 * ∑ i, ‖(Z i).2‖ ^ 2 ≤ 3 * k * Q := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h2 hQ.le]

omit hG hGK hG0

/-! ### The transport term `𝓛_k φ` -/

theorem dRetEnergy_retField {ψ : Space → ℝ} {ζ a : ℝ}
    (hodd : ∀ x, kLoc ψ ζ a (-x) = -kLoc ψ ζ a x) (E : ℝ → Space → Space) (s : ℝ)
    (Z : Fin k → Phase1) :
    dRetEnergy N (kLoc ψ ζ a) Z (retField ψ ζ a N E s Z) =
      ∑ i, (2 * ⟪(Z i).1, (Z i).2⟫ + 2 * ⟪(Z i).2, E s (Z i).1⟫) := by
  unfold dRetEnergy retField
  simp only [inner_add_right, inner_smul_right, inner_sum, mul_add, Finset.sum_add_distrib]
  have hsym : ∑ i, ∑ j ∈ Finset.univ.erase i, ⟪(Z i).2, kLoc ψ ζ a ((Z i).1 - (Z j).1)⟫ =
      ∑ i, ∑ j ∈ Finset.Ioi i, ⟪kLoc ψ ζ a ((Z i).1 - (Z j).1), (Z i).2 - (Z j).2⟫ := by
    rw [sum_erase_eq_sum_Ioi (fun i j => ⟪(Z i).2, kLoc ψ ζ a ((Z i).1 - (Z j).1)⟫)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← neg_sub (Z i).1 (Z j).1, hodd, inner_neg_right, inner_sub_right,
      real_inner_comm (Z i).2, real_inner_comm (Z j).2]
    ring
  have h2 : ∑ i, 2 * ((N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
      ⟪(Z i).2, kLoc ψ ζ a ((Z i).1 - (Z j).1)⟫) =
      (2 / (N : ℝ)) * ∑ i, ∑ j ∈ Finset.Ioi i,
        ⟪kLoc ψ ζ a ((Z i).1 - (Z j).1), (Z i).2 - (Z j).2⟫ := by
    rw [← hsym, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp only [h2]
  ring

theorem sum_le_retEnergy (hG0 : ∀ x, 0 ≤ G x) (Z : Fin k → Phase1) :
    ∑ i, (1 + ‖(Z i).1‖ ^ 2 + ‖(Z i).2‖ ^ 2) ≤ retEnergy N G Z := by
  rw [retEnergy_eq]
  have : 0 ≤ (2 / (N : ℝ)) * ∑ i, ∑ j ∈ Ioi i, G ((Z i).1 - (Z j).1) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hG0 _)
  linarith

/-- **`|𝓛_k φ| ≤ C k`** (the corresponding source passage): the internal force cancels the derivative of the potential,
leaving `2∑ᵢ(vᵢ·xᵢ + Eᵢ·vᵢ)`, and `|𝓛_k φ| ≤ 8(2 + M_E²) k` for `|E| ≤ M_E`. -/
theorem abs_retTransport_logWeight_le {ψ : Space → ℝ} {ζ a : ℝ}
    (hG : ContDiff ℝ 2 G) (hGK : ∀ x, HasFDerivAt G (-(innerSL ℝ (kLoc ψ ζ a x))) x)
    (hG0 : ∀ x, 0 ≤ G x) (hodd : ∀ x, kLoc ψ ζ a (-x) = -kLoc ψ ζ a x)
    {E : ℝ → Space → Space} {s ME : ℝ} (hEM : ∀ x, ‖E s x‖ ≤ ME) (Z : Fin k → Phase1) :
    |fderiv ℝ (logWeight N G) Z (retField ψ ζ a N E s Z)| ≤ 8 * (2 + ME ^ 2) * k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : logWeight (k := 0) N G = fun _ => 0 := funext fun Z => by simp [logWeight]
    rw [this]; simp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have he0 := retEnergy_nonneg (N := N) hG0 Z
  have hQ : 0 < (k : ℝ) + retEnergy N G Z := by linarith
  rw [fderiv_logWeight_apply hG hGK hG0 hk, dRetEnergy_retField hodd]
  have hb : |∑ i, (2 * ⟪(Z i).1, (Z i).2⟫ + 2 * ⟪(Z i).2, E s (Z i).1⟫)| ≤
      (2 + ME ^ 2) * retEnergy N G Z := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => ?_).trans
      ((mul_le_mul_of_nonneg_left (sum_le_retEnergy hG0 Z) (by positivity)).trans_eq'
        (Finset.mul_sum _ _ _))
    have h1 := abs_real_inner_le_norm (Z i).1 (Z i).2
    have h2 := abs_real_inner_le_norm (Z i).2 (E s (Z i).1)
    have h3 := hEM (Z i).1
    have hn := norm_nonneg (E s (Z i).1)
    have hx := norm_nonneg (Z i).1
    have hv := norm_nonneg (Z i).2
    have h4 : ‖E s (Z i).1‖ ^ 2 ≤ ME ^ 2 := pow_le_pow_left₀ hn h3 2
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_two]
    nlinarith [sq_nonneg (‖(Z i).1‖ - ‖(Z i).2‖), sq_nonneg (‖(Z i).2‖ - ‖E s (Z i).1‖),
      sq_nonneg ‖(Z i).1‖, sq_nonneg ‖(Z i).2‖]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 * k / (k + retEnergy N G Z))]
  calc 8 * k / (k + retEnergy N G Z) * |∑ i, (2 * ⟪(Z i).1, (Z i).2⟫ +
        2 * ⟪(Z i).2, E s (Z i).1⟫)|
      ≤ 8 * k / (k + retEnergy N G Z) * ((2 + ME ^ 2) * retEnergy N G Z) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ 8 * (2 + ME ^ 2) * k := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hQ]
        have : 0 ≤ 8 * (2 + ME ^ 2) * k * k := by positivity
        nlinarith

/-! ### The ζ-regularized local potential -/

/-- The ζ-regularized local potential `G_L = g * ψ_ζ − g * ψ_a` (the corresponding source passage, the corresponding source passage) is `C²`, nonnegative,
has force `kLoc = K_ζ − K_a` everywhere (including the origin), and `kLoc` is odd. -/
theorem zetaPotential_weight_hyp {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {ζ a : ℝ}
    (hζ : 0 < ζ) (hζa : ζ < a) :
    ContDiff ℝ 2 (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) ∧
      (∀ x, HasFDerivAt (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x)
        (-(innerSL ℝ (kLoc ψ ζ a x))) x) ∧
      (∀ x, 0 ≤ potentialSmooth ψ ζ x - potentialSmooth ψ a x) ∧
      (∀ x, kLoc ψ ζ a (-x) = -kLoc ψ ζ a x) := by
  have h := hψ.zeta_regularized hζ hζa
  have ha : 0 < a := hζ.trans hζa
  set g := fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x
  have hg2 : ContDiff ℝ 2 g := h.1.of_le (by simp)
  have hkc : Continuous (kLoc ψ ζ a) :=
    (hψ.contDiff_kernelSmooth hζ).continuous.sub (hψ.contDiff_kernelSmooth ha).continuous
  have hfd : fderiv ℝ g = fun x => -(innerSL ℝ (kLoc ψ ζ a x)) := by
    refine Continuous.ext_on (dense_compl_singleton (0 : Space))
      (hg2.continuous_fderiv (by norm_num)) ((innerSL ℝ).continuous.comp hkc).neg ?_
    intro x hx
    exact (h.2.2.1 x hx).1.fderiv
  refine ⟨hg2, fun x => ?_, (Comparison.zetaPotential_hyp hψ hζ hζa).2, fun x => ?_⟩
  · have := (hg2.differentiable (by norm_num) x).hasFDerivAt
    rwa [hfd] at this
  · unfold kLoc
    rw [Comparison.kernelSmooth_neg hψ, Comparison.kernelSmooth_neg hψ]
    abel

/-- **The weight bracket of the `L^q` identity** (the corresponding source passage): for `q ≥ 2`, `ν ≥ 0`, `|E| ≤ M_E`
and the ζ-regularized potential (hypotheses as in `abs_retTransport_logWeight_le`), with
`∂_s φ = 0` (`φ` is time independent),
`𝓛_k φ + ν |∇_V φ|² − ν (1 − 2/q) Δ_V φ ≤ (8(2 + M_E²) + 64 ν) k`. -/
theorem weightBracket_le {ψ : Space → ℝ} {ζ a : ℝ}
    (hG : ContDiff ℝ 2 G) (hGK : ∀ x, HasFDerivAt G (-(innerSL ℝ (kLoc ψ ζ a x))) x)
    (hG0 : ∀ x, 0 ≤ G x) (hodd : ∀ x, kLoc ψ ζ a (-x) = -kLoc ψ ζ a x)
    {E : ℝ → Space → Space} {s ME ν q : ℝ} (hEM : ∀ x, ‖E s x‖ ≤ ME) (hν : 0 ≤ ν) (hq : 2 ≤ q)
    (Z : Fin k → Phase1) :
    fderiv ℝ (logWeight N G) Z (retField ψ ζ a N E s Z) +
        ν * ∑ i, ‖(fderiv ℝ (logWeight N G) Z).comp (vIn i)‖ ^ 2 -
        ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ (logWeight N G)) Z
          (Pi.single i (velUnit1 c)) (Pi.single i (velUnit1 c)) ≤
      (8 * (2 + ME ^ 2) + 64 * ν) * k := by
  have h1 := (abs_le.1 (abs_retTransport_logWeight_le (N := N) hG hGK hG0 hodd hEM Z)).2
  have h2 := sum_norm_sq_velGrad_logWeight_le (N := N) hG hGK hG0 Z
  have h3 := velLap_logWeight_nonneg (N := N) hG hGK hG0 Z
  have hq' : 0 ≤ 1 - 2 / q := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hq
  have h4 : 0 ≤ ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ (logWeight N G)) Z
      (Pi.single i (velUnit1 c)) (Pi.single i (velUnit1 c)) := by positivity
  have h5 := mul_le_mul_of_nonneg_left h2 hν
  nlinarith

end TerminalFieldCoulomb.Hierarchy
