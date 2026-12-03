import Mathlib
import TerminalFieldCoulomb.Hierarchy.AuxDynamics
import TerminalFieldCoulomb.Hierarchy.ApproxPaths
import TerminalFieldCoulomb.Hierarchy.ApproxField
import TerminalFieldCoulomb.Potential.PresKernelIntegrals
import TerminalFieldCoulomb.Potential.ZetaRegularized

/-!
# The ζ-regularized auxiliary system and convergence of its paths as `j → ∞` (supporting estimate
`approx_convergence`, second clause; manuscript the corresponding source passage, the corresponding source passage, the corresponding source passage, the corresponding source passage)

Source. (the corresponding source passage) "For `0 < ζ < a` the smooth local potential `g * ψ_ζ − g * ψ_a` lies between zero
and `g` and its force satisfies the same local bound." (the corresponding source passage) "For the calculation at fixed
`N, ζ` use `E_j` throughout (eq:aux)". (the corresponding source passage) "From a common initial point and noise, the
regularized auxiliary paths converge uniformly by Gronwall." (the corresponding source passage) "couple the exact auxiliary
and regularized local systems".

Formal content.
* `zetaPairForce ψ ζ a N x i = N⁻¹ ∑_{j≠i} (K_ζ − K_a)(xᵢ − xⱼ)`: the local pair force of
  (eq:aux) with `K_L = K − K_a` replaced by its ζ-regularization `K_ζ − K_a = K * ψ_ζ − K * ψ_a`
  (`Potential.zeta_regularized`: equal to `K_L` for `|x| > ζ`).
* `zetaAuxDrift ψ ξ ζ a b E N`: the phase-space drift of the ζ-regularized auxiliary system
  `dXᵢ = Vᵢ ds`, `dVᵢ = (N⁻¹ ∑_{j≠i} (K_ζ − K_a)(Xᵢ − Xⱼ) + E(s, Xᵢ) + cᵢ) ds + √(2ν) dWᵢ`,
  `cᵢ = c_{b(s)}((K_a * μ_s^x)(Xᵢ) − E(s, Xᵢ))`, for any prescribed field `E` (the source uses
  `E_j` throughout, i.e. in both places). The noise is `Existence.noiseVec N ν`.
* `lipschitzWith_zetaAuxDrift`: for `0 < ζ`, `0 < a`, `b(s) > 0` and `E(s, ·)` `L_E`-Lipschitz,
  the drift at time `s` is globally Lipschitz in `y` with a constant depending only on
  `ψ, ξ, ζ, a, L_E` (A23 b); `isLipschitzDrift_zetaAuxDrift`: hence global path solutions exist.
* `norm_zetaAuxDrift_sub_le`: changing `E` to `E'` moves the drift by at most
  `(1 + L_c) sup_x |E'(s, x) − E(s, x)|`, `L_c` the `b`-independent Lipschitz constant of `c_b`.
* `zeta_aux_paths_tendsto`: if `E_j → E` uniformly on `[0, T] × ℝ³`, path solutions from a
  common initial point and noise path converge uniformly on `[0, T]`.
* `approx_aux_paths`: the instance at the source's fields, `E = clampField 1 f T` (the VP field)
  and `E_j = spaceMollify (ρ j) E` for any mollifier sequence: for every continuous noise path
  `w` with `w 0 = 0` and every initial point, global path solutions of both systems exist, and
  every family of path solutions alive beyond `T` converges uniformly on `[0, T]`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology Metric
open scoped NNReal ContDiff
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Prescribed

variable {ψ : Space → ℝ} {ξ : ℝ → ℝ}

/-- The ζ-regularized local pair force `N⁻¹ ∑_{j≠i} (K_ζ − K_a)(xᵢ − xⱼ)`. -/
noncomputable def zetaPairForce (ψ : Space → ℝ) (ζ a : ℝ) (N : ℕ) (x : Cfg N) (i : Fin N) :
    Space :=
  (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, (kernelSmooth ψ ζ (x i - x j) - kernelSmooth ψ a (x i - x j))

/-- The velocity drift of the ζ-regularized auxiliary system. -/
noncomputable def zetaAuxForce (ψ : Space → ℝ) (ξ : ℝ → ℝ) (ζ a : ℝ) (b : ℝ → ℝ)
    (E : ℝ → Space → Space) (N : ℕ) (s : ℝ) (x : Cfg N) (i : Fin N) : Space :=
  zetaPairForce ψ ζ a N x i + E s (x i) + clipTerm ψ ξ a b E N s x i

/-- The phase-space drift of the ζ-regularized auxiliary system. -/
noncomputable def zetaAuxDrift (ψ : Space → ℝ) (ξ : ℝ → ℝ) (ζ a : ℝ) (b : ℝ → ℝ)
    (E : ℝ → Space → Space) (N : ℕ) : ℝ → PS N → PS N :=
  fun s y => (y.2, zetaAuxForce ψ ξ ζ a b E N s y.1)

/-- On `‖xᵢ − xⱼ‖ > ζ` (for all `j ≠ i`), the ζ-regularized drift is the auxiliary drift. -/
theorem zetaAuxDrift_eq_auxDrift (hψ : IsRadialMollifier ψ) {ζ a : ℝ} (hζ : 0 < ζ) (hζa : ζ < a)
    {b : ℝ → ℝ} {E : ℝ → Space → Space} {N : ℕ} {s : ℝ} {y : PS N}
    (hy : ∀ i j, i ≠ j → ζ < ‖y.1 i - y.1 j‖) :
    zetaAuxDrift ψ ξ ζ a b E N s y = auxDrift ψ ξ a b E N s y := by
  unfold zetaAuxDrift auxDrift
  refine Prod.ext rfl (funext fun i => ?_)
  show zetaPairForce ψ ζ a N y.1 i + E s (y.1 i) + clipTerm ψ ξ a b E N s y.1 i =
    localPairForce ψ a N y.1 i + E s (y.1 i) + clipTerm ψ ξ a b E N s y.1 i
  congr 2
  unfold zetaPairForce localPairForce
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  exact ((hψ.zeta_regularized hζ hζa).2.2.2 _ (hy i j (Finset.ne_of_mem_erase hj).symm)).2

/-! ### Lipschitz bounds -/

theorem exists_lipschitzWith_kernelSmooth (hψ : IsRadialMollifier ψ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ≥0, LipschitzWith K (kernelSmooth ψ c) := by
  obtain ⟨C, hC0, hC⟩ := hψ.exists_bound_fderiv_kernelSmooth
  refine ⟨Real.toNNReal (C * (c ^ 3)⁻¹), lipschitzWith_of_nnnorm_fderiv_le
    ((hψ.contDiff_kernelSmooth hc).differentiable (by simp)) fun z => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by positivity)]
  refine (hC c hc z).trans (mul_le_mul_of_nonneg_left ?_ hC0)
  rw [show (1 + 2 : ℕ) = 3 from rfl]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hc.le (le_max_right _ _) 3)

/-- Averaged pair maps `x ↦ (N⁻¹ ∑_{j ∈ Sᵢ} g(xᵢ − xⱼ))ᵢ` are `2K`-Lipschitz for `K`-Lipschitz `g`. -/
theorem lipschitzWith_pairAvg {g : Space → Space} {K : ℝ≥0} (hg : LipschitzWith K g) (N : ℕ)
    (S : Fin N → Finset (Fin N)) :
    LipschitzWith (2 * K) fun x : Cfg N => fun i => (N : ℝ)⁻¹ • ∑ j ∈ S i, g (x i - x j) := by
  refine LipschitzWith.of_dist_le_mul fun x x' => ?_
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  rw [dist_eq_norm, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have hterm : ∀ j, ‖g (x i - x j) - g (x' i - x' j)‖ ≤ 2 * K * dist x x' := by
    intro j
    rw [← dist_eq_norm]
    refine (hg.dist_le_mul _ _).trans ?_
    have h1 : dist (x i - x j) (x' i - x' j) ≤ dist x x' + dist x x' :=
      (dist_sub_sub_le _ _ _ _).trans (add_le_add (dist_le_pi_dist x x' i) (dist_le_pi_dist x x' j))
    calc (K : ℝ) * dist (x i - x j) (x' i - x' j) ≤ K * (dist x x' + dist x x') :=
          mul_le_mul_of_nonneg_left h1 K.2
      _ = 2 * K * dist x x' := by ring
  have hcard : ((S i).card : ℝ) ≤ N := by
    have := Finset.card_le_univ (S i)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hN : 0 < (N : ℝ) := by
    have : 0 < N := Fin.pos i
    exact_mod_cast this
  calc (N : ℝ)⁻¹ * ‖∑ j ∈ S i, (g (x i - x j) - g (x' i - x' j))‖
      ≤ (N : ℝ)⁻¹ * ∑ j ∈ S i, 2 * K * dist x x' :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hterm j))
          (by positivity)
    _ = (N : ℝ)⁻¹ * (S i).card * (2 * K * dist x x') := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (N : ℝ)⁻¹ * N * (2 * K * dist x x') := by gcongr
    _ = ↑(2 * K) * dist x x' := by rw [inv_mul_cancel₀ hN.ne', one_mul]; push_cast; ring

/-- **Global Lipschitz bound** of the ζ-regularized drift at time `s` (A23 b): the constant
depends only on `ψ, ξ, ζ, a` and the Lipschitz constant of `E(s, ·)`. -/
theorem exists_lipschitzWith_zetaAuxDrift (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ)
    {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a) (N : ℕ) :
    ∃ C : ℝ≥0 → ℝ≥0, ∀ (b : ℝ → ℝ) (E : ℝ → Space → Space) (s : ℝ) (KE : ℝ≥0), 0 < b s →
      LipschitzWith KE (E s) → LipschitzWith (C KE) (zetaAuxDrift ψ ξ ζ a b E N s) := by
  obtain ⟨Kζ, hKζ⟩ := exists_lipschitzWith_kernelSmooth hψ hζ
  obtain ⟨Ka, hKa⟩ := exists_lipschitzWith_kernelSmooth hψ ha
  obtain ⟨Lc, hLc⟩ := exists_lipschitzWith_clip hξ
  refine ⟨fun KE => max 1 (2 * (Kζ + Ka) + KE + Lc * (2 * Ka + KE)), fun b E s KE hb hE => ?_⟩
  have hP := lipschitzWith_pairAvg (hKζ.sub hKa) N fun i => Finset.univ.erase i
  have hA := lipschitzWith_pairAvg hKa N fun _ => Finset.univ
  have hEi : LipschitzWith KE fun x : Cfg N => fun i => E s (x i) :=
    LipschitzWith.of_dist_le_mul fun x x' => (dist_pi_le_iff (by positivity)).2 fun i =>
      (hE.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist x x' i) KE.2)
  have hC : LipschitzWith (Lc * (2 * Ka + KE)) fun x : Cfg N => fun i => clipTerm ψ ξ a b E N s x i := by
    have h1 : LipschitzWith (2 * Ka + KE) fun x : Cfg N => fun i =>
        empSmoothField ψ a N x (x i) - E s (x i) := by
      exact hA.sub hEi
    exact LipschitzWith.of_dist_le_mul fun x x' => (dist_pi_le_iff (by positivity)).2 fun i =>
      ((hLc (b s) hb).dist_le_mul _ _).trans (by
        push_cast
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((dist_le_pi_dist
          (fun i => empSmoothField ψ a N x (x i) - E s (x i))
          (fun i => empSmoothField ψ a N x' (x' i) - E s (x' i)) i).trans (h1.dist_le_mul x x'))
          Lc.2)
  have hF : LipschitzWith (2 * (Kζ + Ka) + KE + Lc * (2 * Ka + KE))
      fun x : Cfg N => fun i => zetaAuxForce ψ ξ ζ a b E N s x i := by
    exact (hP.add hEi).add hC
  refine LipschitzWith.of_dist_le_mul fun y y' => ?_
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · calc dist y.2 y'.2 ≤ dist y y' := (le_max_right _ _).trans_eq (Prod.dist_eq).symm
      _ ≤ _ := le_mul_of_one_le_left dist_nonneg (by exact_mod_cast le_max_left _ _)
  · calc dist (zetaAuxForce ψ ξ ζ a b E N s y.1) (zetaAuxForce ψ ξ ζ a b E N s y'.1)
        ≤ _ * dist y.1 y'.1 := hF.dist_le_mul _ _
      _ ≤ _ * dist y y' := by
          gcongr
          · exact_mod_cast le_max_right _ _
          · exact (le_max_left _ _).trans_eq (Prod.dist_eq).symm

theorem continuous_zetaAuxDrift (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ}
    (hζ : 0 < ζ) (ha : 0 < a) {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {E : ℝ → Space → Space} (hE : Continuous (uncurry E)) (N : ℕ) :
    Continuous (uncurry (zetaAuxDrift ψ ξ ζ a b E N)) := by
  have hEm : ∀ i : Fin N, Continuous fun p : ℝ × PS N => E p.1 (p.2.1 i) := fun i =>
    hE.comp (continuous_fst.prodMk ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))
  have hAc : ∀ i : Fin N, Continuous fun p : ℝ × PS N => empSmoothField ψ a N p.2.1 (p.2.1 i) :=
    fun i => (continuous_apply i).comp
      ((contDiff_empSmoothField hψ ha (n := 0) N).continuous.comp (continuous_fst.comp continuous_snd))
  have hKc : Continuous fun z => kernelSmooth ψ ζ z - kernelSmooth ψ a z :=
    (hψ.contDiff_kernelSmooth hζ).continuous.sub (hψ.contDiff_kernelSmooth ha).continuous
  refine (continuous_snd.comp continuous_snd).prodMk (continuous_pi fun i => ?_)
  have h1 : Continuous fun p : ℝ × PS N => zetaPairForce ψ ζ a N p.2.1 i := by
    unfold zetaPairForce
    have hs : Continuous fun p : ℝ × PS N => ∑ j ∈ Finset.univ.erase i,
        (kernelSmooth ψ ζ (p.2.1 i - p.2.1 j) - kernelSmooth ψ a (p.2.1 i - p.2.1 j)) :=
      continuous_finsetSum _ fun j _ => hKc.comp
        (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).sub
          ((continuous_apply j).comp (continuous_fst.comp continuous_snd)))
    exact (continuous_const (y := ((N : ℝ)⁻¹))).smul hs
  have h3 : Continuous fun q : ℝ × PS N => clipTerm ψ ξ a b E N q.1 q.2.1 i :=
    continuous_clip hξ hb hbpos continuous_fst ((hAc i).sub (hEm i))
  exact (h1.add (hEm i)).add h3

theorem isLipschitzDrift_zetaAuxDrift (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ)
    {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a) {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {E : ℝ → Space → Space} (hE : IsLipSpaceField E) (N : ℕ) :
    HRS.IsLipschitzDrift (zetaAuxDrift ψ ξ ζ a b E N) := by
  obtain ⟨C, hC⟩ := exists_lipschitzWith_zetaAuxDrift hψ hξ hζ ha N
  refine ⟨(continuous_zetaAuxDrift hψ hξ hζ ha hb hbpos hE.continuous N).continuousOn,
    fun T => ?_⟩
  obtain ⟨KE, hKE⟩ := hE.lipschitz T
  exact ⟨C KE, fun t ht => hC b E t KE (hbpos t)
    (hKE t ⟨by linarith [ht.1, ht.2], ht.2⟩)⟩

/-- **Field perturbation**: `‖drift_{E'} − drift_E‖ ≤ (1 + L_c) η` if `|E' − E| ≤ η` at time `s`. -/
theorem norm_zetaAuxDrift_sub_le {Lc : ℝ≥0}
    (hLc : ∀ b : ℝ, 0 < b → LipschitzWith Lc (clip ξ b)) {ζ a : ℝ} {b : ℝ → ℝ} {s : ℝ}
    (hb : 0 < b s) {E E' : ℝ → Space → Space} {η : ℝ} (hη : 0 ≤ η)
    (hEE : ∀ x, ‖E' s x - E s x‖ ≤ η) {N : ℕ} (y : PS N) :
    ‖zetaAuxDrift ψ ξ ζ a b E' N s y - zetaAuxDrift ψ ξ ζ a b E N s y‖ ≤ (1 + Lc) * η := by
  have hc : ∀ i, ‖clipTerm ψ ξ a b E' N s y.1 i - clipTerm ψ ξ a b E N s y.1 i‖ ≤ Lc * η := by
    intro i
    unfold clipTerm
    rw [← dist_eq_norm]
    refine ((hLc (b s) hb).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ Lc.2)
    rw [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
    exact hEE _
  have hcomp : ∀ i, ‖zetaAuxForce ψ ξ ζ a b E' N s y.1 i - zetaAuxForce ψ ξ ζ a b E N s y.1 i‖
      ≤ (1 + Lc) * η := by
    intro i
    unfold zetaAuxForce
    have e : zetaPairForce ψ ζ a N y.1 i + E' s (y.1 i) + clipTerm ψ ξ a b E' N s y.1 i -
        (zetaPairForce ψ ζ a N y.1 i + E s (y.1 i) + clipTerm ψ ξ a b E N s y.1 i) =
        (E' s (y.1 i) - E s (y.1 i)) +
          (clipTerm ψ ξ a b E' N s y.1 i - clipTerm ψ ξ a b E N s y.1 i) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have := hEE (y.1 i)
    have := hc i
    linarith
  have h0 : 0 ≤ (1 + (Lc : ℝ)) * η := by positivity
  rw [Prod.norm_def]
  simp only [zetaAuxDrift, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
  refine max_le h0 ((pi_norm_le_iff_of_nonneg h0).2 fun i => ?_)
  exact hcomp i

/-! ### Convergence of the regularized paths -/

/-- **Uniform convergence of the ζ-regularized auxiliary paths** (the corresponding source passage): if `E_j → E` uniformly on
`[0, T] × ℝ³`, path solutions from a common initial point and noise converge uniformly on
`[0, T]`. -/
theorem zeta_aux_paths_tendsto (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ}
    (hζ : 0 < ζ) (ha : 0 < a) {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {E : ℝ → Space → Space} (hE : IsLipSpaceField E) {Ej : ℕ → ℝ → Space → Space}
    (hEj : ∀ j, Continuous (uncurry (Ej j))) {T : ℝ} (hT : 0 ≤ T)
    (hconv : TendstoUniformlyOn (fun j (p : ℝ × Space) => Ej j p.1 p.2) (uncurry E) atTop
      (Icc 0 T ×ˢ univ))
    {N : ℕ} {ν : ℝ} {w : ℝ≥0 → Fin N × Fin 3 → ℝ} {y₀ : PS N} {τ : WithTop ℝ}
    {τj : ℕ → WithTop ℝ} {y : ℝ → PS N} {yj : ℕ → ℝ → PS N}
    (hy : HRS.IsPathSolution (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) w y₀ τ y)
    (hyj : ∀ j, HRS.IsPathSolution (zetaAuxDrift ψ ξ ζ a b (Ej j) N) (noiseVec N ν) w y₀ (τj j)
      (yj j))
    (hTτ : (T : WithTop ℝ) < τ) (hTτj : ∀ j, (T : WithTop ℝ) < τj j) :
    TendstoUniformlyOn yj y atTop (Icc 0 T) := by
  obtain ⟨C, hC⟩ := exists_lipschitzWith_zetaAuxDrift hψ hξ hζ ha N
  obtain ⟨Lc, hLc⟩ := exists_lipschitzWith_clip hξ
  obtain ⟨KE, hKE⟩ := hE.lipschitz T
  have hLip : ∀ s ∈ Icc 0 T, ∀ u v, ‖zetaAuxDrift ψ ξ ζ a b E N s u -
      zetaAuxDrift ψ ξ ζ a b E N s v‖ ≤ (C KE : ℝ) * ‖u - v‖ := fun s hs u v => by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (hC b E s KE (hbpos s) (hKE s ⟨by linarith [hs.1], hs.2⟩)).dist_le_mul u v
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  set K : ℝ := (1 + Lc) * (T * Real.exp (C KE * T) + 1) with hK
  have hKpos : 0 < K := by positivity
  rw [Metric.tendstoUniformlyOn_iff] at hconv
  filter_upwards [hconv (δ / (2 * K)) (by positivity)] with j hj t ht
  have hclose : ∀ s ∈ Icc 0 T, ‖zetaAuxDrift ψ ξ ζ a b (Ej j) N s (yj j s) -
      zetaAuxDrift ψ ξ ζ a b E N s (yj j s)‖ ≤ (1 + Lc) * (δ / (2 * K)) := fun s hs =>
    norm_zetaAuxDrift_sub_le hLc (hbpos s) (by positivity) (fun x => by
      have := (hj (s, x) ⟨hs, trivial⟩).le
      rwa [dist_eq_norm', ] at this) _
  have h := norm_sub_le_of_isPathSolution
    (continuous_zetaAuxDrift hψ hξ hζ ha hb hbpos hE.continuous N)
    (continuous_zetaAuxDrift hψ hξ hζ ha hb hbpos (hEj j) N) hy (hyj j) hT hTτ (hTτj j)
    (C KE).2 (by positivity) hLip hclose t ht
  rw [dist_eq_norm, norm_sub_rev]
  have hexp : 0 ≤ T * Real.exp (C KE * T) := by positivity
  calc ‖yj j t - y t‖ ≤ (1 + Lc) * (δ / (2 * K)) * T * Real.exp (C KE * T) := h
    _ = δ / 2 * (T * Real.exp (C KE * T) / (T * Real.exp (C KE * T) + 1)) := by
        rw [hK]; field_simp
    _ ≤ δ / 2 * 1 := by
        gcongr
        rw [div_le_one (by positivity)]; linarith
    _ < δ := by linarith

/-- **Clause 2 of `approx_convergence`, instance** (the corresponding source passage). For the VP field
`E = clampField 1 f T` and its mollifications `E_j = spaceMollify (ρ j) E`, at fixed `N, ζ`
(`0 < ζ`, `0 < a`, continuous positive threshold `b`): for every continuous noise path `w`
with `w 0 = 0` and every common initial point `y₀`, global path solutions of the regularized
auxiliary systems driven by `E` and by every `E_j` exist, and any such family of path solutions
alive beyond `T` converges uniformly on `[0, T]`. -/
theorem approx_aux_paths {T : ℝ} (hT : 0 ≤ T) {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {ρ : ℕ → Space → ℝ}
    (hρ : IsMollifierSeq ρ) (N : ℕ) (ν : ℝ) {w : ℝ≥0 → Fin N × Fin 3 → ℝ} (hw : Continuous w)
    (hw0 : w 0 = 0) (y₀ : PS N) :
    (∃ y : ℝ → PS N, HRS.IsPathSolution (zetaAuxDrift ψ ξ ζ a b (clampField 1 f T) N)
      (noiseVec N ν) w y₀ ⊤ y) ∧
    (∀ j, ∃ y : ℝ → PS N, HRS.IsPathSolution
      (zetaAuxDrift ψ ξ ζ a b (spaceMollify (ρ j) (clampField 1 f T)) N) (noiseVec N ν) w y₀ ⊤ y) ∧
    ∀ (τ : WithTop ℝ) (τj : ℕ → WithTop ℝ) (y : ℝ → PS N) (yj : ℕ → ℝ → PS N),
      HRS.IsPathSolution (zetaAuxDrift ψ ξ ζ a b (clampField 1 f T) N) (noiseVec N ν) w y₀ τ y →
      (∀ j, HRS.IsPathSolution (zetaAuxDrift ψ ξ ζ a b (spaceMollify (ρ j) (clampField 1 f T)) N)
        (noiseVec N ν) w y₀ (τj j) (yj j)) →
      (T : WithTop ℝ) < τ → (∀ j, (T : WithTop ℝ) < τj j) →
      TendstoUniformlyOn yj y atTop (Icc 0 T) := by
  obtain ⟨DE, M, B, -, -, hDE, -, -, -, -, hmol⟩ := approx_field_convergence hT hf hfs
  obtain ⟨hj, hconv, -⟩ := hmol ρ hρ
  have hEj : ∀ j, IsLipSpaceField (spaceMollify (ρ j) (clampField 1 f T)) := fun j =>
    (hj j).1.toIsLipSpaceField
  refine ⟨HRS.exists_ode_additive_global _ (isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos
      hDE.toIsLipSpaceField N) _ w hw hw0 y₀,
    fun j => HRS.exists_ode_additive_global _ (isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos
      (hEj j) N) _ w hw hw0 y₀,
    fun τ τj y yj hy hyj hTτ hTτj => ?_⟩
  exact zeta_aux_paths_tendsto hψ hξ hζ ha hb hbpos hDE.toIsLipSpaceField
    (fun j => (hEj j).continuous) hT (hconv.tendstoUniformlyOn) hy hyj hTτ hTτj

end TerminalFieldCoulomb.Hierarchy
