import Mathlib
import TerminalFieldCoulomb.Recovery.NoClipMeasurable
import TerminalFieldCoulomb.Hierarchy.RecPointMesh

/-!
# Deterministic interpolation for eq:noclip (`rec_noclip`; the corresponding source passage)

Source (the corresponding source passage): "The field difference inside eq:pointtail is Lipschitz in `x` with constant
`C_T a^{-3}` and in `t` with constant `C_T a^{-3}(1+√N)` there. … Apply eq:pointtail to each
component on a deterministic space-time mesh of gap at most `N^{-12}` … Between mesh points the
error is `o(b(0))` since `a^{-3} ≤ N`. Use the preceding time point and monotonicity of `b` …
Here each component is at most `b(s)/4 + o(b(0))` on the good event."

* `exists_lipschitz_kernelSmooth_uniform`: `‖K_a(z) − K_a(z')‖ ≤ C_ψ a^{-3} ‖z − z'‖`, `C_ψ`
  chosen before `a` (prep_kernel_split, `exists_bound_fderiv_kernelSmooth`).
* `norm_empSmoothField_sub_space_le`, `norm_empSmoothField_sub_cfg_le`: Lipschitz bounds of
  `(K_a * μ^x)(z)` in `z` and in the configuration `x` (sup norm).
* `empSmoothField_apply`: the `ℓ`-th component is the mesh quantity
  `N⁻¹ ∑ⱼ kernelComponent ψ a z ℓ (xⱼ)`.
* `norm_le_sqrt_three_mul`: components `≤ c` give Euclidean norm `≤ √3 c`.
* `noClipOn_of_mesh`: the deterministic interpolation step. Along a phase path whose positions are
  `V`-Lipschitz in time and stay in `[−ρ, ρ]³` on `[0, T]`, if every mesh component satisfies
  `|(K_a*μ_t^x)^ℓ(x) − E^ℓ(t,x)| ≤ b(t)/4`, the field `E` is `L_E`-Lipschitz in space and
  `M_E`-Lipschitz in time on `[0, T]`, `b` is monotone on `[0, T]`, and the interpolation error
  `(C_ψ a^{-3}(V + √3) + L_E √3 + M_E) δ` is at most `b(0)/2`, then `NoClipOn` holds on `[0, T]`.
  The coordinate mesh gap `δ` enters as the Euclidean gap `√3 δ`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Recovery

/-- `K_a` is `C_ψ a^{-3}`-Lipschitz, with `C_ψ` chosen before `a` (the corresponding source passage; prep_kernel_split). -/
theorem exists_lipschitz_kernelSmooth_uniform {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → ∀ z z' : Space,
      ‖kernelSmooth ψ a z - kernelSmooth ψ a z'‖ ≤ C * (a ^ 3)⁻¹ * ‖z - z'‖ := by
  obtain ⟨C, hC0, hC⟩ := hψ.exists_bound_fderiv_kernelSmooth
  refine ⟨C, hC0, fun a ha z z' => ?_⟩
  have hd : Differentiable ℝ (kernelSmooth ψ a) :=
    (hψ.contDiff_kernelSmooth ha).differentiable (by simp)
  have hb : ∀ w ∈ (univ : Set Space), ‖fderiv ℝ (kernelSmooth ψ a) w‖ ≤ C * (a ^ 3)⁻¹ := by
    intro w _
    refine (hC a ha w).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    rw [show (1 + 2 : ℕ) = 3 from rfl]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ ha.le (le_max_right _ _) 3)
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun w _ => hd w) hb trivial trivial

variable {ψ : Space → ℝ} {a : ℝ} {N : ℕ}

/-- An average of `N` vectors of norm `≤ c` has norm `≤ c` (`c ≥ 0`). -/
theorem norm_inv_smul_sum_le {N : ℕ} {g : Fin N → Space} {c : ℝ} (hc : 0 ≤ c)
    (hg : ∀ j, ‖g j‖ ≤ c) : ‖(N : ℝ)⁻¹ • ∑ j, g j‖ ≤ c := by
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0; simp [hc]
  have hN : (0 : ℝ) < N := by exact_mod_cast hpos
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hN.le]
  have hs : ‖∑ j, g j‖ ≤ N * c := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j, ‖g j‖ ≤ ∑ _j : Fin N, c := Finset.sum_le_sum fun j _ => hg j
      _ = N * c := by simp
  rw [inv_mul_le_iff₀ hN]
  exact hs

/-- `(K_a * μ^x)(z)` is Lipschitz in `z` with the kernel constant. -/
theorem norm_empSmoothField_sub_space_le {C : ℝ} (hC0 : 0 ≤ C)
    (hK : ∀ z z' : Space, ‖kernelSmooth ψ a z - kernelSmooth ψ a z'‖ ≤ C * ‖z - z'‖)
    (x : Cfg N) (z z' : Space) :
    ‖empSmoothField ψ a N x z - empSmoothField ψ a N x z'‖ ≤ C * ‖z - z'‖ := by
  unfold empSmoothField
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  refine norm_inv_smul_sum_le (by positivity) fun j => ?_
  have := hK (z - x j) (z' - x j)
  rwa [sub_sub_sub_cancel_right] at this

/-- `(K_a * μ^x)(z)` is Lipschitz in the configuration `x` (sup norm) with the kernel constant. -/
theorem norm_empSmoothField_sub_cfg_le {C : ℝ} (hC0 : 0 ≤ C)
    (hK : ∀ z z' : Space, ‖kernelSmooth ψ a z - kernelSmooth ψ a z'‖ ≤ C * ‖z - z'‖)
    (x x' : Cfg N) (z : Space) :
    ‖empSmoothField ψ a N x z - empSmoothField ψ a N x' z‖ ≤ C * ‖x - x'‖ := by
  unfold empSmoothField
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  refine norm_inv_smul_sum_le (by positivity) fun j => ?_
  refine (hK (z - x j) (z - x' j)).trans (mul_le_mul_of_nonneg_left ?_ hC0)
  rw [sub_sub_sub_cancel_left, norm_sub_rev]
  have := norm_le_pi_norm (x - x') j
  simpa using this

/-- The `ℓ`-th component of `(K_a * μ^x)(z)` is the mesh quantity of eq:pointtail. -/
theorem empSmoothField_apply (x : Cfg N) (z : Space) (ℓ : Fin 3) :
    empSmoothField ψ a N x z ℓ =
      (N : ℝ)⁻¹ * ∑ j : Fin N, Potential.kernelComponent ψ a z ℓ (x j) := by
  unfold empSmoothField Potential.kernelComponent
  simp [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply]

/-- Components bounded by `c` give Euclidean norm at most `√3 c`. -/
theorem norm_le_sqrt_three_mul {v : Space} {c : ℝ} (hv : ∀ k, |v k| ≤ c) : ‖v‖ ≤ √3 * c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (hv 0)
  rw [EuclideanSpace.norm_eq, show √3 * c = √(3 * c ^ 2) by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hc]]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_three]
  have h : ∀ k, ‖v k‖ ^ 2 ≤ c ^ 2 := fun k => by
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hv k) 2
  linarith [h 0, h 1, h 2]

/-- **Deterministic interpolation step of eq:noclip** (the corresponding source passage). -/
theorem noClipOn_of_mesh {C LE ME V δ ρ T : ℝ} (hC0 : 0 ≤ C)
    (hK : ∀ z z' : Space, ‖kernelSmooth ψ a z - kernelSmooth ψ a z'‖ ≤ C * ‖z - z'‖)
    {E : ℝ → Space → Space} (hLE : 0 ≤ LE)
    (hEx : ∀ s ∈ Icc 0 T, ∀ x x', ‖E s x - E s x'‖ ≤ LE * ‖x - x'‖) (hME : 0 ≤ ME)
    (hEt : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ x, ‖E s x - E t x‖ ≤ ME * |s - t|)
    {b : ℝ → ℝ} (hb : MonotoneOn b (Icc 0 T)) {y : ℝ → PS N} (hV : 0 ≤ V)
    (hyV : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖(y s).1 - (y t).1‖ ≤ V * |s - t|)
    (hyρ : ∀ s ∈ Icc 0 T, ∀ i k, |(y s).1 i k| ≤ ρ) (hδ : 0 ≤ δ)
    {Tm : Finset ℝ} {Xm : Finset Space} (hTI : ∀ t ∈ Tm, t ∈ Icc 0 T)
    (hTy : ∀ s ∈ Icc 0 T, ∃ t ∈ Tm, t ≤ s ∧ s - t ≤ δ)
    (hXy : ∀ z : Space, (∀ k, |z k| ≤ ρ) → ∃ x ∈ Xm, ∀ k, |z k - x k| ≤ δ)
    (hmesh : ∀ t ∈ Tm, ∀ x ∈ Xm, ∀ ℓ : Fin 3,
      |(N : ℝ)⁻¹ * ∑ j : Fin N, Potential.kernelComponent ψ a x ℓ ((y t).1 j) - E t x ℓ| ≤ b t / 4)
    (herr : (C * (V + √3) + LE * √3 + ME) * δ ≤ b 0 / 2) :
    NoClipOn ψ a b E N y T := by
  intro s hs i
  set z := (y s).1 i with hz
  obtain ⟨t, htm, hts, hstδ⟩ := hTy s hs
  have ht := hTI t htm
  obtain ⟨x, hxm, hzx⟩ := hXy z (hyρ s hs i)
  have h3 : √3 ≤ 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h30 : 0 ≤ √3 := Real.sqrt_nonneg _
  have hb0s : b 0 ≤ b s := hb ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1
  have hbts : b t ≤ b s := hb ht hs hts
  have herr0 : 0 ≤ (C * (V + √3) + LE * √3 + ME) * δ := by positivity
  have hbs0 : 0 ≤ b s := by linarith
  -- the mesh value as a vector
  have hFtx : ‖empSmoothField ψ a N (y t).1 x - E t x‖ ≤ √3 * (b t / 4) := by
    refine norm_le_sqrt_three_mul fun ℓ => ?_
    rw [PiLp.sub_apply, empSmoothField_apply]
    exact hmesh t htm x hxm ℓ
  have hzx' : ‖z - x‖ ≤ √3 * δ := norm_le_sqrt_three_mul fun k => by
    rw [PiLp.sub_apply]; exact hzx k
  have hst : |s - t| ≤ δ := by rw [abs_of_nonneg (by linarith)]; exact hstδ
  -- the interpolation error
  have hdiff : ‖(empSmoothField ψ a N (y s).1 z - E s z) - (empSmoothField ψ a N (y t).1 x - E t x)‖
      ≤ (C * (V + √3) + LE * √3 + ME) * δ := by
    have e : (empSmoothField ψ a N (y s).1 z - E s z) - (empSmoothField ψ a N (y t).1 x - E t x) =
        (empSmoothField ψ a N (y s).1 z - empSmoothField ψ a N (y t).1 z) +
        (empSmoothField ψ a N (y t).1 z - empSmoothField ψ a N (y t).1 x) -
        (E s z - E t z) - (E t z - E t x) := by abel
    rw [e]
    have h1 := norm_empSmoothField_sub_cfg_le hC0 hK (y s).1 (y t).1 z
    have h2 := norm_empSmoothField_sub_space_le hC0 hK (y t).1 z x
    have h3' := hEt s hs t ht z
    have h4 := hEx t ht z x
    have h5 := hyV s hs t ht
    have h1' : C * ‖(y s).1 - (y t).1‖ ≤ C * (V * δ) :=
      mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_left hst hV)) hC0
    have h2' : C * ‖z - x‖ ≤ C * (√3 * δ) := mul_le_mul_of_nonneg_left hzx' hC0
    have h3'' : ME * |s - t| ≤ ME * δ := mul_le_mul_of_nonneg_left hst hME
    have h4' : LE * ‖z - x‖ ≤ LE * (√3 * δ) := mul_le_mul_of_nonneg_left hzx' hLE
    calc ‖(empSmoothField ψ a N (y s).1 z - empSmoothField ψ a N (y t).1 z) +
          (empSmoothField ψ a N (y t).1 z - empSmoothField ψ a N (y t).1 x) -
          (E s z - E t z) - (E t z - E t x)‖
        ≤ ‖empSmoothField ψ a N (y s).1 z - empSmoothField ψ a N (y t).1 z‖ +
          ‖empSmoothField ψ a N (y t).1 z - empSmoothField ψ a N (y t).1 x‖ +
          ‖E s z - E t z‖ + ‖E t z - E t x‖ := by
          have g1 := norm_sub_le ((empSmoothField ψ a N (y s).1 z -
            empSmoothField ψ a N (y t).1 z) + (empSmoothField ψ a N (y t).1 z -
            empSmoothField ψ a N (y t).1 x) - (E s z - E t z)) (E t z - E t x)
          have g2 := norm_sub_le ((empSmoothField ψ a N (y s).1 z -
            empSmoothField ψ a N (y t).1 z) + (empSmoothField ψ a N (y t).1 z -
            empSmoothField ψ a N (y t).1 x)) (E s z - E t z)
          have g3 := norm_add_le (empSmoothField ψ a N (y s).1 z -
            empSmoothField ψ a N (y t).1 z) (empSmoothField ψ a N (y t).1 z -
            empSmoothField ψ a N (y t).1 x)
          linarith
      _ ≤ (C * (V + √3) + LE * √3 + ME) * δ := by nlinarith
  have hfin : ‖empSmoothField ψ a N (y s).1 z - E s z‖ ≤ b s := by
    have h := norm_sub_norm_le (empSmoothField ψ a N (y s).1 z - E s z)
      (empSmoothField ψ a N (y t).1 x - E t x)
    nlinarith
  exact hfin

end TerminalFieldCoulomb.Hierarchy
