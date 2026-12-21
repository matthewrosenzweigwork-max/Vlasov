module

public import KineticRiesz.Impl.LaneI.X7gIC3Stress1
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# X7g IC.3a, item 5 of `serreStress_props` (source l.8935-8968): the weak divergence of the Serre stress

For continuous compactly supported `rho` and `C^1` compactly supported `psi`, with `0 < s`, `s + 1 < d`:
`int sum_kl S_kl d_l psi_k = int sum_k rho psi_k (int a_k(y) rho(x - y) dy)`, `a_k(y) = y_k / |y|^(s+2)`.
Route (the source's): `x = x' + u y`, FTC in `u` on `psi(x' + u y)`, the translations `x' -> x' - y` and the
reflection `y -> -y`, the kernel `a_k` being odd.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC3Stress2

open MeasureTheory Set Metric KineticRiesz KineticRiesz.Impl.LaneI.X7gIC3
  KineticRiesz.Impl.LaneI.X7gIC3Aux KineticRiesz.Impl.LaneI.X7gIC3Fub
  KineticRiesz.Impl.LaneI.X7gIC3Stress1

variable {d : ℕ}

/-- The odd kernel `a_k(y) = y_k / |y|^(s+2)`. -/
noncomputable def akf (s : ℝ) (k : Fin d) (y : Pos d) : ℝ := y k / ‖y‖ ^ (s + 2)

theorem measurable_akf (s : ℝ) (k : Fin d) : Measurable (akf (d := d) s k) := by
  unfold akf
  exact (measurable_coord k).div (measurable_norm.pow_const _)

theorem akf_neg (s : ℝ) (k : Fin d) (y : Pos d) : akf s k (-y) = - akf s k y := by
  unfold akf
  rw [norm_neg, PiLp.neg_apply, neg_div]

theorem ker_eq_akf (s : ℝ) (k l : Fin d) (y : Pos d) : ker s k l y = akf s k y * y l := by
  unfold ker akf
  rw [div_mul_eq_mul_div]

theorem abs_akf_le {s : ℝ} (hs : 0 < s) (k : Fin d) (y : Pos d) :
    |akf s k y| ≤ ‖y‖ ^ (-(s + 1)) := by
  by_cases hy : y = 0
  · subst hy
    have h0 : 0 ≤ ‖(0 : Pos d)‖ ^ (-(s + 1)) := Real.rpow_nonneg (norm_nonneg _) _
    simpa [akf] using h0
  · have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hk : |y k| ≤ ‖y‖ := by
      have := PiLp.norm_apply_le y k
      rwa [Real.norm_eq_abs] at this
    have hp : 0 < ‖y‖ ^ (s + 2) := Real.rpow_pos_of_pos hn _
    unfold akf
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    have e : ‖y‖ ^ (-(s + 1)) * ‖y‖ ^ (s + 2) = ‖y‖ := by
      rw [← Real.rpow_add hn]
      have : (-(s + 1) + (s + 2)) = (1 : ℝ) := by ring
      rw [this, Real.rpow_one]
    rw [e]
    exact hk

theorem fderiv_lin (φ : Pos d → ℝ) (z y : Pos d) :
    (fderiv ℝ φ z) y = ∑ l, y l * fderiv ℝ φ z (EuclideanSpace.single l 1) := by
  have hy := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr y
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at hy
  conv_lhs => rw [← hy]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [map_smul, smul_eq_mul]

theorem integral_fderiv_line {φ : Pos d → ℝ} (hφ : ContDiff ℝ 1 φ) (x y : Pos d) :
    ∫ u in Ioc (0 : ℝ) 1, fderiv ℝ φ (x + u • y) y = φ (x + y) - φ x := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ => φ (x + u • y)) (fderiv ℝ φ (x + u • y) y) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => x + u • y) y u := by
      simpa using HasDerivAt.const_add x (HasDerivAt.smul_const (hasDerivAt_id u) y)
    exact ((hφ.differentiable one_ne_zero (x + u • y)).hasFDerivAt).comp_hasDerivAt u h1
  have hc : Continuous fun u : ℝ => fderiv ℝ φ (x + u • y) y :=
    ((hφ.continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  rw [← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ => φ (x + u • y))
    (fun u _ => hd u) (hc.intervalIntegrable _ _)]
  simp

theorem contDiff_comp_proj {ψ : Pos d → Pos d} (hψ : ContDiff ℝ 1 ψ) (k : Fin d) :
    ContDiff ℝ 1 (fun y => ψ y k) := by
  have h : ContDiff ℝ 1 (EuclideanSpace.proj (𝕜 := ℝ) k) := ContinuousLinearMap.contDiff _
  exact h.comp hψ

theorem compactSupport_comp_proj {ψ : Pos d → Pos d} (hψc : HasCompactSupport ψ) (k : Fin d) :
    HasCompactSupport (fun y => ψ y k) :=
  hψc.comp_left (g := EuclideanSpace.proj (𝕜 := ℝ) k) (map_zero _)

theorem exists_bound_fderiv {ψ : Pos d → Pos d} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (k : Fin d) (v : Pos d) : ∃ C : ℝ, ∀ z, |fderiv ℝ (fun y => ψ y k) z v| ≤ C := by
  have hc : Continuous fun z => fderiv ℝ (fun y => ψ y k) z v :=
    ((contDiff_comp_proj hψ k).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs : HasCompactSupport fun z => fderiv ℝ (fun y => ψ y k) z v :=
    ((compactSupport_comp_proj hψc k).fderiv ℝ).comp_left
      (g := fun L : Pos d →L[ℝ] ℝ => L v) (by simp)
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hcs
  exact ⟨C, fun z => by simpa [Real.norm_eq_abs] using hC z⟩

theorem integrable_of_vanish {ρ F : Pos d → ℝ} (hρc : HasCompactSupport ρ) (hF : Continuous F)
    (hz : ∀ x, ρ x = 0 → F x = 0) : Integrable F :=
  hF.integrable_of_hasCompactSupport (hρc.mono (fun x hx h => hx (hz x h)))

theorem integrable_ux {c : ℝ × Pos d → ℝ} (hc : Continuous c) {B : ℝ} (hB : ∀ p, |c p| ≤ B)
    {g : Pos d → ℝ} (hg : Integrable g) :
    Integrable (fun p : ℝ × Pos d => c p * g p.2) (UI.prod volume) := by
  have h1 : Integrable (fun p : ℝ × Pos d => B * (1 * |g p.2|)) (UI.prod volume) :=
    ((integrable_const (1 : ℝ)).mul_prod hg.abs).const_mul B
  refine Integrable.mono' h1 ?_ (Filter.Eventually.of_forall (fun p => ?_))
  · exact hc.aestronglyMeasurable.mul (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd)
  · rw [Real.norm_eq_abs, abs_mul, one_mul]
    exact mul_le_mul_of_nonneg_right (hB p) (abs_nonneg _)

/-- `∂_l ψ_k (x)`. -/
noncomputable def Dl (ψ : Pos d → Pos d) (k l : Fin d) (x : Pos d) : ℝ :=
  fderiv ℝ (fun y => ψ y k) x (EuclideanSpace.single l 1)

/-- The combined `(x,u,y)` integrand `sum_kl y_k y_l / |y|^(s+2) rho rho d_l psi_k`. -/
noncomputable def Fq (s : ℝ) (ρ : Pos d → ℝ) (ψ : Pos d → Pos d) (x : Pos d) (q : ℝ × Pos d) : ℝ :=
  ∑ k, ∑ l, (ker s k l q.2 * (ρ (x + (1 - q.1) • q.2) * ρ (x - q.1 • q.2))) * Dl ψ k l x

theorem lhs_eq {s : ℝ} (hs : 0 < s) (hsd : s < d) {ρ : Pos d → ℝ} (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) (ψ : Pos d → Pos d) (x : Pos d) :
    ∑ k, ∑ l, serreStress s ρ x k l * Dl ψ k l x =
      (1 / 2 : ℝ) * ∫ q : ℝ × Pos d, Fq s ρ ψ x q ∂(UI.prod volume) := by
  have hI := integrable_fixed' hs hsd hρ hρc x
  unfold Fq
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _
    (fun l _ => (hI k l).mul_const (Dl ψ k l x))), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [integral_finsetSum _ (fun l _ => (hI k l).mul_const (Dl ψ k l x)), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [integral_mul_const, entry_eq hs hsd hρ hρc x k l]
  unfold Iint
  ring

theorem integrable_Fq {s : ℝ} (hs : 0 < s) (hsd : s < d) {ρ : Pos d → ℝ} (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) {ψ : Pos d → Pos d} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) :
    Integrable (fun p : Pos d × (ℝ × Pos d) => Fq s ρ ψ p.1 p.2)
      (volume.prod (UI.prod volume)) := by
  unfold Fq
  refine integrable_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => ?_))
  obtain ⟨C, hC⟩ := exists_bound_fderiv hψ hψc k (EuclideanSpace.single l 1)
  have hcont : Continuous fun p : Pos d × (ℝ × Pos d) => Dl ψ k l p.1 :=
    (((contDiff_comp_proj hψ k).continuous_fderiv one_ne_zero).comp
      continuous_fst).clm_apply continuous_const
  exact (integrable_triple (hd1_of hs hsd) hsd hρ hρc (measurable_ker s k l)
    (fun y => abs_ker_le hs k l y)).mul_bdd hcont.aestronglyMeasurable (c := C)
    (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs, Dl] using hC p.1)

/-- The `x`-integral after the translation `x = x' + u y`. -/
noncomputable def Gt (s : ℝ) (ρ : Pos d → ℝ) (ψ : Pos d → Pos d) (q : ℝ × Pos d) : ℝ :=
  ∫ x' : Pos d, (∑ k, akf s k q.2 * fderiv ℝ (fun z => ψ z k) (x' + q.1 • q.2) q.2) *
    (ρ (x' + q.2) * ρ x')

theorem inner_x {s : ℝ} {ρ : Pos d → ℝ} (ψ : Pos d → Pos d) (q : ℝ × Pos d) :
    ∫ x : Pos d, Fq s ρ ψ x q = Gt s ρ ψ q := by
  rw [← integral_add_right_eq_self (μ := volume) (fun x : Pos d => Fq s ρ ψ x q) (q.1 • q.2)]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x' => ?_))
  have e1 : x' + q.1 • q.2 + (1 - q.1) • q.2 = x' + q.2 := by module
  have e2 : x' + q.1 • q.2 - q.1 • q.2 = x' := by abel
  simp only [Fq, e1, e2]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [fderiv_lin, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  simp only [Dl, ker_eq_akf]
  ring

/-- The `y`-integrand after the FTC in `u`. -/
noncomputable def Hh (s : ℝ) (ρ : Pos d → ℝ) (ψ : Pos d → Pos d) (y : Pos d) : ℝ :=
  ∫ x' : Pos d, (ρ (x' + y) * ρ x') * ∑ k, akf s k y * (ψ (x' + y) k - ψ x' k)

theorem inner_u {s : ℝ} {ρ : Pos d → ℝ} (hρ : Continuous ρ) (hρc : HasCompactSupport ρ)
    {ψ : Pos d → Pos d} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (y : Pos d) :
    ∫ u, Gt s ρ ψ (u, y) ∂UI = Hh s ρ ψ y := by
  have hg : Integrable (fun x' : Pos d => ρ (x' + y) * ρ x') :=
    integrable_of_vanish hρc ((hρ.comp (continuous_id.add continuous_const)).mul hρ)
      (fun x hx => by rw [hx, mul_zero])
  choose C hC using fun k => exists_bound_fderiv hψ hψc k y
  have hcc : Continuous fun p : ℝ × Pos d =>
      ∑ k, akf s k y * fderiv ℝ (fun z => ψ z k) (p.2 + p.1 • y) y :=
    continuous_finsetSum _ (fun k _ => continuous_const.mul
      ((((contDiff_comp_proj hψ k).continuous_fderiv one_ne_zero).comp
        (continuous_snd.add (continuous_fst.smul continuous_const))).clm_apply continuous_const))
  have hB : ∀ p : ℝ × Pos d, |∑ k, akf s k y * fderiv ℝ (fun z => ψ z k) (p.2 + p.1 • y) y| ≤
      ∑ k, |akf s k y| * C k := by
    intro p
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC k _) (abs_nonneg _)
  have hint := integrable_ux hcc hB hg
  unfold Gt Hh
  simp only
  rw [integral_integral_swap (f := fun (u : ℝ) (x' : Pos d) =>
    (∑ k, akf s k y * fderiv ℝ (fun z => ψ z k) (x' + u • y) y) * (ρ (x' + y) * ρ x')) hint]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x' => ?_))
  dsimp only
  have hk : ∀ k : Fin d, Integrable (fun u : ℝ =>
      akf s k y * fderiv ℝ (fun z => ψ z k) (x' + u • y) y) UI := by
    intro k
    exact (continuous_const.mul ((((contDiff_comp_proj hψ k).continuous_fderiv
      one_ne_zero).comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
        continuous_const)).integrableOn_Ioc
  have hfl : ∀ k : Fin d, ∫ u in Ioc (0 : ℝ) 1, fderiv ℝ (fun z => ψ z k) (x' + u • y) y =
      ψ (x' + y) k - ψ x' k := fun k => integral_fderiv_line (contDiff_comp_proj hψ k) x' y
  rw [integral_mul_const, integral_finsetSum (μ := UI) Finset.univ
    (f := fun (k : Fin d) (u : ℝ) => akf s k y * fderiv ℝ (fun z => ψ z k) (x' + u • y) y)
    (fun k _ => hk k)]
  simp only [integral_const_mul, hfl]
  rw [mul_comm]

/-- Component `k` of the minus-side pair integral. -/
noncomputable def Am (s : ℝ) (ρ : Pos d → ℝ) (ψ : Pos d → Pos d) (k : Fin d) (y : Pos d) : ℝ :=
  ∫ x : Pos d, akf s k y * (ρ (x + (-1 : ℝ) • y) * (ρ x * ψ x k))

/-- Component `k` of the plus-side pair integral. -/
noncomputable def Ap (s : ℝ) (ρ : Pos d → ℝ) (ψ : Pos d → Pos d) (k : Fin d) (y : Pos d) : ℝ :=
  ∫ x : Pos d, akf s k y * (ρ (x + (1 : ℝ) • y) * (ρ x * ψ x k))

theorem split_H {s : ℝ} {ρ : Pos d → ℝ} (hρ : Continuous ρ) (hρc : HasCompactSupport ρ)
    {ψ : Pos d → Pos d} (hψ : ContDiff ℝ 1 ψ) (y : Pos d) :
    Hh s ρ ψ y = ∑ k, (Am s ρ ψ k y - Ap s ρ ψ k y) := by
  have hψ' : ∀ k : Fin d, Continuous fun z => ψ z k :=
    fun k => (contDiff_comp_proj hψ k).continuous
  have hk : ∀ k : Fin d, Integrable (fun x' : Pos d =>
      akf s k y * ((ρ (x' + y) * ρ x') * ψ (x' + y) k)) := fun k =>
    integrable_of_vanish hρc (continuous_const.mul (((hρ.comp (continuous_id.add continuous_const)).mul
      hρ).mul ((hψ' k).comp (continuous_id.add continuous_const))))
      (fun x hx => by rw [hx]; simp)
  have hk' : ∀ k : Fin d, Integrable (fun x' : Pos d =>
      akf s k y * ((ρ (x' + y) * ρ x') * ψ x' k)) := fun k =>
    integrable_of_vanish hρc (continuous_const.mul (((hρ.comp (continuous_id.add continuous_const)).mul
      hρ).mul (hψ' k)))
      (fun x hx => by rw [hx]; simp)
  have hpt : ∀ x' : Pos d, (ρ (x' + y) * ρ x') * ∑ k, akf s k y * (ψ (x' + y) k - ψ x' k) =
      ∑ k, (akf s k y * ((ρ (x' + y) * ρ x') * ψ (x' + y) k) -
        akf s k y * ((ρ (x' + y) * ρ x') * ψ x' k)) := by
    intro x'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  unfold Hh
  simp only [hpt]
  rw [integral_finsetSum (μ := volume) Finset.univ
    (f := fun (k : Fin d) (x' : Pos d) => akf s k y * ((ρ (x' + y) * ρ x') * ψ (x' + y) k) -
      akf s k y * ((ρ (x' + y) * ρ x') * ψ x' k)) (fun k _ => (hk k).sub (hk' k))]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [integral_sub (hk k) (hk' k)]
  unfold Am Ap
  congr 1
  · rw [← integral_add_right_eq_self (μ := volume)
      (fun x => akf s k y * (ρ (x + (-1 : ℝ) • y) * (ρ x * ψ x k))) y]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x' => ?_))
    have e : x' + y + (-1 : ℝ) • y = x' := by module
    simp only [e]
    ring
  · refine integral_congr_ae (Filter.Eventually.of_forall (fun x' => ?_))
    simp only [one_smul]
    ring

theorem Ap_neg (s : ℝ) (ρ : Pos d → ℝ) (ψ : Pos d → Pos d) (k : Fin d) (y : Pos d) :
    Ap s ρ ψ k (-y) = - Am s ρ ψ k y := by
  unfold Ap Am
  rw [← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  have e : (1 : ℝ) • (-y) = (-1 : ℝ) • y := by module
  rw [akf_neg, e]
  ring

theorem integral_Ap_eq (s : ℝ) (ρ : Pos d → ℝ) (ψ : Pos d → Pos d) (k : Fin d) :
    ∫ y, Ap s ρ ψ k y = - ∫ y, Am s ρ ψ k y := by
  have h : ∫ y, Ap s ρ ψ k y = ∫ y, Ap s ρ ψ k (-y) :=
    (integral_neg_eq_self (fun y => Ap s ρ ψ k y) volume).symm
  rw [h]
  simp only [Ap_neg, integral_neg]

theorem inner_y {s : ℝ} {ρ : Pos d → ℝ} (ψ : Pos d → Pos d) (k : Fin d) (x : Pos d) :
    ∫ y : Pos d, akf s k y * (ρ (x + (-1 : ℝ) • y) * (ρ x * ψ x k)) =
      (ρ x * ψ x k) * ∫ y : Pos d, akf s k y * ρ (x - y) := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
  have e : x + (-1 : ℝ) • y = x - y := by module
  simp only [e]
  ring

/-- Item 5, generic form. -/
theorem weak_div_gen {s : ℝ} (hs : 0 < s) (hsd1 : s + 1 < d) {ρ : Pos d → ℝ}
    (hρ : Continuous ρ) (hρc : HasCompactSupport ρ) {ψ : Pos d → Pos d}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∫ x, ∑ k, ∑ l, serreStress s ρ x k l * Dl ψ k l x =
      ∫ x, ∑ k, (ρ x * ψ x k) * ∫ y, akf s k y * ρ (x - y) := by
  have hsd : s < d := by linarith
  have hd := hd1_of hs hsd
  have hψ' : ∀ k : Fin d, Continuous fun z => ψ z k :=
    fun k => (contDiff_comp_proj hψ k).continuous
  have hwc : ∀ k : Fin d, HasCompactSupport fun x => ρ x * ψ x k := fun k =>
    (hρc.mul_right (f' := fun x => ψ x k))
  have hpair : ∀ (e : ℝ), |e| = 1 → ∀ k : Fin d,
      Integrable (fun p : Pos d × Pos d => akf s k p.2 * (ρ (p.1 + e • p.2) * (ρ p.1 * ψ p.1 k)))
        (volume.prod volume) := fun e he k =>
    integrable_pair hd hsd1 hρ hρc (hρ.mul (hψ' k)) (hwc k) he (measurable_akf s k)
      (fun y => abs_akf_le hs k y)
  have hAm : ∀ k : Fin d, Integrable (fun y => Am s ρ ψ k y) :=
    fun k => (hpair (-1) (by simp) k).integral_prod_right
  have hAp : ∀ k : Fin d, Integrable (fun y => Ap s ρ ψ k y) :=
    fun k => (hpair 1 (by simp) k).integral_prod_right
  have h1 : (fun x => ∑ k, ∑ l, serreStress s ρ x k l * Dl ψ k l x) =
      fun x => (1 / 2 : ℝ) * ∫ q : ℝ × Pos d, Fq s ρ ψ x q ∂(UI.prod volume) :=
    funext (fun x => lhs_eq hs hsd hρ hρc ψ x)
  have hFq := integrable_Fq hs hsd hρ hρc hψ hψc
  have hĜ : Integrable (fun q : ℝ × Pos d => Gt s ρ ψ q) (UI.prod volume) :=
    (hFq.integral_prod_right).congr (Filter.Eventually.of_forall (fun q => inner_x ψ q))
  have hsw : ∀ k : Fin d, ∫ y, Am s ρ ψ k y =
      ∫ x : Pos d, (ρ x * ψ x k) * ∫ y : Pos d, akf s k y * ρ (x - y) := by
    intro k
    unfold Am
    rw [integral_integral_swap (f := fun (y x : Pos d) =>
      akf s k y * (ρ (x + (-1 : ℝ) • y) * (ρ x * ψ x k))) (hpair (-1) (by simp) k).swap]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun x => inner_y ψ k x))
  have hE : ∀ k : Fin d, Integrable (fun x : Pos d =>
      (ρ x * ψ x k) * ∫ y : Pos d, akf s k y * ρ (x - y)) := fun k =>
    ((hpair (-1) (by simp) k).integral_prod_left).congr
      (Filter.Eventually.of_forall (fun x => inner_y ψ k x))
  calc ∫ x, ∑ k, ∑ l, serreStress s ρ x k l * Dl ψ k l x
      = (1 / 2 : ℝ) * ∫ x : Pos d, ∫ q : ℝ × Pos d, Fq s ρ ψ x q ∂(UI.prod volume) := by
        rw [h1, integral_const_mul]
    _ = (1 / 2 : ℝ) * ∫ q : ℝ × Pos d, (∫ x : Pos d, Fq s ρ ψ x q) ∂(UI.prod volume) := by
        rw [integral_integral_swap (f := fun (x : Pos d) (q : ℝ × Pos d) => Fq s ρ ψ x q) hFq]
    _ = (1 / 2 : ℝ) * ∫ q : ℝ × Pos d, Gt s ρ ψ q ∂(UI.prod volume) := by
        simp only [inner_x]
    _ = (1 / 2 : ℝ) * ∫ y : Pos d, ∫ u, Gt s ρ ψ (u, y) ∂UI := by
        rw [integral_prod_symm _ hĜ]
    _ = (1 / 2 : ℝ) * ∫ y : Pos d, Hh s ρ ψ y := by
        simp only [inner_u hρ hρc hψ hψc]
    _ = (1 / 2 : ℝ) * ∫ y : Pos d, ∑ k, (Am s ρ ψ k y - Ap s ρ ψ k y) := by
        simp only [split_H hρ hρc hψ]
    _ = (1 / 2 : ℝ) * ∑ k, ((∫ y, Am s ρ ψ k y) - ∫ y, Ap s ρ ψ k y) := by
        rw [integral_finsetSum (μ := volume) Finset.univ
          (f := fun (k : Fin d) (y : Pos d) => Am s ρ ψ k y - Ap s ρ ψ k y)
          (fun k _ => (hAm k).sub (hAp k))]
        congr 1
        exact Finset.sum_congr rfl (fun k _ => integral_sub (hAm k) (hAp k))
    _ = ∑ k, ∫ y, Am s ρ ψ k y := by
        simp only [integral_Ap_eq, sub_neg_eq_add]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        ring
    _ = ∑ k, ∫ x : Pos d, (ρ x * ψ x k) * ∫ y : Pos d, akf s k y * ρ (x - y) :=
        Finset.sum_congr rfl (fun k _ => hsw k)
    _ = ∫ x, ∑ k, (ρ x * ψ x k) * ∫ y, akf s k y * ρ (x - y) :=
        (integral_finsetSum _ (fun k _ => hE k)).symm

end KineticRiesz.Impl.LaneI.X7gIC3Stress2
