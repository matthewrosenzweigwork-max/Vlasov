module

public import KineticRiesz.Impl.LaneC.ContigDefs
public import KineticRiesz.Impl.LaneE.CriterionTV
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Joint convergence of two disjoint fixed-size blocks under a symmetric law.
No product assumption except on the limiting law. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneC.Chaos
open Set MeasureTheory Filter Topology ProbabilityTheory
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.Contig
open scoped BoundedContinuousFunction ENNReal

variable {d k N : ℕ}
variable (u : Config d k →ᵇ ℝ)

def cross : Config d (k+k) →ᵇ ℝ :=
  u.compContinuous ⟨fun Z => Z ∘ Fin.castAdd k, by fun_prop⟩ *
    u.compContinuous ⟨fun Z => Z ∘ Fin.natAdd k, by fun_prop⟩

def block (l : Fin (N / k)) (Z : Config d N) : ℝ := u (Z ∘ blockEmb l)

def avg (Z : Config d N) : ℝ := ((N / k : ℕ) : ℝ)⁻¹ * ∑ l, block u l Z

theorem block_meas (l : Fin (N / k)) : Measurable (block (N := N) u l) :=
  u.continuous.measurable.comp (by fun_prop : Measurable (fun Z : Config d N => Z ∘ blockEmb l))

theorem block_le (l : Fin (N / k)) (Z : Config d N) : |block u l Z| ≤ ‖u‖ := by
  rw [← Real.norm_eq_abs]
  exact u.norm_coe_le_norm _

theorem block_int {P : Measure (Config d N)} [IsProbabilityMeasure P] (l : Fin (N / k)) :
    Integrable (block (N := N) u l) P :=
  Integrable.of_bound (block_meas u l).aestronglyMeasurable ‖u‖ (ae_of_all _ fun z =>
    u.norm_coe_le_norm (z ∘ blockEmb l))

theorem avg_meas : Measurable (avg (N := N) u) :=
  measurable_const.mul (Finset.measurable_sum _ fun l _ => block_meas u l)

theorem avg_le (Z : Config d N) : |avg u Z| ≤ ‖u‖ := by
  let L : ℝ := ((N / k : ℕ) : ℝ)
  have hL : 0 ≤ L := by unfold L; positivity
  by_cases h : L = 0
  · change |L⁻¹ * _| ≤ ‖u‖
    rw [h, inv_zero, zero_mul, abs_zero]; exact norm_nonneg _
  change |L⁻¹ * _| ≤ ‖u‖
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hL)]
  apply (inv_mul_le_iff₀ (lt_of_le_of_ne hL (Ne.symm h))).2
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have H := Finset.sum_le_sum (s := Finset.univ) (fun l _ => block_le u l Z)
  simpa [L] using H

theorem avg_int {P : Measure (Config d N)} [IsProbabilityMeasure P] : Integrable (avg u) P :=
  Integrable.of_bound (avg_meas u).aestronglyMeasurable ‖u‖
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact avg_le u z)

theorem avg_sq_int {P : Measure (Config d N)} [IsProbabilityMeasure P] :
    Integrable (fun z => avg u z ^ 2) P :=
  Integrable.of_bound ((avg_meas u).pow_const 2).aestronglyMeasurable (‖u‖ ^ 2)
    (ae_of_all _ fun z => by
      rw [norm_pow, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (avg_le u z) 2)

theorem sample_first {P : Measure (Config d N)} (hP : IsSymmetric P)
    (hk : k ≤ N) {e : Fin k → Fin N} (he : Function.Injective e) :
    (∫ z, u (z ∘ e) ∂P) = ∫ z, u z ∂margLE k hk P := by
  have hm : Measurable (fun z : Config d N => z ∘ e) := by fun_prop
  rw [← integral_map hm.aemeasurable u.continuous.measurable.aestronglyMeasurable,
    map_comp_injective_eq_margLE hk hP he]

theorem avg_integral {P : Measure (Config d N)} [IsProbabilityMeasure P]
    (hP : IsSymmetric P) (hk : k ≤ N) (hL : 0 < N / k) :
    (∫ z, avg u z ∂P) = ∫ z, u z ∂margLE k hk P := by
  have h (l : Fin (N / k)) : (∫ z, block u l z ∂P) = ∫ z, u z ∂margLE k hk P :=
    sample_first u hP hk (blockEmb_injective l)
  unfold avg
  rw [integral_const_mul, integral_finsetSum _ (fun l _ => block_int u l)]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ (by exact_mod_cast hL.ne' : ((N / k : ℕ) : ℝ) ≠ 0)]

theorem cross_int {P : Measure (Config d N)} (hP : IsSymmetric P)
    (hk : k + k ≤ N) {i j : Fin (N / k)} (hij : i ≠ j) :
    (∫ z, block u i z * block u j z ∂P) = ∫ z, cross u z ∂margLE (k+k) hk P := by
  let e := Fin.append (blockEmb (k := k) (N := N) i) (blockEmb j)
  have he : Function.Injective e := Fin.append_injective_iff.mpr
    ⟨blockEmb_injective i, blockEmb_injective j, blockEmb_ne hij⟩
  rw [← sample_first (cross u) hP hk he]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have hleft : (z ∘ e) ∘ Fin.castAdd k = z ∘ blockEmb i := by funext r; simp [e]
  have hright : (z ∘ e) ∘ Fin.natAdd k = z ∘ blockEmb j := by
    funext r
    simp only [Function.comp_apply,e,Fin.append_right]
  change block u i z * block u j z = u ((z ∘ e) ∘ Fin.castAdd k) * u ((z ∘ e) ∘ Fin.natAdd k)
  rw [hleft, hright]
  rfl

theorem cross_prod (ν : Measure (Phase d)) [IsProbabilityMeasure ν]
    (hu : (∫ z, u z ∂Measure.pi (fun _ : Fin k => ν)) = 0) :
    (∫ z, cross u z ∂Measure.pi (fun _ : Fin (k+k) => ν)) = 0 := by
  classical
  let P := Measure.pi (fun _ : Fin (k+k) => ν)
  let e : Fin k → Fin (k+k) := Fin.castAdd k
  let e' : Fin k → Fin (k+k) := Fin.natAdd k
  let A := Finset.univ.image e
  let B := Finset.univ.image e'
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro l hl hl'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨j,_,h⟩ := Finset.mem_image.mp hl'
    have h' := congrArg Fin.val h
    simp only [e, e', Fin.val_natAdd, Fin.val_castAdd] at h'
    omega
  have hind : iIndepFun (fun (i : Fin (k+k)) (Z : Config d (k+k)) => Z i) P :=
    iIndepFun_pi (μ := fun _ : Fin (k+k) => ν) (X := fun _ x => x)
      (fun _ => measurable_id.aemeasurable)
  let v : (A → Phase d) → ℝ := fun z => u (fun i => z ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
  let w : (B → Phase d) → ℝ := fun z => u (fun i => z ⟨e' i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
  have hv : Measurable v := u.continuous.measurable.comp (by fun_prop)
  have hw : Measurable w := u.continuous.measurable.comp (by fun_prop)
  have hI : IndepFun (fun z : Config d (k+k) => u (z ∘ e)) (fun z => u (z ∘ e')) P :=
    (hind.indepFun_finset A B hd (fun i => measurable_pi_apply i)).comp hv hw
  have hem : Measurable (fun z : Config d (k+k) => z ∘ e) := by fun_prop
  have hem' : Measurable (fun z : Config d (k+k) => z ∘ e') := by fun_prop
  change (∫ z, u (z ∘ e) * u (z ∘ e') ∂P) = 0
  rw [hI.integral_fun_mul_eq_mul_integral (u.continuous.measurable.comp hem).aestronglyMeasurable
      (u.continuous.measurable.comp hem').aestronglyMeasurable,
    ← integral_map hem.aemeasurable u.continuous.measurable.aestronglyMeasurable]
  unfold P e
  rw [pi_map_comp_injective ν (Fin.castAdd_injective k k), hu, zero_mul]

end KineticRiesz.Impl.LaneC.Chaos
