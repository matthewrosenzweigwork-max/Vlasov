module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# th:class TC-17b layer 1 (author A): aliasing on the torus and the lattice sum in closed form

- `hasSum_geomZ`: `∑_{j ∈ ℤ} r^{|j|} = 1 + 2r/(1-r)` for `0 ≤ r < 1`;
- `sum_pow_l1_le`, `sum_pow_l1_ne_zero_le`: finite sums of `r^{|h|₁}` over `ℤ^q` are `≤ Z^q`, and `≤ Z^q - 1` off `h = 0`,
  with `Z = 1 + 2r/(1-r)` (this is the closed form `(1 + 2e^{-x}/(1-e^{-x}))^q - 1` of l.3955-3966);
- `hasSum_alias`: for a continuous `g` on `UnitAddTorus q` with summable Fourier coefficients,
  `m^{-q} ∑_{α ∈ (ℤ/m)^q} g(α/m) = ∑_{h} ĝ(m h)` (discrete orthogonality of characters).
-/

set_option autoImplicit false

@[expose] public section

open Complex

namespace KineticRiesz.Impl.LaneA.ThClassAlias

theorem hasSum_geomZ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun j : ℤ => r ^ j.natAbs) (1 + 2 * r / (1 - r)) := by
  have e1 : (fun n : ℕ => r ^ ((n : ℤ).natAbs)) = fun n : ℕ => r ^ n := by
    funext n; congr 1
  have h1 : HasSum (fun n : ℕ => r ^ ((n : ℤ).natAbs)) (1 - r)⁻¹ := by
    rw [e1]; exact hasSum_geometric_of_lt_one hr0 hr1
  have e2 : (fun n : ℕ => r ^ ((-((n : ℤ) + 1)).natAbs)) = fun n : ℕ => r * r ^ n := by
    funext n
    rw [show (-((n : ℤ) + 1)).natAbs = n + 1 by omega, pow_succ, mul_comm]
  have h2 : HasSum (fun n : ℕ => r ^ ((-((n : ℤ) + 1)).natAbs)) (r * (1 - r)⁻¹) := by
    rw [e2]; exact (hasSum_geometric_of_lt_one hr0 hr1).mul_left r
  have h3 := HasSum.of_nat_of_neg_add_one (f := fun j : ℤ => r ^ j.natAbs) h1 h2
  have e : (1 - r)⁻¹ + r * (1 - r)⁻¹ = 1 + 2 * r / (1 - r) := by
    have : (1 - r) ≠ 0 := by linarith
    field_simp; ring
  rwa [e] at h3

theorem sum_pow_l1_le {q : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (S : Finset (Fin q → ℤ)) :
    ∑ h ∈ S, r ^ (∑ l, (h l).natAbs) ≤ (1 + 2 * r / (1 - r)) ^ q := by
  classical
  set T : Finset ℤ := S.biUnion fun h => Finset.univ.image h with hT
  have hsub : S ⊆ Fintype.piFinset fun _ : Fin q => T := by
    intro h hh
    rw [Fintype.mem_piFinset]
    intro l
    exact Finset.mem_biUnion.2 ⟨h, hh, Finset.mem_image_of_mem h (Finset.mem_univ l)⟩
  have hZ := hasSum_geomZ hr0 hr1
  have hT1 : ∑ j ∈ T, r ^ j.natAbs ≤ 1 + 2 * r / (1 - r) :=
    hZ.summable.sum_le_tsum T (fun j _ => pow_nonneg hr0 _) |>.trans_eq hZ.tsum_eq
  calc ∑ h ∈ S, r ^ (∑ l, (h l).natAbs) ≤ ∑ h ∈ Fintype.piFinset (fun _ : Fin q => T), r ^ (∑ l, (h l).natAbs) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun h _ _ => pow_nonneg hr0 _
    _ = ∏ _l : Fin q, ∑ j ∈ T, r ^ j.natAbs := by
        rw [Finset.prod_univ_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.prod_pow_eq_pow_sum]
    _ = (∑ j ∈ T, r ^ j.natAbs) ^ q := by simp
    _ ≤ (1 + 2 * r / (1 - r)) ^ q :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => pow_nonneg hr0 _) hT1 q

theorem sum_pow_l1_ne_zero_le {q : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (S : Finset (Fin q → ℤ)) :
    ∑ h ∈ S, (if h = 0 then 0 else r ^ (∑ l, (h l).natAbs)) ≤ (1 + 2 * r / (1 - r)) ^ q - 1 := by
  classical
  have h1 := sum_pow_l1_le (q := q) hr0 hr1 (insert 0 (S.erase 0))
  rw [Finset.sum_insert (Finset.notMem_erase 0 S)] at h1
  simp only [Pi.zero_apply, Int.natAbs_zero, Finset.sum_const_zero, pow_zero] at h1
  have h2 : ∑ h ∈ S, (if h = 0 then 0 else r ^ (∑ l, (h l).natAbs)) =
      ∑ h ∈ S.erase 0, r ^ (∑ l, (h l).natAbs) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.filter_ne']
  rw [h2]; linarith

/-- The one-dimensional character sum `∑_{a<m} e^{2πi n a/m}`. -/
theorem sum_fourier_grid (m : ℕ) (hm : 0 < m) (n : ℤ) :
    ∑ a : Fin m, fourier n (((a : ℝ) / m : ℝ) : AddCircle (1 : ℝ)) = if (m : ℤ) ∣ n then (m : ℂ) else 0 := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  set ω : ℂ := Complex.exp (2 * Real.pi * I * n / m) with hω
  have hterm : ∀ a : Fin m, fourier n (((a : ℝ) / m : ℝ) : AddCircle (1 : ℝ)) = ω ^ (a : ℕ) := by
    intro a
    rw [fourier_coe_apply, hω, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  simp only [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun a => ω ^ a)]
  have hωm : ω ^ m = 1 := by
    rw [hω, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨n, by field_simp⟩
  split_ifs with hd
  · obtain ⟨j, rfl⟩ := hd
    have : ω = 1 := by
      rw [hω, Complex.exp_eq_one_iff]
      exact ⟨j, by push_cast; field_simp⟩
    simp [this]
  · have hne : ω ≠ 1 := by
      intro h1
      rw [hω, Complex.exp_eq_one_iff] at h1
      obtain ⟨j, hj⟩ := h1
      apply hd
      refine ⟨j, ?_⟩
      have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, I_ne_zero]
      have : (n : ℂ) = m * j := by
        field_simp at hj
        linear_combination hj
      exact_mod_cast this
    rw [geom_sum_eq hne, hωm, sub_self, zero_div]

/-- The grid point `α/m` of the torus. -/
noncomputable def gridPt {q : ℕ} (m : ℕ) (α : Fin q → Fin m) : UnitAddTorus (Fin q) :=
  fun l => (((α l : ℝ) / m : ℝ) : AddCircle (1 : ℝ))

theorem sum_mFourier_grid {q : ℕ} (m : ℕ) (hm : 0 < m) (k : Fin q → ℤ) :
    ∑ α : Fin q → Fin m, UnitAddTorus.mFourier k (gridPt m α) =
      if ∀ l, (m : ℤ) ∣ k l then (m : ℂ) ^ q else 0 := by
  classical
  have : ∑ α : Fin q → Fin m, UnitAddTorus.mFourier k (gridPt m α) =
      ∏ l : Fin q, ∑ a : Fin m, fourier (k l) (((a : ℝ) / m : ℝ) : AddCircle (1 : ℝ)) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    rfl
  rw [this]
  simp only [sum_fourier_grid m hm]
  split_ifs with h
  · simp [h]
  · simp only [not_forall] at h
    obtain ⟨l, hl⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl])

/-- Aliasing: `m^{-q} ∑_{α} g(α/m) = ∑_h ĝ(m h)`. -/
theorem hasSum_alias {q : ℕ} (g : C(UnitAddTorus (Fin q), ℂ))
    (hg : Summable (UnitAddTorus.mFourierCoeff g)) (m : ℕ) (hm : 0 < m) :
    HasSum (fun h : Fin q → ℤ => UnitAddTorus.mFourierCoeff g ((m : ℤ) • h))
      (((m : ℂ) ^ q)⁻¹ * ∑ α : Fin q → Fin m, g (gridPt m α)) := by
  classical
  have hmq : ((m : ℂ) ^ q) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hm.ne')
  have h1 : HasSum (fun k : Fin q → ℤ => ∑ α : Fin q → Fin m,
      UnitAddTorus.mFourierCoeff g k • UnitAddTorus.mFourier k (gridPt m α))
      (∑ α : Fin q → Fin m, g (gridPt m α)) :=
    hasSum_sum fun α _ => UnitAddTorus.hasSum_mFourier_series_apply_of_summable hg (gridPt m α)
  have h2 : (fun k : Fin q → ℤ => ∑ α : Fin q → Fin m,
      UnitAddTorus.mFourierCoeff g k • UnitAddTorus.mFourier k (gridPt m α)) =
      fun k => UnitAddTorus.mFourierCoeff g k * if ∀ l, (m : ℤ) ∣ k l then (m : ℂ) ^ q else 0 := by
    funext k
    rw [← sum_mFourier_grid m hm k, Finset.mul_sum]
    rfl
  rw [h2] at h1
  have hinj : Function.Injective fun h : Fin q → ℤ => (m : ℤ) • h := by
    intro a b hab
    funext l
    have := congrFun hab l
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ (by exact_mod_cast hm.ne') this
  have hsupp : ∀ k ∉ Set.range fun h : Fin q → ℤ => (m : ℤ) • h,
      (UnitAddTorus.mFourierCoeff g k * if ∀ l, (m : ℤ) ∣ k l then (m : ℂ) ^ q else 0) = 0 := by
    intro k hk
    split_ifs with hd
    · exfalso
      apply hk
      exact ⟨fun l => (hd l).choose, funext fun l => by
        simp only [Pi.smul_apply, smul_eq_mul]; exact ((hd l).choose_spec).symm⟩
    · rw [mul_zero]
  have h3 := (hinj.hasSum_iff hsupp).2 h1
  have h4 : HasSum (fun h : Fin q → ℤ => UnitAddTorus.mFourierCoeff g ((m : ℤ) • h) * (m : ℂ) ^ q)
      (∑ α : Fin q → Fin m, g (gridPt m α)) := by
    convert h3 using 1
    funext h
    simp only [Function.comp_apply]
    split_ifs with hd
    · rfl
    · exact absurd (fun l => ⟨h l, by simp⟩) hd
  have h5 := h4.mul_right ((m : ℂ) ^ q)⁻¹
  simp only [mul_inv_cancel_right₀ hmq] at h5
  convert h5 using 1
  ring

end KineticRiesz.Impl.LaneA.ThClassAlias
