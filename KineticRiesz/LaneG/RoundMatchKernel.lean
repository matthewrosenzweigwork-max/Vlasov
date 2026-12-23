module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# th:round, node TR6a: the matching cycle bound, kernel form (source l.7243-7250)

For a measurable symmetric kernel `k ≥ 0` on `(α, P)` with the marginal (Schur) bound
`∫ k(x,y) dP(y) ≤ m`, the iterated kernels `kpow n` (kernel of `T^{n+1}`) are symmetric and satisfy
`∫∫ kpow n (x,z) kpow n (z,x) = ∫∫ (kpow n)² ≤ m^{2n} ∫∫ k²`: the source's
`‖T^j‖²_HS ≤ ‖T‖^{2j-2} M` with `‖T‖ ≤ m` the bound the source derives from the marginal bound
(l.7239-7242) and `‖T‖²_HS = ∫∫ k² ≤ M`. Pointwise weighted Cauchy-Schwarz and Tonelli.
The expansion of a closed `2j`-cycle under `P^{⊗2j}` into the two-path integral is part of TR6c.
Consumer: TR6c. Unconditional.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Round

open MeasureTheory Function
open scoped ENNReal

section Matching

variable {α : Type*} [MeasurableSpace α]

/-- Weighted Cauchy-Schwarz: `(∫ w F)² ≤ (∫ w) (∫ w F²)`. -/
theorem sq_lintegral_mul_le (ν : Measure α) {w F : α → ℝ≥0∞} (hw : AEMeasurable w ν)
    (hF : AEMeasurable F ν) :
    (∫⁻ y, w y * F y ∂ν) ^ 2 ≤ (∫⁻ y, w y ∂ν) * ∫⁻ y, w y * F y ^ 2 ∂ν := by
  have h := ENNReal.lintegral_mul_norm_pow_le hw (hw.mul (hF.pow_const 2))
    (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have e : ∀ y, w y ^ (1 / 2 : ℝ) * (w y * F y ^ 2) ^ (1 / 2 : ℝ) = w y * F y := by
    intro y
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc,
      ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num), ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul]
    norm_num
  simp only [Pi.mul_apply, e] at h
  have e2 : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
    intro a
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  calc (∫⁻ y, w y * F y ∂ν) ^ 2
      ≤ ((∫⁻ y, w y ∂ν) ^ (1 / 2 : ℝ) * (∫⁻ y, w y * F y ^ 2 ∂ν) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = (∫⁻ y, w y ∂ν) * ∫⁻ y, w y * F y ^ 2 ∂ν := by rw [mul_pow, e2, e2]

variable (P : Measure α) (k : α → α → ℝ≥0∞)

/-- Iterated kernel: `kpow 0 = k`, `kpow (n+1) x z = ∫ k(x,y) kpow n (y,z) dP(y)`
(the kernel of `T^{n+1}`). -/
@[expose] def kpow : ℕ → α → α → ℝ≥0∞
  | 0 => k
  | n + 1 => fun x z => ∫⁻ y, k x y * kpow n y z ∂P

theorem kpow_succ (n : ℕ) (x z : α) :
    kpow P k (n + 1) x z = ∫⁻ y, k x y * kpow P k n y z ∂P := rfl

variable [SFinite P]

theorem measurable_kpow (hk : Measurable (uncurry k)) :
    ∀ n, Measurable (uncurry (kpow P k n))
  | 0 => hk
  | n + 1 => by
    have ih := measurable_kpow hk n
    have h1 : Measurable fun q : (α × α) × α => k q.1.1 q.2 :=
      hk.comp (measurable_fst.fst.prodMk measurable_snd)
    have h2 : Measurable fun q : (α × α) × α => kpow P k n q.2 q.1.2 :=
      ih.comp (measurable_snd.prodMk measurable_fst.snd)
    exact (h1.mul h2).lintegral_prod_right'

/-- Right-composition form: `kpow (n+1) x z = ∫ kpow n (x,y) k(y,z) dP(y)`. -/
theorem kpow_succ_right (hk : Measurable (uncurry k)) :
    ∀ (n : ℕ) (x z : α), kpow P k (n + 1) x z = ∫⁻ y, kpow P k n x y * k y z ∂P
  | 0, x, z => rfl
  | n + 1, x, z => by
    have hK := measurable_kpow P k hk n
    have hm : Measurable (uncurry fun y w => k x y * (kpow P k n y w * k w z)) :=
      ((hk.comp measurable_prodMk_left).comp measurable_fst).mul
        (hK.mul ((hk.comp measurable_prodMk_right).comp measurable_snd))
    calc kpow P k (n + 1 + 1) x z = ∫⁻ y, k x y * kpow P k (n + 1) y z ∂P := rfl
      _ = ∫⁻ y, ∫⁻ w, k x y * (kpow P k n y w * k w z) ∂P ∂P := by
          refine lintegral_congr fun y => ?_
          rw [kpow_succ_right hk n y z, lintegral_const_mul]
          exact (hK.comp measurable_prodMk_left).mul (hk.comp measurable_prodMk_right)
      _ = ∫⁻ w, ∫⁻ y, k x y * (kpow P k n y w * k w z) ∂P ∂P :=
          lintegral_lintegral_swap hm.aemeasurable
      _ = ∫⁻ w, kpow P k (n + 1) x w * k w z ∂P := by
          refine lintegral_congr fun w => ?_
          rw [kpow_succ, ← lintegral_mul_const]
          · exact lintegral_congr fun y => by ring
          · exact (hk.comp measurable_prodMk_left).mul (hK.comp measurable_prodMk_right)

/-- The iterated kernel of a symmetric kernel is symmetric. -/
theorem kpow_symm (hk : Measurable (uncurry k)) (hsym : ∀ x y, k x y = k y x) :
    ∀ (n : ℕ) (x z : α), kpow P k n x z = kpow P k n z x
  | 0, x, z => hsym x z
  | n + 1, x, z => by
    rw [kpow_succ, kpow_succ_right P k hk n z x]
    exact lintegral_congr fun y => by rw [hsym x y, kpow_symm hk hsym n y z, mul_comm]

/-- `‖T^{n+1}‖²_HS` as a closed two-path integral: `∫∫ K_n(x,z) K_n(z,x) = ∫∫ K_n(x,z)²`. -/
theorem lintegral_kpow_mul_kpow_swap (hk : Measurable (uncurry k)) (hsym : ∀ x y, k x y = k y x)
    (n : ℕ) :
    ∫⁻ x, ∫⁻ z, kpow P k n x z * kpow P k n z x ∂P ∂P = ∫⁻ x, ∫⁻ z, kpow P k n x z ^ 2 ∂P ∂P :=
  lintegral_congr fun x => lintegral_congr fun z => by rw [kpow_symm P k hk hsym n z x, sq]

/-- One step of TR6a: `‖K_{n+1}‖₂² ≤ m² ‖K_n‖₂²` under the Schur (marginal) bound
`∫ k(x,y) dP(y) ≤ m` and symmetry of `k`. -/
theorem lintegral_kpow_succ_sq_le (hk : Measurable (uncurry k)) (hsym : ∀ x y, k x y = k y x)
    {m : ℝ≥0∞} (hm : ∀ x, ∫⁻ y, k x y ∂P ≤ m) (n : ℕ) :
    ∫⁻ x, ∫⁻ z, kpow P k (n + 1) x z ^ 2 ∂P ∂P ≤
      m ^ 2 * ∫⁻ x, ∫⁻ z, kpow P k n x z ^ 2 ∂P ∂P := by
  have hK := measurable_kpow P k hk n
  have hkx : ∀ x, Measurable (k x) := fun x => hk.comp measurable_prodMk_left
  have hKz : ∀ z, Measurable fun y => kpow P k n y z := fun z => hK.comp measurable_prodMk_right
  -- pointwise Cauchy-Schwarz
  have hpt : ∀ x z, kpow P k (n + 1) x z ^ 2 ≤ m * ∫⁻ y, k x y * kpow P k n y z ^ 2 ∂P := by
    intro x z
    rw [kpow_succ]
    exact (sq_lintegral_mul_le P (hkx x).aemeasurable (hKz z).aemeasurable).trans
      (by gcongr; exact hm x)
  have hS : ∀ y, Measurable fun z => kpow P k n y z ^ 2 :=
    fun y => (hK.comp measurable_prodMk_left).pow_const 2
  have hIn : Measurable fun y => ∫⁻ z, kpow P k n y z ^ 2 ∂P :=
    (hK.pow_const 2).lintegral_prod_right'
  have hpair : ∀ x, Measurable (uncurry fun z y => k x y * kpow P k n y z ^ 2) := fun x =>
    ((hkx x).comp measurable_snd).mul ((hK.comp (measurable_snd.prodMk measurable_fst)).pow_const 2)
  have hxy : Measurable (uncurry fun x y => k x y * ∫⁻ z, kpow P k n y z ^ 2 ∂P) :=
    hk.mul (hIn.comp measurable_snd)
  have hz : ∀ x, Measurable fun z => ∫⁻ y, k x y * kpow P k n y z ^ 2 ∂P :=
    fun x => (hpair x).lintegral_prod_right'
  have hx : Measurable fun x => ∫⁻ y, k x y * ∫⁻ z, kpow P k n y z ^ 2 ∂P ∂P :=
    hxy.lintegral_prod_right'
  calc ∫⁻ x, ∫⁻ z, kpow P k (n + 1) x z ^ 2 ∂P ∂P
      ≤ ∫⁻ x, ∫⁻ z, m * ∫⁻ y, k x y * kpow P k n y z ^ 2 ∂P ∂P ∂P :=
        lintegral_mono fun x => lintegral_mono fun z => hpt x z
    _ = ∫⁻ x, m * ∫⁻ y, ∫⁻ z, k x y * kpow P k n y z ^ 2 ∂P ∂P ∂P := by
        refine lintegral_congr fun x => ?_
        rw [lintegral_const_mul m (hz x),
          lintegral_lintegral_swap (hpair x).aemeasurable]
    _ = ∫⁻ x, m * ∫⁻ y, k x y * ∫⁻ z, kpow P k n y z ^ 2 ∂P ∂P ∂P := by
        refine lintegral_congr fun x => ?_
        congr 1
        exact lintegral_congr fun y => lintegral_const_mul (k x y) (hS y)
    _ = m * ∫⁻ x, ∫⁻ y, k x y * ∫⁻ z, kpow P k n y z ^ 2 ∂P ∂P ∂P :=
        lintegral_const_mul m hx
    _ = m * ∫⁻ y, (∫⁻ x, k x y ∂P) * ∫⁻ z, kpow P k n y z ^ 2 ∂P ∂P := by
        rw [lintegral_lintegral_swap hxy.aemeasurable]
        congr 1
        refine lintegral_congr fun y => ?_
        exact lintegral_mul_const _ (hk.comp measurable_prodMk_right)
    _ ≤ m * ∫⁻ y, m * ∫⁻ z, kpow P k n y z ^ 2 ∂P ∂P := by
        gcongr with y
        rw [show (fun x => k x y) = k y from funext fun x => hsym x y]
        exact hm y
    _ = m ^ 2 * ∫⁻ x, ∫⁻ z, kpow P k n x z ^ 2 ∂P ∂P := by
        rw [lintegral_const_mul m hIn, pow_two, mul_assoc]

/-- TR6a (l.7243-7250, kernel form): `‖K_{n}‖₂² ≤ m^{2n} ‖k‖₂²`, where `K_n` is the kernel of
`T^{n+1}`. With `m = (1+o(1))` (the marginal bound) and `‖k‖₂² = ‖T‖²_HS ≤ M`, this is the source's
`‖T^j‖²_HS ≤ ‖T‖^{2j-2} M` with `‖T‖` replaced by its Schur bound `m`. -/
theorem lintegral_kpow_sq_le (hk : Measurable (uncurry k)) (hsym : ∀ x y, k x y = k y x)
    {m : ℝ≥0∞} (hm : ∀ x, ∫⁻ y, k x y ∂P ≤ m) :
    ∀ n : ℕ, ∫⁻ x, ∫⁻ z, kpow P k n x z ^ 2 ∂P ∂P ≤ m ^ (2 * n) * ∫⁻ x, ∫⁻ z, k x z ^ 2 ∂P ∂P
  | 0 => by simp [kpow]
  | n + 1 => by
    refine (lintegral_kpow_succ_sq_le P k hk hsym hm n).trans ?_
    calc m ^ 2 * ∫⁻ x, ∫⁻ z, kpow P k n x z ^ 2 ∂P ∂P
        ≤ m ^ 2 * (m ^ (2 * n) * ∫⁻ x, ∫⁻ z, k x z ^ 2 ∂P ∂P) := by
          gcongr; exact lintegral_kpow_sq_le hk hsym hm n
      _ = m ^ (2 * (n + 1)) * ∫⁻ x, ∫⁻ z, k x z ^ 2 ∂P ∂P := by ring

end Matching

end KineticRiesz.Impl.LaneG.Round
