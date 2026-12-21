module

public import KineticRiesz.Impl.LaneV.FlowV6
public import KineticRiesz.Impl.LaneV.FlowE2Lin
public import KineticRiesz.Impl.LaneV.FlowBarrierLin
public import KineticRiesz.Impl.LaneVA.FlowCDV5a
public import KineticRiesz.Impl.LaneVA.FlowCDV5b
public import KineticRiesz.Impl.LaneG.FailFiv5LowerE1
public import KineticRiesz.Impl.LaneG.FailFiv5VarExport

/-!
# [FLOW-CD] v2 node V8a-c: polynomial diagonal second variation of the exact chart motion on `fiv5SEc` (lane V)

`V8acP` of FLOWCD_D_SPLIT_v2 (2613c191), proved for every `d` (`v8ac_holds`). The source argument (l.6573-6581, E2):
the exact second variation `χ` and the isolated one `ω` start equal (V5a/V5b at `t = 0`) and solve their variational
equations (V5a, V5b). V7 (`var2_bound_lin`, time-linear pericentre bound), with V7b (`barrier_lin`) for `c₁`, bounds
`χ − ω` once the first variations satisfy E1 (`e1_twosided_gen`); V6-c supplies eq:logcrude for `ζ`, `ω` and their
row bounds. Both time directions: the second-order variational equations are reversible (`src2_revC`,
`src2Int_revC`), giving `e2_twosided_gen`. The motion data are those of `chart_e1` (lem:perturb P3 per pair via
`pairs_log_pkg`, `r = B`), with the `6B` separation of `fiv5SE`. By homogeneity it suffices to take `‖ν‖ = 1`
(`fderiv2_smul`); every constant is then a fixed multiple of a power of `N = 2n`, and `b = 85`. Author V.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneV.FlowCDSplit

open Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG
open KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Impl.LaneG.Perturb KineticRiesz.Impl.LaneV
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneVA

variable {d : ℕ}

/-- The exact second-order source is reversible. -/
theorem src2_revC {m n : ℕ} (lam : ℝ) (X U : Config d (m * n)) :
    src2 lam (revC X) (revC U) = revC (-(src2 lam X U)) := by
  funext j
  refine Prod.ext ?_ ?_ <;> simp [src2, revC]

/-- The isolated second-order source is reversible. -/
theorem src2Int_revC {m n : ℕ} (lam : ℝ) (X U : Config d (m * n)) :
    src2Int lam (revC X) (revC U) = revC (-(src2Int lam X U)) := by
  funext j
  refine Prod.ext ?_ ?_ <;> simp [src2Int, revC]

theorem revC_neg_add {N : ℕ} (A B : Config d N) : revC (-(A + B)) = revC (-A) + revC (-B) := by
  funext j
  refine Prod.ext ?_ ?_ <;> simp [revC] <;> abel

/-- Reversal of the exact second variational equation. -/
theorem hasDerivWithinAt_rev_var2 {m n : ℕ} (lam : ℝ) {h : ℝ} {x ξ χ : ℝ → Config d (m * n)}
    (hxNC : ∀ t ∈ Icc (-h) h, NoCollision (x t))
    (hχ : ∀ t ∈ Icc (-h) h, HasDerivWithinAt χ
      (fderiv ℝ (odeField 0 lam) (x t) (χ t) + src2 lam (x t) (ξ t)) (Icc (-h) h) t) :
    ∀ t ∈ Icc 0 h, HasDerivWithinAt (fun t => revC (χ (-t)))
      (fderiv ℝ (odeField 0 lam) (revC (x (-t))) (revC (χ (-t))) + src2 lam (revC (x (-t))) (revC (ξ (-t))))
      (Icc 0 h) t := by
  intro t ht
  have hmaps : MapsTo (fun t : ℝ => -t) (Icc 0 h) (Icc (-h) h) :=
    fun u hu => ⟨by simp only; linarith [hu.1, hu.2], by simp only; linarith [hu.1, hu.2]⟩
  have hmt : -t ∈ Icc (-h) h := hmaps ht
  have hneg : HasDerivWithinAt (fun t : ℝ => -t) (-1) (Icc 0 h) t := (hasDerivAt_neg t).hasDerivWithinAt
  have h1 := (hχ (-t) hmt).scomp t hneg hmaps
  have h2 := (revCLM d (m * n)).hasFDerivAt.comp_hasDerivWithinAt t h1
  rw [fderiv_odeField_revC lam (hxNC (-t) hmt), src2_revC, ← revC_neg_add]
  rw [revCLM_apply, neg_one_smul] at h2
  exact h2

/-- Reversal of the isolated second variational equation. -/
theorem hasDerivWithinAt_rev_ivar2 {m n : ℕ} (lam : ℝ) {h : ℝ} {g ζ ω : ℝ → Config d (m * n)}
    (hgNC : ∀ t ∈ Icc (-h) h, IntNoColl (g t))
    (hω : ∀ t ∈ Icc (-h) h, HasDerivWithinAt ω
      (fderiv ℝ (intField 0 lam) (g t) (ω t) + src2Int lam (g t) (ζ t)) (Icc (-h) h) t) :
    ∀ t ∈ Icc 0 h, HasDerivWithinAt (fun t => revC (ω (-t)))
      (fderiv ℝ (intField 0 lam) (revC (g (-t))) (revC (ω (-t))) + src2Int lam (revC (g (-t))) (revC (ζ (-t))))
      (Icc 0 h) t := by
  intro t ht
  have hmaps : MapsTo (fun t : ℝ => -t) (Icc 0 h) (Icc (-h) h) :=
    fun u hu => ⟨by simp only; linarith [hu.1, hu.2], by simp only; linarith [hu.1, hu.2]⟩
  have hmt : -t ∈ Icc (-h) h := hmaps ht
  have hneg : HasDerivWithinAt (fun t : ℝ => -t) (-1) (Icc 0 h) t := (hasDerivAt_neg t).hasDerivWithinAt
  have h1 := (hω (-t) hmt).scomp t hneg hmaps
  have h2 := (revCLM d (m * n)).hasFDerivAt.comp_hasDerivWithinAt t h1
  rw [fderiv_intField_revC lam (hgNC (-t) hmt), src2Int_revC, ← revC_neg_add]
  rw [revCLM_apply, neg_one_smul] at h2
  exact h2

/-- **Two-sided E2** (`var2_bound_lin` forward on `[0, h]`, reversed on `[-h, 0]`) for pairs (`m = 2`). -/
theorem e2_twosided_gen :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {n : ℕ} {lam h a c Nn r Z₂ K ρmin E Ξ c₁ : ℝ}, 0 < lam → 0 ≤ a → 0 ≤ c → 0 < r →
      0 ≤ Z₂ → 0 ≤ K → 0 ≤ E → 0 < c₁ → ∀ {τ₀ : Fin n → ℝ}, (∀ i, 0 < τ₀ i) → 0 < ρmin →
      ∀ {x g ξ ζ χ ω : ℝ → Config d (2 * n)}, χ 0 = ω 0 →
      (∀ t ∈ Icc (-h) h, NoCollision (x t)) → (∀ t ∈ Icc (-h) h, IntNoColl (g t)) →
      (∀ t ∈ Icc (-h) h, HasDerivWithinAt χ
        (fderiv ℝ (odeField 0 lam) (x t) (χ t) + src2 lam (x t) (ξ t)) (Icc (-h) h) t) →
      (∀ t ∈ Icc (-h) h, HasDerivWithinAt ω
        (fderiv ℝ (intField 0 lam) (g t) (ω t) + src2Int lam (g t) (ζ t)) (Icc (-h) h) t) →
      ∀ {ρ : Fin n → ℝ → ℝ}, (∀ i, ∀ t ∈ Icc (-h) h, ρmin ≤ ρ i t) →
      (∀ i, ∀ t ∈ Icc (-h) h, c₁ * |t| ≤ ρ i t) →
      (∀ t ∈ Icc (-h) h, ∀ j j', j' ≠ j → grpOf j' = grpOf j → ρ (grpOf j) t ≤ ‖(g t j).1 - (g t j').1‖) →
      (∀ t ∈ Icc (-h) h, ∀ j, ‖(x t j).1 - (g t j).1‖ ≤ a * t ^ 2) →
      (∀ i, ∀ t ∈ Icc (-h) h, 4 * (a * t ^ 2) ≤ ρ i t) →
      (∀ i, ∀ t ∈ Icc (-h) h, t ^ 2 * Mint 0 lam 2 (2 * n) (ρ i t) ≤
        1 / 4 + K * t ^ 2 * τ₀ i ^ 2 / (τ₀ i ^ 2 + t ^ 2) ^ 2) →
      6 * lam * (r ^ 2)⁻¹ * h ^ 2 * Real.exp (K / 2) ≤ 1 / 4 →
      (∀ t ∈ Icc (-h) h, ∀ j j', j' ≠ j → grpOf j' = grpOf j →
        ‖(ζ t j).1 - (ζ t j').1‖ ≤ c * Nn ^ 2 * ‖(g t j).1 - (g t j').1‖) →
      (∀ t ∈ Icc (-h) h, ∀ j j', j' ≠ j → grpOf j' = grpOf j →
        ‖(ω t j).1 - (ω t j').1‖ ≤ c * Nn ^ 2 * ‖(g t j).1 - (g t j').1‖) →
      (∀ t ∈ Icc (-h) h, ∀ j j', grpOf j' ≠ grpOf j → r ≤ ‖(x t j).1 - (x t j').1‖) →
      (∀ t ∈ Icc (-h) h, ∀ k, ‖(ω t k).1‖ ≤ Z₂) →
      (∀ t ∈ Icc (-h) h, ∀ j, ‖(ξ t j).1 - (ζ t j).1‖ ≤ E * t ^ 2) →
      (∀ t ∈ Icc (-h) h, ∀ k, ‖(ξ t k).1‖ ≤ Ξ) →
      ∀ t ∈ Icc (-h) h, ∀ j,
        ‖(χ t j).1 - (ω t j).1‖ ≤
          2 * (C₀ * c * Nn ^ 2 * a * (1 + K) +
            C₀ * ((c ^ 2 * Nn ^ 4 * a + c * Nn ^ 2 * E + E ^ 2 * h / c₁) * (1 + K) +
              lam * (r ^ 3)⁻¹ * Ξ ^ 2) + 6 * lam * (r ^ 2)⁻¹ * Z₂) * Real.exp (K / 2) * t ^ 2 ∧
        ‖(χ t j).2 - (ω t j).2‖ ≤
          2 * (C₀ * c * Nn ^ 2 * a * (1 + K) +
            C₀ * ((c ^ 2 * Nn ^ 4 * a + c * Nn ^ 2 * E + E ^ 2 * h / c₁) * (1 + K) +
              lam * (r ^ 3)⁻¹ * Ξ ^ 2) + 6 * lam * (r ^ 2)⁻¹ * Z₂) * Real.exp (K / 2) * |t| := by
  obtain ⟨C₀, hC₀, hV⟩ := var2_bound_lin (d := d)
  refine ⟨C₀, hC₀, ?_⟩
  intro n lam h a c Nn r Z₂ K ρmin E Ξ c₁ hlam ha hc hr hZ₂ hK hE hc₁ τ₀ hτ₀ hρmin x g ξ ζ χ ω hχ0 hxNC hgNC
    hχ hω ρ hρ hc₁ρ hsg hxg hsm hMt hLT hcrζ hcrω hsep hωb hU hΞ t ht j
  have hpos : ∀ s ∈ Icc 0 h, s ∈ Icc (-h) h := fun s hs => ⟨by linarith [hs.1, hs.2], hs.2⟩
  have hneg : ∀ s ∈ Icc 0 h, -s ∈ Icc (-h) h := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1, hs.2]⟩
  by_cases h0 : 0 ≤ t
  · have hsub : Icc 0 h ⊆ Icc (-h) h := fun s hs => hpos s hs
    have hB := hV (m := 2) (T := h) hlam ha hc hr hZ₂ hK hE hc₁ hτ₀ hρmin hχ0 (fun s hs => hxNC s (hpos s hs))
      (fun s hs => hgNC s (hpos s hs)) (fun s hs => (hχ s (hpos s hs)).mono hsub)
      (fun s hs => (hω s (hpos s hs)).mono hsub)
      (fun i s hs => hρ i s (hpos s hs))
      (fun i s hs => by have := hc₁ρ i s (hpos s hs); rwa [abs_of_nonneg hs.1] at this)
      (fun s hs => hsg s (hpos s hs)) (fun s hs => hxg s (hpos s hs))
      (fun i s hs => hsm i s (hpos s hs)) (fun i s hs => hMt i s (hpos s hs)) hLT
      (fun s hs => hcrζ s (hpos s hs)) (fun s hs => hcrω s (hpos s hs)) (fun s hs => hsep s (hpos s hs))
      (fun s hs => hωb s (hpos s hs)) (fun s hs => hU s (hpos s hs)) (fun s hs => hΞ s (hpos s hs))
      t ⟨h0, ht.2⟩ j
    rw [abs_of_nonneg h0]
    exact hB
  · have hs : -t ∈ Icc 0 h := ⟨by linarith, by linarith [ht.1]⟩
    have hχ0' : (fun s => revC (χ (-s))) 0 = (fun s => revC (ω (-s))) 0 := by
      simp only [neg_zero, hχ0]
    have hB := hV (m := 2) (T := h) (x := fun s => revC (x (-s))) (g := fun s => revC (g (-s)))
      (ξ := fun s => revC (ξ (-s))) (ζ := fun s => revC (ζ (-s)))
      (χ := fun s => revC (χ (-s))) (ω := fun s => revC (ω (-s))) (ρ := fun i s => ρ i (-s))
      hlam ha hc hr hZ₂ hK hE hc₁ hτ₀ hρmin hχ0'
      (fun s hs => noCollision_revC (hxNC (-s) (hneg s hs)))
      (fun s hs => hgNC (-s) (hneg s hs))
      (hasDerivWithinAt_rev_var2 lam hxNC hχ) (hasDerivWithinAt_rev_ivar2 lam hgNC hω)
      (fun i s hs => hρ i (-s) (hneg s hs))
      (fun i s hs => by have := hc₁ρ i (-s) (hneg s hs); rwa [abs_neg, abs_of_nonneg hs.1] at this)
      (fun s hs => hsg (-s) (hneg s hs))
      (fun s hs j => by simpa only [neg_sq, revC] using hxg (-s) (hneg s hs) j)
      (fun i s hs => by simpa only [neg_sq] using hsm i (-s) (hneg s hs))
      (fun i s hs => by simpa only [neg_sq] using hMt i (-s) (hneg s hs)) hLT
      (fun s hs => by simpa only [revC] using hcrζ (-s) (hneg s hs))
      (fun s hs => by simpa only [revC] using hcrω (-s) (hneg s hs))
      (fun s hs => hsep (-s) (hneg s hs))
      (fun s hs => by simpa only [revC] using hωb (-s) (hneg s hs))
      (fun s hs j => by simpa only [neg_sq, revC] using hU (-s) (hneg s hs) j)
      (fun s hs => by simpa only [revC] using hΞ (-s) (hneg s hs)) (-t) hs j
    simp only [neg_neg, revC, neg_sq] at hB
    rw [abs_of_neg (lt_of_not_ge h0)]
    rw [show (χ t j).2 - (ω t j).2 = -(-(χ t j).2 - -(ω t j).2) by abel, norm_neg]
    exact hB

/-- Homogeneity of the diagonal second variation. -/
theorem fderiv2_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {z : E} (hf : ContDiffAt ℝ 2 f z) (s : ℝ) (u : E) :
    fderiv ℝ (fun z' => fderiv ℝ f z' (s • u)) z (s • u) = (s ^ 2) • fderiv ℝ (fun z' => fderiv ℝ f z' u) z u := by
  rw [fderiv2_eq_iter hf, fderiv2_eq_iter hf, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simp [sq, smul_smul]

/-- Monotonicity of the E2 constant in its inputs. -/
theorem big_le {C₀ c X a K lam Z₂ E Q Ξ i2 i3 eK a' E' Q' Ξ' i2' i3' Z₂' : ℝ} (hC₀ : 0 ≤ C₀) (hc : 0 ≤ c)
    (hK : 0 ≤ K) (hlam : 0 ≤ lam) (heK : 0 ≤ eK) (ha0 : 0 ≤ a) (hE0 : 0 ≤ E) (hQ0 : 0 ≤ Q) (hΞ0 : 0 ≤ Ξ)
    (hi20 : 0 ≤ i2) (hi30 : 0 ≤ i3) (hZ0 : 0 ≤ Z₂) (ha : a ≤ a') (hE : E ≤ E') (hQ : Q ≤ Q') (hΞ : Ξ ≤ Ξ')
    (hi2 : i2 ≤ i2') (hi3 : i3 ≤ i3') (hZ : Z₂ ≤ Z₂') :
    2 * (C₀ * c * X ^ 2 * a * (1 + K) + C₀ * ((c ^ 2 * X ^ 4 * a + c * X ^ 2 * E + Q) * (1 + K) +
      lam * i3 * Ξ ^ 2) + 6 * lam * i2 * Z₂) * eK ≤
    2 * (C₀ * c * X ^ 2 * a' * (1 + K) + C₀ * ((c ^ 2 * X ^ 4 * a' + c * X ^ 2 * E' + Q') * (1 + K) +
      lam * i3' * Ξ' ^ 2) + 6 * lam * i2' * Z₂') * eK := by
  have : 0 ≤ i3' := hi30.trans hi3
  have : 0 ≤ i2' := hi20.trans hi2
  have : 0 ≤ Ξ' := hΞ0.trans hΞ
  have : 0 ≤ E' := hE0.trans hE
  have : 0 ≤ a' := ha0.trans ha
  have : 0 ≤ Q' := hQ0.trans hQ
  gcongr

/-- `√y ≤ y + 1`. -/
theorem sqrt_le_add_one {y : ℝ} (hy : 0 ≤ y) : Real.sqrt y ≤ y + 1 :=
  Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩

theorem rpow20 (X : ℝ) : X ^ (20 : ℝ) = X ^ 20 := by
  rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem rpow85 (X : ℝ) : X ^ (85 : ℝ) = X ^ 85 := by
  rw [show (85 : ℝ) = ((85 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- `B⁻³ = N⁹ ≤ N⁴⁰`. -/
theorem sepB_inv_cube_le {N : ℕ} (hN : 1 ≤ N) : (sepB 3 N ^ 3)⁻¹ ≤ ((N : ℕ) : ℝ) ^ 40 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have e1 : (sepB 3 N)⁻¹ = (N : ℝ) ^ 3 := by
    unfold sepB
    rw [Real.rpow_neg hN0, inv_inv, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have e : (sepB 3 N ^ 3)⁻¹ = (N : ℝ) ^ 9 := by
    rw [← inv_pow, e1]; ring
  rw [e]
  exact pow_le_pow_right₀ hN1 (by norm_num)

theorem E_poly {C₁ c K lam eK a Cst i2 X : ℝ} (hC₁ : 0 ≤ C₁) (hc : 0 ≤ c) (hK : 0 ≤ K) (hlam : 0 ≤ lam)
    (heK : 0 ≤ eK) (ha : a = Cst * X ^ 20) (hi2 : i2 ≤ X ^ 20) (hX : 0 ≤ X) :
    2 * (C₁ * c * X ^ 2 * a * (1 + K) + 6 * lam * i2 * (c * X ^ 2)) * eK ≤
      2 * (C₁ * c * Cst * (1 + K) + 6 * lam * c) * eK * X ^ 22 := by
  rw [ha]
  calc 2 * (C₁ * c * X ^ 2 * (Cst * X ^ 20) * (1 + K) + 6 * lam * i2 * (c * X ^ 2)) * eK
      ≤ 2 * (C₁ * c * X ^ 2 * (Cst * X ^ 20) * (1 + K) + 6 * lam * X ^ 20 * (c * X ^ 2)) * eK := by gcongr
    _ = 2 * (C₁ * c * Cst * (1 + K) + 6 * lam * c) * eK * X ^ 22 := by ring

theorem cinv_le {lam K X : ℝ} (hlam : 0 < lam) (hK : 0 ≤ K) (hX1 : 1 ≤ X) :
    (Real.sqrt (lam / (X * (1 + K))))⁻¹ ≤ ((1 + K) / lam + 1) * X := by
  rw [← Real.sqrt_inv, inv_div]
  have h0 : 0 ≤ (1 + K) / lam := by positivity
  refine (sqrt_le_add_one (by positivity)).trans ?_
  have : X * (1 + K) / lam = (1 + K) / lam * X := by ring
  rw [this]
  nlinarith

theorem Q_poly {E Ec h c₁ Lc X : ℝ} (hE0 : 0 ≤ E) (hE : E ≤ Ec * X ^ 22) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hc₁ : 0 < c₁) (hci : c₁⁻¹ ≤ Lc * X) (hX : 0 ≤ X) : E ^ 2 * h / c₁ ≤ Ec ^ 2 * Lc * X ^ 45 := by
  rw [div_eq_mul_inv]
  have hE2 : E ^ 2 ≤ (Ec * X ^ 22) ^ 2 := pow_le_pow_left₀ hE0 hE 2
  have hci0 : 0 ≤ c₁⁻¹ := inv_nonneg.2 hc₁.le
  calc E ^ 2 * h * c₁⁻¹ ≤ (Ec * X ^ 22) ^ 2 * 1 * (Lc * X) := by gcongr
    _ = Ec ^ 2 * Lc * X ^ 45 := by ring

theorem Xi_poly {C6 E Ec X : ℝ} (hC6 : 0 ≤ C6) (hE : E ≤ Ec * X ^ 22) (hX1 : 1 ≤ X) :
    C6 * X ^ 2 + E ≤ (C6 + Ec) * X ^ 22 := by
  have h1 : X ^ 2 ≤ X ^ 22 := pow_le_pow_right₀ hX1 (by norm_num)
  have h2 := mul_le_mul_of_nonneg_left h1 hC6
  nlinarith

theorem big_poly {C₀ c X a K lam E Q Ξ i2 i3 eK Cst Ec Lc Z₂ : ℝ} (hC₀ : 0 ≤ C₀) (hc : 0 ≤ c)
    (hK : 0 ≤ K) (hlam : 0 ≤ lam) (heK : 0 ≤ eK) (ha0 : 0 ≤ a) (hE0 : 0 ≤ E) (hQ0 : 0 ≤ Q) (hΞ0 : 0 ≤ Ξ)
    (hi20 : 0 ≤ i2) (hi30 : 0 ≤ i3) (hZ0 : 0 ≤ Z₂) (ha : a ≤ Cst * X ^ 20) (hE : E ≤ Ec * X ^ 22)
    (hQ : Q ≤ Ec ^ 2 * Lc * X ^ 45) (hΞ : Ξ ≤ (c + Ec) * X ^ 22) (hi2 : i2 ≤ X ^ 20) (hi3 : i3 ≤ X ^ 40)
    (hX1 : 1 ≤ X) (hZ : Z₂ = c * X ^ 2) :
    2 * (C₀ * c * X ^ 2 * a * (1 + K) + C₀ * ((c ^ 2 * X ^ 4 * a + c * X ^ 2 * E + Q) * (1 + K) +
      lam * i3 * Ξ ^ 2) + 6 * lam * i2 * Z₂) * eK ≤
    2 * (C₀ * c * Cst * (1 + K) + C₀ * ((c ^ 2 * Cst + c * Ec + Ec ^ 2 * Lc) * (1 + K) +
      lam * (c + Ec) ^ 2) + 6 * lam * c) * eK * X ^ 84 := by
  refine (big_le hC₀ hc hK hlam heK ha0 hE0 hQ0 hΞ0 hi20 hi30 hZ0 ha hE hQ hΞ hi2 hi3 hZ.le).trans ?_
  have hX0 : 0 ≤ X := by linarith
  have hEc : 0 ≤ Ec := by
    have : 0 ≤ Ec * X ^ 22 := hE0.trans hE
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have hLc : 0 ≤ Ec ^ 2 * Lc := by
    have : 0 ≤ Ec ^ 2 * Lc * X ^ 45 := hQ0.trans hQ
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have hCst : 0 ≤ Cst := by
    have : 0 ≤ Cst * X ^ 20 := ha0.trans ha
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have p22 : X ^ 22 ≤ X ^ 84 := pow_le_pow_right₀ hX1 (by norm_num)
  have p24 : X ^ 24 ≤ X ^ 84 := pow_le_pow_right₀ hX1 (by norm_num)
  have p45 : X ^ 45 ≤ X ^ 84 := pow_le_pow_right₀ hX1 (by norm_num)
  calc 2 * (C₀ * c * X ^ 2 * (Cst * X ^ 20) * (1 + K) + C₀ * ((c ^ 2 * X ^ 4 * (Cst * X ^ 20) +
          c * X ^ 2 * (Ec * X ^ 22) + Ec ^ 2 * Lc * X ^ 45) * (1 + K) + lam * X ^ 40 * ((c + Ec) * X ^ 22) ^ 2) +
          6 * lam * X ^ 20 * (c * X ^ 2)) * eK
        = 2 * (C₀ * c * Cst * (1 + K) * X ^ 22 + C₀ * ((c ^ 2 * Cst * X ^ 24 + c * Ec * X ^ 24 +
          Ec ^ 2 * Lc * X ^ 45) * (1 + K) + lam * (c + Ec) ^ 2 * X ^ 84) + 6 * lam * c * X ^ 22) * eK := by ring
    _ ≤ 2 * (C₀ * c * Cst * (1 + K) * X ^ 84 + C₀ * ((c ^ 2 * Cst * X ^ 84 + c * Ec * X ^ 84 +
          Ec ^ 2 * Lc * X ^ 84) * (1 + K) + lam * (c + Ec) ^ 2 * X ^ 84) + 6 * lam * c * X ^ 84) * eK := by
        gcongr
    _ = 2 * (C₀ * c * Cst * (1 + K) + C₀ * ((c ^ 2 * Cst + c * Ec + Ec ^ 2 * Lc) * (1 + K) +
          lam * (c + Ec) ^ 2) + 6 * lam * c) * eK * X ^ 84 := by ring

theorem fin85 {C6 M X Big : ℝ} (hC6 : 0 ≤ C6) (hX1 : 1 ≤ X) (hBig : Big ≤ M * X ^ 84) (hXM : C6 + M ≤ X) :
    C6 * X ^ 2 + Big ≤ X ^ 85 := by
  have p2 : X ^ 2 ≤ X ^ 84 := pow_le_pow_right₀ hX1 (by norm_num)
  have h84 : 0 ≤ X ^ 84 := by positivity
  calc C6 * X ^ 2 + Big ≤ C6 * X ^ 84 + M * X ^ 84 := by gcongr
    _ = (C6 + M) * X ^ 84 := by ring
    _ ≤ X * X ^ 84 := by gcongr
    _ = X ^ 85 := by ring

/-- **[V8a-c]** (`V8acP` of FLOWCD_D_SPLIT_v2, verbatim body) polynomial diagonal second variation at `σh`. -/
theorem v8ac_holds (d : ℕ) :
  2 ≤ d → ∀ {lam : ℝ}, 0 < lam → ∀ {K' : Set (PairParam d)}, IsCompact K' → (∀ κ ∈ K', IsPairParamDomain 0 κ) →
  ∀ R : ℝ, ∃ b : ℝ, ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} (l : Fin n) (σ : ℝ), (σ = 1 ∨ σ = -1) →
    ∀ (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d), ∀ z ∈ fiv5SEc (k := k) l σ ρ pr K' R,
    ∀ ν : Fiv5In d k,
      ‖fderiv ℝ (fun z' => fderiv ℝ (chartPhi lam l σ ρ pr (σ * stepH 1000 (2 * n))) z' ν) z ν‖ ≤
        ((2 * n : ℕ) : ℝ) ^ b * ‖ν‖ ^ 2 := by
  intro hd lam hlam K' hK' hdom R
  obtain ⟨Cst, hCst, N₀, hM⟩ := chart_motion_E hd hlam hK' hdom R
  obtain ⟨C6, hC6, hev6⟩ := v6c_holds d hlam hK' hdom R
  obtain ⟨Kb, hKb, hP⟩ := Perturb.pairs_log_pkg (ρP := max R 1) (D := 3) hlam rfl hK' hdom
  obtain ⟨N₁, hN₁⟩ := hP Cst hCst
  set eK := Real.exp (Kb / 2) with heKdef
  have heK : 1 ≤ eK := Real.one_le_exp (by positivity)
  have heK0 : 0 ≤ eK := by positivity
  obtain ⟨N₄, hN₄⟩ := Perturb.eventually_le_of_tendsto_zero (tendsto_lipL_zero (d := d))
    (ε := 1 / (24 * lam * eK)) (by positivity)
  obtain ⟨N₅, hN₅⟩ := Perturb.eventually_le_of_tendsto_zero (tendsto_accelA_zero (d := d))
    (ε := 1 / Cst) (by positivity)
  obtain ⟨C₁, hC₁0, hE1⟩ := e1_twosided_gen (d := d)
  obtain ⟨C₂, hC₂0, hE2⟩ := e2_twosided_gen (d := d)
  set Ec := 2 * (C₁ * C6 * Cst * (1 + Kb) + 6 * lam * C6) * eK with hEcdef
  have hEc0 : 0 ≤ Ec := by positivity
  set Lc := (1 + Kb) / lam + 1 with hLcdef
  have hLc0 : 0 ≤ Lc := by positivity
  set Ξc := C6 + Ec with hΞcdef
  have hΞc0 : 0 ≤ Ξc := by positivity
  set M := 2 * (C₂ * C6 * Cst * (1 + Kb) + C₂ * ((C6 ^ 2 * Cst + C6 * Ec + Ec ^ 2 * Lc) * (1 + Kb) +
    lam * Ξc ^ 2) + 6 * lam * C6) * eK with hMdef
  have hM0 : 0 ≤ M := by positivity
  refine ⟨85, ?_⟩
  filter_upwards [hev6, eventually_ge_atTop (N₀ + N₁ + N₄ + N₅ + 1), eventually_ge_atTop ⌈C6 + M⌉₊]
    with n h6 hn hnM
  intro k l σ hσ ρ pr z hz ν
  rcases eq_or_ne ν 0 with rfl | hν
  · simp
  have hn0 : 0 < n := by omega
  set X : ℝ := ((2 * n : ℕ) : ℝ) with hXdef
  have hX1 : 1 ≤ X := by rw [hXdef]; exact_mod_cast (by omega : 1 ≤ 2 * n)
  have hX0 : 0 ≤ X := by linarith
  have hXM : C6 + M ≤ X := by
    have h1 : C6 + M ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnM)
    have h2 : (n : ℝ) ≤ X := by rw [hXdef]; push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith
  set h := stepH 1000 (2 * n) with hhdef
  set B := sepB 3 (2 * n) with hBdef
  have hB : 0 < B := Perturb.sepB_pos (by omega)
  have hh : 0 < h := Perturb.stepH_pos (by omega)
  have hh1 : h ≤ 1 := by
    rw [hhdef]; unfold stepH; exact Real.rpow_le_one_of_one_le_of_nonpos hX1 (by norm_num)
  have hσh : σ * h ∈ Icc (-h) h := by
    rcases hσ with rfl | rfl
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have hzE : z ∈ fiv5SE l σ ρ pr K' R := fiv5SEc_subset _ _ _ _ _ _ hz
  obtain ⟨hPb, hsep6, -, hb, hw, hne, -⟩ := id hzE
  obtain ⟨x, hx, -, hmot⟩ := hM n (by omega) hn0 k l σ ρ pr z hzE
  -- homogeneity: reduce to a unit direction
  set u : Fiv5In d k := ‖ν‖⁻¹ • ν with hudef
  have hu1 : ‖u‖ = 1 := by
    rw [hudef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hν)]
  have hνu : ν = ‖ν‖ • u := by
    rw [hudef, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hν), one_smul]
  obtain ⟨hξ0, hχ0, hall⟩ := v5a_holds d hlam l hσ ρ pr hb hw hne x hx u
  have hφ : ContDiffAt ℝ 2 (chartPhi lam l σ ρ pr (σ * h)) z := (hall (σ * h) hσh).1
  -- the motion package (as in `chart_e1`)
  set W := chartW lam σ ρ pr z with hWdef
  set g : ℝ → Config d (2 * n) := fun t => grpConfig (chartC l ρ z) (chartP ρ z) W t with hgdef
  have hpk := fun i => hN₁ (2 * n) (by omega) (W i) (orbits_of_fiv5SE hlam hn0 hdom hzE i)
  choose ρw τ₀ hτ₀ ρm hρm _hgo hρlow hρd hMt hsm hdisp using hpk
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  set ρmin := Finset.univ.inf' Finset.univ_nonempty ρm with hρmin_def
  have hρmin : 0 < ρmin := (Finset.lt_inf'_iff _).2 fun i _ => hρm i
  have hρ : ∀ i, ∀ t ∈ Icc (-h) h, ρmin ≤ ρw i t := fun i t ht =>
    (Finset.inf'_le _ (Finset.mem_univ i)).trans (hρlow i t ht)
  set a := Cst * X ^ (20 : ℝ) with hadef
  have ha : 0 ≤ a := by positivity
  have hsg : ∀ t ∈ Icc (-h) h, ∀ j j', j' ≠ j → Perturb.grpOf j' = Perturb.grpOf j →
      ρw (Perturb.grpOf j) t ≤ ‖(g t j).1 - (g t j').1‖ := fun t ht j j' hjj hg => by
    simp only [hgdef]
    rw [grpConfig_fst_sub_same _ _ _ _ hg]
    exact hρd _ t ht _ _ (fst_ne_of_same_grp hjj hg)
  have hgNC : ∀ t ∈ Icc (-h) h, IntNoColl (g t) := fun t ht j j' hjj hg he => by
    have h1 := hsg t ht j j' hjj hg
    rw [he, sub_self, norm_zero] at h1
    linarith [hρ (Perturb.grpOf j) t ht]
  have hxg : ∀ t ∈ Icc (-h) h, ∀ j, ‖(x t j).1 - (g t j).1‖ ≤ a * t ^ 2 := fun t ht j => by
    exact ((hmot t ht j).1).trans_eq (by rw [hadef]; ring)
  have hsm' : ∀ i, ∀ t ∈ Icc (-h) h, 4 * (a * t ^ 2) ≤ ρw i t := fun i t ht => by
    have h1 := hsm i t ht
    simp only [accelA, ↓reduceIte] at h1
    have h0 : 0 ≤ a * t ^ 2 := by positivity
    have h2 : 2 * (Cst * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ)) * eK * t ^ 2 = 2 * (a * t ^ 2) * eK := by
      rw [hadef]; ring
    rw [h2] at h1
    have h3 : 2 * (a * t ^ 2) ≤ 2 * (a * t ^ 2) * eK := le_mul_of_one_le_right (by positivity) heK
    have h4 := hρ i t ht
    linarith
  have hinv := sepB_inv_sq_le (N := 2 * n) (by omega)
  have hLT : 6 * lam * (B ^ 2)⁻¹ * h ^ 2 * eK ≤ 1 / 4 := by
    have h4 := hN₄ (2 * n) (by omega)
    simp only [lipL, ↓reduceIte] at h4
    have hc : 0 < 24 * lam * eK := by positivity
    rw [le_div_iff₀ hc] at h4
    have hh2 : 0 ≤ h ^ 2 := sq_nonneg _
    calc 6 * lam * (B ^ 2)⁻¹ * h ^ 2 * eK ≤ 6 * lam * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) * h ^ 2 * eK := by gcongr
      _ = ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) * h ^ 2 * (24 * lam * eK) / 4 := by ring
      _ ≤ 1 / 4 := by linarith
  have hah : a * h ^ 2 ≤ B := by
    have h5 := hN₅ (2 * n) (by omega)
    simp only [accelA, ↓reduceIte] at h5
    rw [div_le_div_iff₀ hB hCst] at h5
    calc a * h ^ 2 = ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) * stepH 1000 (2 * n) ^ 2 * Cst := by rw [hadef]; ring
      _ ≤ 1 * sepB 3 (2 * n) := h5
      _ = B := one_mul _
  have hsep : ∀ t ∈ Icc (-h) h, ∀ j j', Perturb.grpOf j' ≠ Perturb.grpOf j → B ≤ ‖(x t j).1 - (x t j').1‖ := by
    intro t ht j j' hg
    have hat : a * t ^ 2 ≤ B := by
      have : t ^ 2 ≤ h ^ 2 := sq_le_sq' (by linarith [ht.1]) ht.2
      have := mul_le_mul_of_nonneg_left this ha
      linarith
    have hCC := hsep6 _ _ hg
    set i := Perturb.grpOf j
    set i' := Perturb.grpOf j'
    have hPi : ‖chartP ρ z i‖ ≤ max R 1 := (hPb i).trans (le_max_left _ _)
    have hPi' : ‖chartP ρ z i'‖ ≤ max R 1 := (hPb i').trans (le_max_left _ _)
    have hd1 := hdisp i (chartP ρ z i) hPi t ht (finProdFinEquiv.symm j).1
    have hd2 := hdisp i' (chartP ρ z i') hPi' t ht (finProdFinEquiv.symm j').1
    have he1 := hxg t ht j
    have he2 := hxg t ht j'
    have hgj : (g t j).1 = chartC l ρ z i + (t • chartP ρ z i + (W i t (finProdFinEquiv.symm j).1).1) := by
      simp only [hgdef, grpConfig, Perturb.grpOf, i]; abel
    have hgj' : (g t j').1 = chartC l ρ z i' + (t • chartP ρ z i' + (W i' t (finProdFinEquiv.symm j').1).1) := by
      simp only [hgdef, grpConfig, Perturb.grpOf, i']; abel
    rw [norm_sub_rev] at hCC
    have hid : chartC l ρ z i - chartC l ρ z i' = ((x t j).1 - (x t j').1) -
        ((x t j).1 - (g t j).1) + ((x t j').1 - (g t j').1) -
        (t • chartP ρ z i + (W i t (finProdFinEquiv.symm j).1).1) +
        (t • chartP ρ z i' + (W i' t (finProdFinEquiv.symm j').1).1) := by
      rw [hgj, hgj']; abel
    have hle : ‖chartC l ρ z i - chartC l ρ z i'‖ ≤ ‖(x t j).1 - (x t j').1‖ + a * t ^ 2 + a * t ^ 2 +
        sepB 3 (2 * n) / 2 + sepB 3 (2 * n) / 2 := by
      rw [hid]
      refine (norm_add_le _ _).trans ?_
      refine add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl he1)) he2)) hd1)) hd2
    linarith
  -- the four variations
  set ξ : ℝ → Config d (2 * n) := fun s => fderiv ℝ (chartPhi lam l σ ρ pr s) z u with hξdef
  set ζ : ℝ → Config d (2 * n) := fun s => fderiv ℝ (fun z' => chartG lam l σ ρ pr z' s) z u with hζdef
  set χ : ℝ → Config d (2 * n) := fun s => fderiv ℝ (fun z' => fderiv ℝ (chartPhi lam l σ ρ pr s) z' u) z u
    with hχdef
  set ω : ℝ → Config d (2 * n) :=
    fun s => fderiv ℝ (fun z' => fderiv ℝ (fun z'' => chartG lam l σ ρ pr z'' s) z' u) z u with hωdef
  have hV5b := fun t => v5b_holds d hlam l σ ρ pr hdom R z hzE u t
  have hcrζ : ∀ t ∈ Icc (-h) h, ∀ j j', j' ≠ j → Perturb.grpOf j' = Perturb.grpOf j →
      ‖(ζ t j).1 - (ζ t j').1‖ ≤ C6 * X ^ 2 * ‖(g t j).1 - (g t j').1‖ := fun t ht j j' hjj hg => by
    have h1 := ((h6 l σ hσ ρ pr z hz u t ht).1 j j' hjj hg).1
    rw [hu1, mul_one] at h1
    exact h1
  have hcrω : ∀ t ∈ Icc (-h) h, ∀ j j', j' ≠ j → Perturb.grpOf j' = Perturb.grpOf j →
      ‖(ω t j).1 - (ω t j').1‖ ≤ C6 * X ^ 2 * ‖(g t j).1 - (g t j').1‖ := fun t ht j j' hjj hg => by
    have h1 := ((h6 l σ hσ ρ pr z hz u t ht).1 j j' hjj hg).2
    rw [hu1, one_pow, mul_one] at h1
    exact h1
  have hζrow : ∀ t ∈ Icc (-h) h, ∀ j, ‖ζ t j‖ ≤ C6 * X ^ 2 := fun t ht j => by
    have h1 := ((h6 l σ hσ ρ pr z hz u t ht).2 j).1
    rw [hu1, mul_one] at h1
    exact h1
  have hωrow : ∀ t ∈ Icc (-h) h, ∀ j, ‖ω t j‖ ≤ C6 * X ^ 2 := fun t ht j => by
    have h1 := ((h6 l σ hσ ρ pr z hz u t ht).2 j).2
    rw [hu1, one_pow, mul_one] at h1
    exact h1
  have hZ0 : 0 ≤ C6 * X ^ 2 := by positivity
  -- E1 for the first variations
  have hE1o := hE1 (n := n) (lam := lam) (h := h) (a := a) (c := C6) (Nn := X) (r := B) (Z₁ := C6 * X ^ 2)
    (K := Kb) (ρmin := ρmin) hlam ha hC6 hB hZ0 hKb hτ₀ hρmin (x := x) (g := g) (v := ξ) (ζ := ζ) hξ0
    hx.2.1 hgNC (fun t ht => (hall t ht).2.1) (fun t ht => ((hV5b t).2.1).hasDerivWithinAt) hρ hsg hxg hsm' hMt
    hLT hcrζ hsep (fun t ht k => (norm_fst_le _).trans (hζrow t ht k))
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = 2 * (C₁ * C6 * X ^ 2 * a * (1 + Kb) + 6 * lam * (B ^ 2)⁻¹ * (C6 * X ^ 2)) *
      Real.exp (Kb / 2) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hEdef]; positivity
  have hU : ∀ t ∈ Icc (-h) h, ∀ j, ‖(ξ t j).1 - (ζ t j).1‖ ≤ E * t ^ 2 := fun t ht j => by
    rw [hEdef]; exact (hE1o t ht j).1
  have ht2 : ∀ t ∈ Icc (-h) h, t ^ 2 ≤ 1 := fun t ht => by
    have : t ^ 2 ≤ h ^ 2 := sq_le_sq' (by linarith [ht.1]) ht.2
    have : h ^ 2 ≤ 1 := pow_le_one₀ hh.le hh1
    linarith
  have hΞ : ∀ t ∈ Icc (-h) h, ∀ k, ‖(ξ t k).1‖ ≤ C6 * X ^ 2 + E := fun t ht k => by
    have h1 := hU t ht k
    have h2 := (norm_fst_le _).trans (hζrow t ht k)
    have h3 := norm_sub_norm_le (ξ t k).1 (ζ t k).1
    have h4 : E * t ^ 2 ≤ E := mul_le_of_le_one_right hE0 (ht2 t ht)
    linarith
  -- the barrier gives the time-linear pericentre bound
  set c₁ := Real.sqrt (lam / (X * (1 + Kb))) with hc₁def
  have hc₁ : 0 < c₁ := Real.sqrt_pos.2 (by positivity)
  have hc₁ρ : ∀ i, ∀ t ∈ Icc (-h) h, c₁ * |t| ≤ ρw i t := fun i t ht => by
    have hρp : 0 < ρw i t := hρmin.trans_le (hρ i t ht)
    have h1 := hMt i t ht
    exact barrier_lin (N := 2 * n) hlam (by omega) hKb (hτ₀ i) (abs_nonneg t) hρp (by rw [sq_abs]; exact h1)
  -- E2
  have hE2o := hE2 (n := n) (lam := lam) (h := h) (a := a) (c := C6) (Nn := X) (r := B) (Z₂ := C6 * X ^ 2)
    (K := Kb) (ρmin := ρmin) (E := E) (Ξ := C6 * X ^ 2 + E) (c₁ := c₁) hlam ha hC6 hB hZ0 hKb hE0 hc₁ hτ₀ hρmin
    (x := x) (g := g) (ξ := ξ) (ζ := ζ) (χ := χ) (ω := ω) hχ0 hx.2.1 hgNC (fun t ht => (hall t ht).2.2)
    (fun t ht => ((hV5b t).2.2).hasDerivWithinAt) hρ hc₁ρ hsg hxg hsm' hMt hLT hcrζ hcrω hsep
    (fun t ht k => (norm_fst_le _).trans (hωrow t ht k)) hU hΞ (σ * h) hσh
  -- polynomial bookkeeping (algebra in standalone lemmas)
  have hX20 : X ^ (20 : ℝ) = X ^ 20 := rpow20 X
  have hi2 : (B ^ 2)⁻¹ ≤ X ^ 20 := by rw [← hX20]; exact hinv
  have hi3 : (B ^ 3)⁻¹ ≤ X ^ 40 := sepB_inv_cube_le (N := 2 * n) (by omega)
  have hEb : E ≤ Ec * X ^ 22 := by
    rw [hEdef]
    exact E_poly hC₁0 hC6 hKb hlam.le heK0 (a := a) (Cst := Cst) (by rw [hadef, hX20]) hi2 hX0
  have hcinv : c₁⁻¹ ≤ Lc * X := cinv_le hlam hKb hX1
  have hQ : E ^ 2 * h / c₁ ≤ Ec ^ 2 * Lc * X ^ 45 := Q_poly hE0 hEb hh.le hh1 hc₁ hcinv hX0
  have hΞb : C6 * X ^ 2 + E ≤ Ξc * X ^ 22 := Xi_poly hC6 hEb hX1
  obtain ⟨Big, hBigdef⟩ : ∃ Big : ℝ, Big = 2 * (C₂ * C6 * X ^ 2 * a * (1 + Kb) +
      C₂ * ((C6 ^ 2 * X ^ 4 * a + C6 * X ^ 2 * E + E ^ 2 * h / c₁) * (1 + Kb) +
        lam * (B ^ 3)⁻¹ * (C6 * X ^ 2 + E) ^ 2) + 6 * lam * (B ^ 2)⁻¹ * (C6 * X ^ 2)) * Real.exp (Kb / 2) :=
    ⟨_, rfl⟩
  have hBig : Big ≤ M * X ^ 84 := by
    rw [hBigdef]
    exact big_poly hC₂0 hC6 hKb hlam.le heK0 ha hE0 (by positivity) (by positivity) (by positivity)
      (by positivity) hZ0 (by rw [hadef, hX20]) hEb hQ hΞb hi2 hi3 hX1 rfl
  have hBig0 : 0 ≤ Big := by rw [hBigdef]; positivity
  -- the unit bound
  have hunit : ‖χ (σ * h)‖ ≤ X ^ 85 := by
    have ht0 : (σ * h) ^ 2 ≤ 1 := ht2 _ hσh
    have ht1 : |σ * h| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hσh.1, hσh.2]
    have hrow : ∀ j, ‖χ (σ * h) j‖ ≤ C6 * X ^ 2 + Big := by
      intro j
      obtain ⟨h1, h2⟩ := hE2o j
      rw [← hBigdef] at h1 h2
      have hw := hωrow (σ * h) hσh j
      refine norm_prod_le_iff.2 ⟨?_, ?_⟩
      · have a1 := norm_sub_norm_le (χ (σ * h) j).1 (ω (σ * h) j).1
        have a2 := norm_fst_le (ω (σ * h) j)
        have a3 : Big * (σ * h) ^ 2 ≤ Big := mul_le_of_le_one_right hBig0 ht0
        linarith
      · have a1 := norm_sub_norm_le (χ (σ * h) j).2 (ω (σ * h) j).2
        have a2 := norm_snd_le (ω (σ * h) j)
        have a3 : Big * |σ * h| ≤ Big := mul_le_of_le_one_right hBig0 ht1
        linarith
    have hfin : C6 * X ^ 2 + Big ≤ X ^ 85 := fin85 hC6 hX1 hBig hXM
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (hrow j).trans hfin
  -- scale back
  have hX85 : X ^ (85 : ℝ) = X ^ 85 := rpow85 X
  calc ‖fderiv ℝ (fun z' => fderiv ℝ (chartPhi lam l σ ρ pr (σ * h)) z' ν) z ν‖
      = ‖fderiv ℝ (fun z' => fderiv ℝ (chartPhi lam l σ ρ pr (σ * h)) z' (‖ν‖ • u)) z (‖ν‖ • u)‖ := by
        rw [← hνu]
    _ = ‖ν‖ ^ 2 * ‖χ (σ * h)‖ := by
        rw [fderiv2_smul hφ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    _ ≤ ‖ν‖ ^ 2 * X ^ 85 := by gcongr
    _ = X ^ (85 : ℝ) * ‖ν‖ ^ 2 := by rw [hX85]; ring

end KineticRiesz.Impl.LaneV.FlowCDSplit
