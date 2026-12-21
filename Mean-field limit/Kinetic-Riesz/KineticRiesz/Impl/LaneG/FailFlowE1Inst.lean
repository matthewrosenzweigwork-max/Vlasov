module

public import KineticRiesz.Impl.LaneG.FailFlowE1
public import KineticRiesz.Impl.LaneG.FailFlowVarAlg

/-!
# th:failure (iv), node Fiv5d-1: the E1 comparison with its source inputs (lane F)

Source l.6557-6581. `FailFlowE1.var1_bound` takes three numerical premises: the internal separation `hsx`, the
internal cancellation constant `A₁` (`hint`) and the external row constant `L` (`hext`). Here they are discharged
from the inputs the source names:
* `|e| ≤ a t²` for the position error of every particle (the eq:motion output of `PerturbMotion.motion_bound`;
  the source has `a = C N²⁰`);
* `|∂y| ≤ c N² |y|` for the isolated internal differences (eq:logcrude; `I1C2.Psi_crude` for the log pair);
* `M t² ≤ C`, which is read off the barrier premise `hMt` itself (`t² Mint ≤ (1 + K)/4`, PRD-54 C1/C2;
  `Mmax` is never used);
* the external separation `r ≤ |x_j − x_j'|` across groups (separations `> 4B`; the source has `r = N⁻¹⁰`, so
  `L = 6λ r⁻² = 6λ N²⁰`).
Output: `|∂e| ≤ 2(C₀ c N² a (1 + K) + L Z₁) e^{K/2} t²`, i.e. `E1 ≤ C N²² + C N²⁰ Z₁` (l.6578-6581; the
`h² E1` term is absorbed by the barrier condition `hLT`). UNCONDITIONAL. Author F; reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open Set KineticRiesz KineticRiesz.Impl.LaneG.Perturb

variable {d : ℕ}

/-- The barrier premise bounds `t² M`: `t² τ²/(τ² + t²)² ≤ 1/4`. -/
theorem barrier_frac_le {t τ : ℝ} (hτ : 0 < τ) : t ^ 2 * τ ^ 2 / (τ ^ 2 + t ^ 2) ^ 2 ≤ 1 / 4 := by
  have hpos : 0 < (τ ^ 2 + t ^ 2) ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  nlinarith [sq_nonneg (τ ^ 2 - t ^ 2)]

/-- `M t² ≤ (1 + K)/4` from the OrbitPkg barrier premise (source: `M(t) t² ≤ C`). -/
theorem sq_mul_le_of_hMt {t τ K M : ℝ} (hτ : 0 < τ) (hK : 0 ≤ K)
    (h : t ^ 2 * M ≤ 1 / 4 + K * t ^ 2 * τ ^ 2 / (τ ^ 2 + t ^ 2) ^ 2) : t ^ 2 * M ≤ (1 + K) / 4 := by
  have h1 := barrier_frac_le (t := t) hτ
  have h2 : K * t ^ 2 * τ ^ 2 / (τ ^ 2 + t ^ 2) ^ 2 = K * (t ^ 2 * τ ^ 2 / (τ ^ 2 + t ^ 2) ^ 2) := by ring
  have h3 : K * (t ^ 2 * τ ^ 2 / (τ ^ 2 + t ^ 2) ^ 2) ≤ K * (1 / 4) := mul_le_mul_of_nonneg_left h1 hK
  linarith

/-- Internal differences of the exact motion: `x_jj' = g_jj' + e_jj'` with `‖e_jj'‖ ≤ 2 a t²`. -/
theorem norm_relErr_le {m n : ℕ} {X G : Config d (m * n)} {a t : ℝ}
    (h : ∀ j, ‖(X j).1 - (G j).1‖ ≤ a * t ^ 2) (j j' : Fin (m * n)) :
    ‖((X j).1 - (X j').1) - ((G j).1 - (G j').1)‖ ≤ 2 * (a * t ^ 2) := by
  have : ((X j).1 - (X j').1) - ((G j).1 - (G j').1) = ((X j).1 - (G j).1) - ((X j').1 - (G j').1) := by abel
  rw [this]
  refine (norm_sub_le _ _).trans ?_
  linarith [h j, h j']

/-- `Mint` at `s = 0` in the form used below: `Mint = (λ/N) m · 24 · ρ⁻²`. -/
theorem Mint_zero_eq' (lam : ℝ) (m N : ℕ) {r : ℝ} (hr : 0 < r) :
    Mint 0 lam m N r = lam / N * m * 24 * (r ^ 2)⁻¹ := by
  rw [Mint_zero_eq lam m N hr]
  field_simp
  ring

section Hint

variable {C : ℝ} (hC0 : 0 ≤ C)
  (hC : ∀ y : Pos d, y ≠ 0 →
      ‖fderiv ℝ (rieszForce (d := d) 0) y‖ ≤ C * (‖y‖ ^ 2)⁻¹ ∧
      ‖iteratedFDeriv ℝ 2 (rieszForce (d := d) 0) y‖ ≤ C * (‖y‖ ^ 3)⁻¹ ∧
      ‖iteratedFDeriv ℝ 3 (rieszForce (d := d) 0) y‖ ≤ C * (‖y‖ ^ 4)⁻¹)
include hC0 hC

/-- **Fiv5d-1 (internal cancellation, l.6557-6560 and l.6578).** The `hint` premise of `var1_bound` at one time:
`c ‖Σ_int (DK(x_jj') − DK(g_jj'))(ζ_j − ζ_j')‖ ≤ C c N² a · t² M`. -/
theorem hint_le_of_logcrude {m n : ℕ} {lam a c Nn ρ t : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hρ : 0 < ρ) {X G U : Config d (m * n)} (j : Fin (m * n))
    (hρg : ∀ j', j' ≠ j → grpOf j' = grpOf j → ρ ≤ ‖(G j).1 - (G j').1‖)
    (hxg : ∀ j, ‖(X j).1 - (G j).1‖ ≤ a * t ^ 2)
    (hsmall : 4 * (a * t ^ 2) ≤ ρ)
    (hcrude : ∀ j', j' ≠ j → grpOf j' = grpOf j →
      ‖(U j).1 - (U j').1‖ ≤ c * Nn ^ 2 * ‖(G j).1 - (G j').1‖) :
    ‖(lam / (m * n : ℕ)) •
      ∑ j' ∈ Finset.univ.filter (fun j' => j' ≠ j ∧ grpOf j' = grpOf j),
        (fderiv ℝ (rieszForce 0) ((X j).1 - (X j').1) - fderiv ℝ (rieszForce 0) ((G j).1 - (G j').1))
          ((U j).1 - (U j').1)‖ ≤
      C * c * Nn ^ 2 * a * (t ^ 2 * Mint 0 lam m (m * n) ρ) := by
  have hcN : 0 ≤ lam / (m * n : ℕ) := by positivity
  have hB : 0 ≤ 16 * C * c * Nn ^ 2 * (a * t ^ 2) * (ρ ^ 2)⁻¹ := by positivity
  have hterm : ∀ j' ∈ Finset.univ.filter (fun j' => j' ≠ j ∧ grpOf j' = grpOf j),
      ‖(fderiv ℝ (rieszForce (d := d) 0) ((X j).1 - (X j').1) -
          fderiv ℝ (rieszForce (d := d) 0) ((G j).1 - (G j').1)) ((U j).1 - (U j').1)‖ ≤
        16 * C * c * Nn ^ 2 * (a * t ^ 2) * (ρ ^ 2)⁻¹ := by
    intro j' hj'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
    set y : Pos d := (G j).1 - (G j').1
    set e : Pos d := ((X j).1 - (X j').1) - y
    have hy := hρg j' hj'.1 hj'.2
    have hy0 : y ≠ 0 := norm_pos_iff.1 (hρ.trans_le hy)
    have he : ‖e‖ ≤ 2 * (a * t ^ 2) := norm_relErr_le hxg j j'
    have he2 : ‖e‖ ≤ ‖y‖ / 2 := by linarith
    have hYe : (X j).1 - (X j').1 = y + e := by simp [e]
    have key := cancel1_logcrude_le hC0 hC hy0 he2 (hcrude j' hj'.1 hj'.2)
    rw [hYe]
    refine key.trans ?_
    have h1 : (‖y‖ ^ 2)⁻¹ ≤ (ρ ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hρ.le hy 2)
    have h8 : 0 ≤ 8 * C * c * Nn ^ 2 := by positivity
    calc 8 * C * c * Nn ^ 2 * (‖y‖ ^ 2)⁻¹ * ‖e‖ ≤ 8 * C * c * Nn ^ 2 * (ρ ^ 2)⁻¹ * (2 * (a * t ^ 2)) := by
          gcongr
      _ = 16 * C * c * Nn ^ 2 * (a * t ^ 2) * (ρ ^ 2)⁻¹ := by ring
  rw [norm_smul, Real.norm_of_nonneg hcN, Mint_zero_eq' lam m (m * n) hρ]
  calc lam / (m * n : ℕ) * ‖∑ j' ∈ Finset.univ.filter (fun j' => j' ≠ j ∧ grpOf j' = grpOf j),
        (fderiv ℝ (rieszForce (d := d) 0) ((X j).1 - (X j').1) -
          fderiv ℝ (rieszForce (d := d) 0) ((G j).1 - (G j').1)) ((U j).1 - (U j').1)‖
      ≤ lam / (m * n : ℕ) * ∑ j' ∈ Finset.univ.filter (fun j' => j' ≠ j ∧ grpOf j' = grpOf j),
          16 * C * c * Nn ^ 2 * (a * t ^ 2) * (ρ ^ 2)⁻¹ := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ ≤ lam / (m * n : ℕ) * (m * (16 * C * c * Nn ^ 2 * (a * t ^ 2) * (ρ ^ 2)⁻¹)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast card_grp_le j
    _ ≤ C * c * Nn ^ 2 * a * (t ^ 2 * (lam / ((m * n : ℕ) : ℝ) * m * 24 * (ρ ^ 2)⁻¹)) := by
        have h0 : 0 ≤ lam / ((m * n : ℕ) : ℝ) * (m * (16 * C * c * Nn ^ 2 * (a * t ^ 2) * (ρ ^ 2)⁻¹)) := by
          positivity
        have : C * c * Nn ^ 2 * a * (t ^ 2 * (lam / ((m * n : ℕ) : ℝ) * m * 24 * (ρ ^ 2)⁻¹)) =
            3 / 2 * (lam / ((m * n : ℕ) : ℝ) * (m * (16 * C * c * Nn ^ 2 * (a * t ^ 2) * (ρ ^ 2)⁻¹))) := by
          ring
        rw [this]
        linarith

end Hint

/-- **Fiv5d-1 (external row bound, l.6567-6569).** With all cross-group distances `≥ r`,
`c ‖Σ_ext DK(x_jj')(ξ_j − ξ_j')‖ ≤ 6 λ r⁻² · max_k ‖ξ_k‖`. -/
theorem hext_le_of_sep {m n : ℕ} {lam r : ℝ} (hlam : 0 ≤ lam) (hr : 0 < r) {X U : Config d (m * n)}
    (j : Fin (m * n)) (hsep : ∀ j', grpOf j' ≠ grpOf j → r ≤ ‖(X j).1 - (X j').1‖) :
    ‖(lam / (m * n : ℕ)) • extVar 0 X U j‖ ≤ 6 * lam * (r ^ 2)⁻¹ * ⨆ k, ‖(U k).1‖ := by
  have hcN : 0 ≤ lam / (m * n : ℕ) := by positivity
  set S : ℝ := ⨆ k, ‖(U k).1‖
  have hS : ∀ k, ‖(U k).1‖ ≤ S := fun k =>
    le_ciSup (f := fun k => ‖(U k).1‖) (Set.finite_range _).bddAbove k
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS j)
  have hterm : ∀ j' ∈ Finset.univ.filter (fun j' => grpOf j' ≠ grpOf j),
      ‖fderiv ℝ (rieszForce (d := d) 0) ((X j).1 - (X j').1) ((U j).1 - (U j').1)‖ ≤
        6 * (r ^ 2)⁻¹ * S := by
    intro j' hj'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
    have hy := hsep j' hj'
    have hy0 : (X j).1 - (X j').1 ≠ 0 := norm_pos_iff.1 (hr.trans_le hy)
    refine (norm_fderiv_kZero_apply_le hy0 _).trans ?_
    have h1 : (‖(X j).1 - (X j').1‖ ^ 2)⁻¹ ≤ (r ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ hr.le hy 2)
    have h2 : ‖(U j).1 - (U j').1‖ ≤ 2 * S := (norm_sub_le _ _).trans (by linarith [hS j, hS j'])
    have : 0 ≤ (‖(X j).1 - (X j').1‖ ^ 2)⁻¹ := by positivity
    calc 3 * (‖(X j).1 - (X j').1‖ ^ 2)⁻¹ * ‖(U j).1 - (U j').1‖
        ≤ 3 * (r ^ 2)⁻¹ * (2 * S) := by gcongr
      _ = 6 * (r ^ 2)⁻¹ * S := by ring
  have hN : (1 : ℝ) ≤ ((m * n : ℕ) : ℝ) := by
    have : 0 < m * n := Fin.pos j
    exact_mod_cast this
  have hcard : ((Finset.univ.filter (fun j' : Fin (m * n) => grpOf j' ≠ grpOf j)).card : ℝ) ≤
      ((m * n : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hT0 : 0 ≤ 6 * (r ^ 2)⁻¹ * S := by positivity
  rw [norm_smul, Real.norm_of_nonneg hcN, extVar]
  calc lam / (m * n : ℕ) * ‖∑ j' ∈ Finset.univ.filter (fun j' => grpOf j' ≠ grpOf j),
        fderiv ℝ (rieszForce (d := d) 0) ((X j).1 - (X j').1) ((U j).1 - (U j').1)‖
      ≤ lam / (m * n : ℕ) * ∑ j' ∈ Finset.univ.filter (fun j' => grpOf j' ≠ grpOf j),
          6 * (r ^ 2)⁻¹ * S := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ ≤ lam / (m * n : ℕ) * (((m * n : ℕ) : ℝ) * (6 * (r ^ 2)⁻¹ * S)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
    _ = 6 * lam * (r ^ 2)⁻¹ * S := by
        field_simp

/-- **Fiv5d-1 (E1 at the source inputs, l.6573-6581).** `var1_bound` with its separation, internal cancellation and
external row premises discharged from: the eq:motion error `|x_j − g_j| ≤ a t²` with `4 a t² ≤ ρ`, the internal
separation `ρ ≤ |g_jj'|` of the isolated motion, eq:logcrude `|ζ_j − ζ_j'| ≤ c N² |g_jj'|`, and the external
separation `r`. The constant `C₀` depends only on `d`. UNCONDITIONAL. -/
theorem var1_bound_logcrude :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {m n : ℕ} {lam T a c Nn r Z₁ K ρmin : ℝ}, 0 < lam → 0 ≤ a → 0 ≤ c → 0 < r →
      0 ≤ Z₁ → 0 ≤ K → ∀ {τ₀ : Fin n → ℝ}, (∀ i, 0 < τ₀ i) → 0 < ρmin →
      ∀ {x g ξ ζ : ℝ → Config d (m * n)}, ξ 0 = ζ 0 →
      (∀ t ∈ Icc 0 T, NoCollision (x t)) → (∀ t ∈ Icc 0 T, IntNoColl (g t)) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt ξ (fderiv ℝ (odeField 0 lam) (x t) (ξ t)) (Icc 0 T) t) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt ζ (fderiv ℝ (intField 0 lam) (g t) (ζ t)) (Icc 0 T) t) →
      ∀ {ρ : Fin n → ℝ → ℝ}, (∀ i, ∀ t ∈ Icc 0 T, ρmin ≤ ρ i t) →
      (∀ t ∈ Icc 0 T, ∀ j j', j' ≠ j → grpOf j' = grpOf j → ρ (grpOf j) t ≤ ‖(g t j).1 - (g t j').1‖) →
      (∀ t ∈ Icc 0 T, ∀ j, ‖(x t j).1 - (g t j).1‖ ≤ a * t ^ 2) →
      (∀ i, ∀ t ∈ Icc 0 T, 4 * (a * t ^ 2) ≤ ρ i t) →
      (∀ i, ∀ t ∈ Icc 0 T, t ^ 2 * Mint 0 lam m (m * n) (ρ i t) ≤
        1 / 4 + K * t ^ 2 * τ₀ i ^ 2 / (τ₀ i ^ 2 + t ^ 2) ^ 2) →
      6 * lam * (r ^ 2)⁻¹ * T ^ 2 * Real.exp (K / 2) ≤ 1 / 4 →
      (∀ t ∈ Icc 0 T, ∀ j j', j' ≠ j → grpOf j' = grpOf j →
        ‖(ζ t j).1 - (ζ t j').1‖ ≤ c * Nn ^ 2 * ‖(g t j).1 - (g t j').1‖) →
      (∀ t ∈ Icc 0 T, ∀ j j', grpOf j' ≠ grpOf j → r ≤ ‖(x t j).1 - (x t j').1‖) →
      (∀ t ∈ Icc 0 T, ∀ k, ‖(ζ t k).1‖ ≤ Z₁) →
      ∀ t ∈ Icc 0 T, ∀ j,
        ‖(ξ t j).1 - (ζ t j).1‖ ≤
          2 * (C₀ * c * Nn ^ 2 * a * (1 + K) + 6 * lam * (r ^ 2)⁻¹ * Z₁) * Real.exp (K / 2) * t ^ 2 ∧
        ‖(ξ t j).2 - (ζ t j).2‖ ≤
          2 * (C₀ * c * Nn ^ 2 * a * (1 + K) + 6 * lam * (r ^ 2)⁻¹ * Z₁) * Real.exp (K / 2) * t := by
  obtain ⟨C, hC0, hC⟩ := exists_kZero_bounds (d := d)
  refine ⟨C / 4, by positivity, ?_⟩
  intro m n lam T a c Nn r Z₁ K ρmin hlam ha hc hr hZ₁ hK τ₀ hτ₀ hρmin x g ξ ζ hξ0 hxNC hgNC hξ hζ ρ hρ
    hρg hxg hsmall hMt hLT hcrude hsep hζb
  have hρ0 : ∀ i, ∀ t ∈ Icc 0 T, 0 < ρ i t := fun i t ht => hρmin.trans_le (hρ i t ht)
  have hA₁ : 0 ≤ C / 4 * c * Nn ^ 2 * a * (1 + K) := by positivity
  refine var1_bound (A₁ := C / 4 * c * Nn ^ 2 * a * (1 + K)) (L := 6 * lam * (r ^ 2)⁻¹) hlam hA₁
    (by positivity) hZ₁ hK hτ₀ hρmin hξ0 hxNC hgNC hξ hζ hρ ?_ hMt hLT ?_ ?_ hζb
  · -- internal separation of the exact motion: `ρ/2 ≤ |x_jj'|`
    intro t ht j j' hj' hg
    have h1 := hρg t ht j j' hj' hg
    have h2 := norm_relErr_le (hxg t ht) j j'
    have h3 := hsmall (grpOf j) t ht
    have h4 : ‖(g t j).1 - (g t j').1‖ ≤ ‖(x t j).1 - (x t j').1‖ +
        ‖((x t j).1 - (x t j').1) - ((g t j).1 - (g t j').1)‖ := by
      have := norm_sub_le ((x t j).1 - (x t j').1) (((x t j).1 - (x t j').1) - ((g t j).1 - (g t j').1))
      simpa using this
    linarith
  · intro t ht j
    have hM := sq_mul_le_of_hMt (hτ₀ (grpOf j)) hK (hMt (grpOf j) t ht)
    refine (hint_le_of_logcrude hC0 hC hlam.le hc ha (hρ0 (grpOf j) t ht) j
      (fun j' hj' hg => hρg t ht j j' hj' hg) (hxg t ht) (hsmall (grpOf j) t ht)
      (fun j' hj' hg => hcrude t ht j j' hj' hg)).trans ?_
    have h0 : 0 ≤ C * c * Nn ^ 2 * a := by positivity
    calc C * c * Nn ^ 2 * a * (t ^ 2 * Mint 0 lam m (m * n) (ρ (grpOf j) t))
        ≤ C * c * Nn ^ 2 * a * ((1 + K) / 4) := mul_le_mul_of_nonneg_left hM h0
      _ = C / 4 * c * Nn ^ 2 * a * (1 + K) := by ring
  · intro t ht j
    exact hext_le_of_sep hlam.le hr j (fun j' hj' => hsep t ht j j' hj')

end KineticRiesz.Impl.LaneG.FailEnt
