module

public import KineticRiesz.Impl.LaneG.FailFlowE1Inst
public import KineticRiesz.Impl.LaneG.FailFlowE2

/-!
# th:failure (iv), node Fiv5d-2: the E2 comparison with its source inputs (lane F)

Source l.6582-6590 (second derivatives in the variables eq:vars). `FailFlowE2.var2_bound` takes generic second-order
sources `Sx`, `Sg`. Here they are the actual ones, with `c = λ/N`:
* `src2 lam X U j = (0, c Σ_{j' ≠ j} D²K(X_jj')[U_jj', U_jj'])` for the exact `N`-body second variation;
* `src2Int` is the same sum restricted to the group of `j`, for the isolated motions.

The numerical premises are discharged from the inputs the source names:
* `|x − g| ≤ a t²` (eq:motion);
* `|∂y|, |∂²y| ≤ c N² |y|` (eq:logcrude, `I1C2.Psi_crude` j = 1, 2);
* `|∂x − ∂g| ≤ E t²` (the E1 output, `var1_bound_logcrude`);
* `t² M ≤ (1 + K)/4` from the barrier `hMt`;
* the cross-group separation `r`, and `max_k |∂x_k| ≤ Ξ`.

The internal source difference is `D²K(y+e)[a+b, a+b] − D²K(y)[a, a]`, with `y = g_jj'`, `e` the relative position
error, `a = ∂g_jj'` and `b = ∂x_jj' − ∂g_jj'`. It is at most `C|y|⁻²·t²(c²N⁴ a + c N² E + E² T²/ρmin)`, which is the
`N⁴|e| + N²|∂e| + |∂e|²/|y|` form of l.6586. After `c Σ` and the barrier this becomes `A₂`.
The external source is at most `4 C λ r⁻³ Ξ²` (row bound). Output: `|∂²e| ≤ 2(A₁ + A₂ + L Z₂) e^{K/2} t²`,
i.e. `E2 ≤ C N^200` at the source exponents. UNCONDITIONAL. Author F; reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open Set KineticRiesz KineticRiesz.Impl.LaneG.Perturb

variable {d : ℕ}

/-- Second-order source of the exact second variation (velocity component). -/
@[expose] def src2 {m n : ℕ} (lam : ℝ) (X U : Config d (m * n)) : Config d (m * n) := fun j =>
  (0, (lam / (m * n : ℕ)) • ∑ j' ∈ Finset.univ.filter (· ≠ j),
    iteratedFDeriv ℝ 2 (rieszForce 0) ((X j).1 - (X j').1) ![(U j).1 - (U j').1, (U j).1 - (U j').1])

/-- Second-order source of the isolated second variation (velocity component, own group only). -/
@[expose] def src2Int {m n : ℕ} (lam : ℝ) (X U : Config d (m * n)) : Config d (m * n) := fun j =>
  (0, (lam / (m * n : ℕ)) • ∑ j' ∈ Finset.univ.filter (fun j' => j' ≠ j ∧ grpOf j' = grpOf j),
    iteratedFDeriv ℝ 2 (rieszForce 0) ((X j).1 - (X j').1) ![(U j).1 - (U j').1, (U j).1 - (U j').1])

/-- Splitting the exact source into the own group and the other groups. -/
theorem src2_snd_eq {m n : ℕ} (lam : ℝ) (X U : Config d (m * n)) (j : Fin (m * n)) :
    (src2 lam X U j).2 = (src2Int lam X U j).2 + (lam / (m * n : ℕ)) •
      ∑ j' ∈ Finset.univ.filter (fun j' => grpOf j' ≠ grpOf j),
        iteratedFDeriv ℝ 2 (rieszForce 0) ((X j).1 - (X j').1) ![(U j).1 - (U j').1, (U j).1 - (U j').1] := by
  simp only [src2, src2Int, ← smul_add]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (· ≠ j))
    (fun j' => grpOf j' = grpOf j), Finset.filter_filter, Finset.filter_filter]
  congr 1
  refine Finset.sum_congr (Finset.filter_congr fun j' _ => ?_) fun _ _ => rfl
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h; exact ⟨fun hj => h (by rw [hj]), h⟩

/-- `‖f[a+b, a+b] − f[a, a]‖ ≤ ‖f‖ · 2‖b‖(‖a‖ + ‖b‖)` for a bilinear `f` (no symmetry needed). -/
theorem norm_bilin_add_sub_le (f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Pos d) (Pos d)) (a b : Pos d) :
    ‖f ![a + b, a + b] - f ![a, a]‖ ≤ ‖f‖ * (2 * ‖b‖ * (‖a‖ + ‖b‖)) := by
  refine (f.norm_image_sub_le ![a + b, a + b] ![a, a]).trans ?_
  have h1 : ‖(![a + b, a + b] : Fin 2 → Pos d)‖ ≤ ‖a‖ + ‖b‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by fin_cases i <;> simp [norm_add_le]
  have h2 : ‖(![a, a] : Fin 2 → Pos d)‖ ≤ ‖a‖ + ‖b‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by fin_cases i <;> simp
  have h3 : ‖(![a + b, a + b] - ![a, a] : Fin 2 → Pos d)‖ ≤ ‖b‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by fin_cases i <;> simp
  simp only [Fintype.card_fin, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
  calc ‖f‖ * 2 * max ‖(![a + b, a + b] : Fin 2 → Pos d)‖ ‖(![a, a] : Fin 2 → Pos d)‖ *
        ‖(![a + b, a + b] - ![a, a] : Fin 2 → Pos d)‖ ≤ ‖f‖ * 2 * (‖a‖ + ‖b‖) * ‖b‖ := by
        gcongr
        exact max_le h1 h2
    _ = ‖f‖ * (2 * ‖b‖ * (‖a‖ + ‖b‖)) := by ring

section Src

variable {C : ℝ} (hC0 : 0 ≤ C)
  (hC : ∀ y : Pos d, y ≠ 0 →
      ‖fderiv ℝ (rieszForce (d := d) 0) y‖ ≤ C * (‖y‖ ^ 2)⁻¹ ∧
      ‖iteratedFDeriv ℝ 2 (rieszForce (d := d) 0) y‖ ≤ C * (‖y‖ ^ 3)⁻¹ ∧
      ‖iteratedFDeriv ℝ 3 (rieszForce (d := d) 0) y‖ ≤ C * (‖y‖ ^ 4)⁻¹)
include hC0 hC

/-- One internal term of the source difference. -/
theorem src2_term_le {y e a b : Pos d} (hy : y ≠ 0) (he : ‖e‖ ≤ ‖y‖ / 2) :
    ‖iteratedFDeriv ℝ 2 (rieszForce (d := d) 0) (y + e) ![a + b, a + b] -
        iteratedFDeriv ℝ 2 (rieszForce (d := d) 0) y ![a, a]‖ ≤
      16 * C * (‖y‖ ^ 4)⁻¹ * ‖e‖ * (‖a‖ * ‖a‖) + 8 * C * (‖y‖ ^ 3)⁻¹ * (2 * ‖b‖ * (‖a‖ + ‖b‖)) := by
  set D2 := iteratedFDeriv ℝ 2 (rieszForce (d := d) 0)
  have hsplit : D2 (y + e) ![a + b, a + b] - D2 y ![a, a] =
      (D2 (y + e) - D2 y) ![a, a] + (D2 (y + e) ![a + b, a + b] - D2 (y + e) ![a, a]) := by
    simp only [sub_apply]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc _ ≤ ‖D2 (y + e) - D2 y‖ * ∏ i, ‖(![a, a] : Fin 2 → Pos d) i‖ := (D2 (y + e) - D2 y).le_opNorm _
      _ = ‖D2 (y + e) - D2 y‖ * ‖a‖ * ‖a‖ := by simp [Fin.prod_univ_two, mul_assoc]
      _ ≤ 16 * C * (‖y‖ ^ 4)⁻¹ * ‖e‖ * ‖a‖ * ‖a‖ := by gcongr; exact d2K_sub_le hC0 hC hy he
      _ = _ := by ring
  · refine (norm_bilin_add_sub_le _ a b).trans ?_
    gcongr
    exact d2K_near_le hC0 hC hy he

/-- One internal term in source form: `≤ 64 C ρ⁻² t² (c²N⁴a + cN²E + E²T²/ρmin)`. -/
theorem src2_term_logcrude_le {y e a b : Pos d} {ρ ρmin aa c Nn E t T : ℝ} (hρmin : 0 < ρmin)
    (hρmρ : ρmin ≤ ρ) (hy : ρ ≤ ‖y‖) (haa : 0 ≤ aa) (hc : 0 ≤ c) (hE : 0 ≤ E) (ht : t ∈ Icc 0 T)
    (he : ‖e‖ ≤ 2 * (aa * t ^ 2)) (he2 : ‖e‖ ≤ ‖y‖ / 2) (ha : ‖a‖ ≤ c * Nn ^ 2 * ‖y‖)
    (hb : ‖b‖ ≤ 2 * (E * t ^ 2)) :
    ‖iteratedFDeriv ℝ 2 (rieszForce (d := d) 0) (y + e) ![a + b, a + b] -
        iteratedFDeriv ℝ 2 (rieszForce (d := d) 0) y ![a, a]‖ ≤
      64 * C * (ρ ^ 2)⁻¹ * t ^ 2 * (c ^ 2 * Nn ^ 4 * aa + c * Nn ^ 2 * E + E ^ 2 * T ^ 2 / ρmin) := by
  have hρ : 0 < ρ := hρmin.trans_le hρmρ
  have hy' : 0 < ‖y‖ := hρ.trans_le hy
  have hy0 : y ≠ 0 := norm_pos_iff.mp hy'
  have ht0 : 0 ≤ t := ht.1
  have htT : t ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ ht0 ht.2 2
  refine (src2_term_le hC0 hC hy0 he2).trans ?_
  have hb0 := norm_nonneg b
  have ha0 := norm_nonneg a
  have hiy : (‖y‖ ^ 2)⁻¹ ≤ (ρ ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hρ.le hy 2)
  have hiy1 : ‖y‖⁻¹ ≤ ρmin⁻¹ := inv_anti₀ hρmin (hρmρ.trans hy)
  have e1 : 16 * C * (‖y‖ ^ 4)⁻¹ * ‖e‖ * (‖a‖ * ‖a‖) ≤ 32 * C * (‖y‖ ^ 2)⁻¹ * t ^ 2 * (c ^ 2 * Nn ^ 4 * aa) := by
    calc _ ≤ 16 * C * (‖y‖ ^ 4)⁻¹ * (2 * (aa * t ^ 2)) * ((c * Nn ^ 2 * ‖y‖) * (c * Nn ^ 2 * ‖y‖)) := by
          gcongr
      _ = _ := by field_simp; ring
  have e2 : 8 * C * (‖y‖ ^ 3)⁻¹ * (2 * ‖b‖ * ‖a‖) ≤ 32 * C * (‖y‖ ^ 2)⁻¹ * t ^ 2 * (c * Nn ^ 2 * E) := by
    calc _ ≤ 8 * C * (‖y‖ ^ 3)⁻¹ * (2 * (2 * (E * t ^ 2)) * (c * Nn ^ 2 * ‖y‖)) := by gcongr
      _ = _ := by field_simp; ring
  have e3 : 8 * C * (‖y‖ ^ 3)⁻¹ * (2 * ‖b‖ * ‖b‖) ≤ 64 * C * (‖y‖ ^ 2)⁻¹ * t ^ 2 * (E ^ 2 * T ^ 2 / ρmin) := by
    calc _ ≤ 8 * C * (‖y‖ ^ 3)⁻¹ * (2 * (2 * (E * t ^ 2)) * (2 * (E * t ^ 2))) := by gcongr
      _ = 64 * C * (‖y‖ ^ 2)⁻¹ * (E ^ 2 * t ^ 2) * ‖y‖⁻¹ * t ^ 2 := by field_simp; ring
      _ ≤ 64 * C * (‖y‖ ^ 2)⁻¹ * (E ^ 2 * t ^ 2) * ρmin⁻¹ * T ^ 2 := by gcongr
      _ = _ := by field_simp
  have hsum : 16 * C * (‖y‖ ^ 4)⁻¹ * ‖e‖ * (‖a‖ * ‖a‖) + 8 * C * (‖y‖ ^ 3)⁻¹ * (2 * ‖b‖ * (‖a‖ + ‖b‖)) ≤
      64 * C * (‖y‖ ^ 2)⁻¹ * t ^ 2 * (c ^ 2 * Nn ^ 4 * aa + c * Nn ^ 2 * E + E ^ 2 * T ^ 2 / ρmin) := by
    have hsplit : 8 * C * (‖y‖ ^ 3)⁻¹ * (2 * ‖b‖ * (‖a‖ + ‖b‖)) =
        8 * C * (‖y‖ ^ 3)⁻¹ * (2 * ‖b‖ * ‖a‖) + 8 * C * (‖y‖ ^ 3)⁻¹ * (2 * ‖b‖ * ‖b‖) := by ring
    have hq1 : 0 ≤ C * (‖y‖ ^ 2)⁻¹ * t ^ 2 * (c ^ 2 * Nn ^ 4 * aa) := by positivity
    have hq2 : 0 ≤ C * (‖y‖ ^ 2)⁻¹ * t ^ 2 * (c * Nn ^ 2 * E) := by positivity
    nlinarith
  refine hsum.trans ?_
  gcongr

/-- **Fiv5d-2 (`hSvel` of `var2_bound`).** Exact minus isolated second-order source at one time. -/
theorem src2_sub_le {m n : ℕ} {lam aa c Nn ρ ρmin E t T r Ξ : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c)
    (haa : 0 ≤ aa) (hE : 0 ≤ E) (hr : 0 < r) (hρmin : 0 < ρmin) (hρmρ : ρmin ≤ ρ) (ht : t ∈ Icc 0 T)
    {X G Ux Ug : Config d (m * n)} (j : Fin (m * n))
    (hρg : ∀ j', j' ≠ j → grpOf j' = grpOf j → ρ ≤ ‖(G j).1 - (G j').1‖)
    (hxg : ∀ j, ‖(X j).1 - (G j).1‖ ≤ aa * t ^ 2)
    (hsmall : 4 * (aa * t ^ 2) ≤ ρ)
    (hcrude : ∀ j', j' ≠ j → grpOf j' = grpOf j →
      ‖(Ug j).1 - (Ug j').1‖ ≤ c * Nn ^ 2 * ‖(G j).1 - (G j').1‖)
    (hU : ∀ j, ‖(Ux j).1 - (Ug j).1‖ ≤ E * t ^ 2)
    (hsep : ∀ j', grpOf j' ≠ grpOf j → r ≤ ‖(X j).1 - (X j').1‖)
    (hΞ : ∀ k, ‖(Ux k).1‖ ≤ Ξ) :
    ‖(src2 lam X Ux j).2 - (src2Int lam G Ug j).2‖ ≤
      8 / 3 * C * (c ^ 2 * Nn ^ 4 * aa + c * Nn ^ 2 * E + E ^ 2 * T ^ 2 / ρmin) *
          (t ^ 2 * Mint 0 lam m (m * n) ρ) + 4 * C * lam * (r ^ 3)⁻¹ * Ξ ^ 2 := by
  set Q := c ^ 2 * Nn ^ 4 * aa + c * Nn ^ 2 * E + E ^ 2 * T ^ 2 / ρmin
  have hρ : 0 < ρ := hρmin.trans_le hρmρ
  have hcN : 0 ≤ lam / (m * n : ℕ) := by positivity
  set D2 := iteratedFDeriv ℝ 2 (rieszForce (d := d) 0)
  have hΞ0 : 0 ≤ Ξ := (norm_nonneg _).trans (hΞ j)
  rw [src2_snd_eq]
  have hint : ‖(src2Int lam X Ux j).2 - (src2Int lam G Ug j).2‖ ≤
      8 / 3 * C * Q * (t ^ 2 * Mint 0 lam m (m * n) ρ) := by
    simp only [src2Int, ← smul_sub, ← Finset.sum_sub_distrib]
    have hterm : ∀ j' ∈ Finset.univ.filter (fun j' => j' ≠ j ∧ grpOf j' = grpOf j),
        ‖D2 ((X j).1 - (X j').1) ![(Ux j).1 - (Ux j').1, (Ux j).1 - (Ux j').1] -
          D2 ((G j).1 - (G j').1) ![(Ug j).1 - (Ug j').1, (Ug j).1 - (Ug j').1]‖ ≤
        64 * C * (ρ ^ 2)⁻¹ * t ^ 2 * Q := by
      intro j' hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
      set y : Pos d := (G j).1 - (G j').1
      set e : Pos d := ((X j).1 - (X j').1) - y
      set a : Pos d := (Ug j).1 - (Ug j').1
      set b : Pos d := ((Ux j).1 - (Ux j').1) - a
      have hy := hρg j' hj'.1 hj'.2
      have he : ‖e‖ ≤ 2 * (aa * t ^ 2) := norm_relErr_le hxg j j'
      have he2 : ‖e‖ ≤ ‖y‖ / 2 := by linarith
      have hb : ‖b‖ ≤ 2 * (E * t ^ 2) := norm_relErr_le hU j j'
      have hYe : (X j).1 - (X j').1 = y + e := by simp [e]
      have hUb : (Ux j).1 - (Ux j').1 = a + b := by simp [b]
      rw [hYe, hUb]
      exact src2_term_logcrude_le hC0 hC hρmin hρmρ hy haa hc hE ht he he2 (hcrude j' hj'.1 hj'.2) hb
    rw [norm_smul, Real.norm_of_nonneg hcN, Mint_zero_eq' lam m (m * n) hρ]
    calc lam / (m * n : ℕ) * ‖∑ j' ∈ Finset.univ.filter (fun j' => j' ≠ j ∧ grpOf j' = grpOf j),
          (D2 ((X j).1 - (X j').1) ![(Ux j).1 - (Ux j').1, (Ux j).1 - (Ux j').1] -
            D2 ((G j).1 - (G j').1) ![(Ug j).1 - (Ug j').1, (Ug j).1 - (Ug j').1])‖
        ≤ lam / (m * n : ℕ) * ∑ j' ∈ Finset.univ.filter (fun j' => j' ≠ j ∧ grpOf j' = grpOf j),
            64 * C * (ρ ^ 2)⁻¹ * t ^ 2 * Q := by
          gcongr
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ ≤ lam / (m * n : ℕ) * (m * (64 * C * (ρ ^ 2)⁻¹ * t ^ 2 * Q)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hQ : 0 ≤ Q := by positivity
          gcongr
          exact_mod_cast card_grp_le j
      _ = 8 / 3 * C * Q * (t ^ 2 * (lam / ((m * n : ℕ) : ℝ) * m * 24 * (ρ ^ 2)⁻¹)) := by ring
  have hext : ‖(lam / (m * n : ℕ)) • ∑ j' ∈ Finset.univ.filter (fun j' => grpOf j' ≠ grpOf j),
      D2 ((X j).1 - (X j').1) ![(Ux j).1 - (Ux j').1, (Ux j).1 - (Ux j').1]‖ ≤
      4 * C * lam * (r ^ 3)⁻¹ * Ξ ^ 2 := by
    have hterm : ∀ j' ∈ Finset.univ.filter (fun j' => grpOf j' ≠ grpOf j),
        ‖D2 ((X j).1 - (X j').1) ![(Ux j).1 - (Ux j').1, (Ux j).1 - (Ux j').1]‖ ≤
          4 * C * (r ^ 3)⁻¹ * Ξ ^ 2 := by
      intro j' hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
      have hx := hsep j' hj'
      have hx0 : (X j).1 - (X j').1 ≠ 0 := norm_pos_iff.1 (hr.trans_le hx)
      have hu : ‖(Ux j).1 - (Ux j').1‖ ≤ 2 * Ξ := (norm_sub_le _ _).trans (by linarith [hΞ j, hΞ j'])
      calc _ ≤ ‖D2 ((X j).1 - (X j').1)‖ * ∏ i, ‖(![(Ux j).1 - (Ux j').1, (Ux j).1 - (Ux j').1] :
              Fin 2 → Pos d) i‖ := (D2 _).le_opNorm _
        _ = ‖D2 ((X j).1 - (X j').1)‖ * (‖(Ux j).1 - (Ux j').1‖ * ‖(Ux j).1 - (Ux j').1‖) := by
            simp [Fin.prod_univ_two]
        _ ≤ C * (‖(X j).1 - (X j').1‖ ^ 3)⁻¹ * ((2 * Ξ) * (2 * Ξ)) := by
            gcongr
            exact (hC _ hx0).2.1
        _ ≤ C * (r ^ 3)⁻¹ * ((2 * Ξ) * (2 * Ξ)) := by gcongr
        _ = 4 * C * (r ^ 3)⁻¹ * Ξ ^ 2 := by ring
    have hmn : (0 : ℝ) < (m * n : ℕ) := by
      have := j.pos; exact_mod_cast this
    rw [norm_smul, Real.norm_of_nonneg hcN]
    calc lam / (m * n : ℕ) * ‖∑ j' ∈ Finset.univ.filter (fun j' => grpOf j' ≠ grpOf j),
          D2 ((X j).1 - (X j').1) ![(Ux j).1 - (Ux j').1, (Ux j).1 - (Ux j').1]‖
        ≤ lam / (m * n : ℕ) * ∑ j' ∈ Finset.univ.filter (fun j' => grpOf j' ≠ grpOf j),
            4 * C * (r ^ 3)⁻¹ * Ξ ^ 2 := by
          gcongr
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ ≤ lam / (m * n : ℕ) * ((m * n : ℕ) * (4 * C * (r ^ 3)⁻¹ * Ξ ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      _ = 4 * C * lam * (r ^ 3)⁻¹ * Ξ ^ 2 := by field_simp
  calc _ = ‖((src2Int lam X Ux j).2 - (src2Int lam G Ug j).2) + (lam / (m * n : ℕ)) •
        ∑ j' ∈ Finset.univ.filter (fun j' => grpOf j' ≠ grpOf j),
          D2 ((X j).1 - (X j').1) ![(Ux j).1 - (Ux j').1, (Ux j).1 - (Ux j').1]‖ := by
        congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hint hext)

end Src

/-- **Fiv5d-2 (E2 at the source inputs, l.6582-6590).** `var2_bound` with `Sx = src2 lam x ξ`, `Sg = src2Int lam g ζ`
(`ξ`, `ζ` the exact and isolated first variations), all numerical premises discharged from eq:motion (`a`), eq:logcrude
for `ζ` and `ω` (`c N²`), the E1 output (`E`), the barrier `hMt`, the external separation `r` and `max |ξ| ≤ Ξ`.
`A₁ = C₀ c N² a (1 + K)`, `A₂ = C₀ ((c²N⁴a + cN²E + E²T²/ρmin)(1 + K) + λ r⁻³ Ξ²)`, `L = 6 λ r⁻²`. -/
theorem var2_bound_logcrude :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {m n : ℕ} {lam T a c Nn r Z₂ K ρmin E Ξ : ℝ}, 0 < lam → 0 ≤ a → 0 ≤ c → 0 < r →
      0 ≤ Z₂ → 0 ≤ K → 0 ≤ E → ∀ {τ₀ : Fin n → ℝ}, (∀ i, 0 < τ₀ i) → 0 < ρmin →
      ∀ {x g ξ ζ χ ω : ℝ → Config d (m * n)}, χ 0 = ω 0 →
      (∀ t ∈ Icc 0 T, NoCollision (x t)) → (∀ t ∈ Icc 0 T, IntNoColl (g t)) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt χ
        (fderiv ℝ (odeField 0 lam) (x t) (χ t) + src2 lam (x t) (ξ t)) (Icc 0 T) t) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt ω
        (fderiv ℝ (intField 0 lam) (g t) (ω t) + src2Int lam (g t) (ζ t)) (Icc 0 T) t) →
      ∀ {ρ : Fin n → ℝ → ℝ}, (∀ i, ∀ t ∈ Icc 0 T, ρmin ≤ ρ i t) →
      (∀ t ∈ Icc 0 T, ∀ j j', j' ≠ j → grpOf j' = grpOf j → ρ (grpOf j) t ≤ ‖(g t j).1 - (g t j').1‖) →
      (∀ t ∈ Icc 0 T, ∀ j, ‖(x t j).1 - (g t j).1‖ ≤ a * t ^ 2) →
      (∀ i, ∀ t ∈ Icc 0 T, 4 * (a * t ^ 2) ≤ ρ i t) →
      (∀ i, ∀ t ∈ Icc 0 T, t ^ 2 * Mint 0 lam m (m * n) (ρ i t) ≤
        1 / 4 + K * t ^ 2 * τ₀ i ^ 2 / (τ₀ i ^ 2 + t ^ 2) ^ 2) →
      6 * lam * (r ^ 2)⁻¹ * T ^ 2 * Real.exp (K / 2) ≤ 1 / 4 →
      (∀ t ∈ Icc 0 T, ∀ j j', j' ≠ j → grpOf j' = grpOf j →
        ‖(ζ t j).1 - (ζ t j').1‖ ≤ c * Nn ^ 2 * ‖(g t j).1 - (g t j').1‖) →
      (∀ t ∈ Icc 0 T, ∀ j j', j' ≠ j → grpOf j' = grpOf j →
        ‖(ω t j).1 - (ω t j').1‖ ≤ c * Nn ^ 2 * ‖(g t j).1 - (g t j').1‖) →
      (∀ t ∈ Icc 0 T, ∀ j j', grpOf j' ≠ grpOf j → r ≤ ‖(x t j).1 - (x t j').1‖) →
      (∀ t ∈ Icc 0 T, ∀ k, ‖(ω t k).1‖ ≤ Z₂) →
      (∀ t ∈ Icc 0 T, ∀ j, ‖(ξ t j).1 - (ζ t j).1‖ ≤ E * t ^ 2) →
      (∀ t ∈ Icc 0 T, ∀ k, ‖(ξ t k).1‖ ≤ Ξ) →
      ∀ t ∈ Icc 0 T, ∀ j,
        ‖(χ t j).1 - (ω t j).1‖ ≤
          2 * (C₀ * c * Nn ^ 2 * a * (1 + K) +
            C₀ * ((c ^ 2 * Nn ^ 4 * a + c * Nn ^ 2 * E + E ^ 2 * T ^ 2 / ρmin) * (1 + K) +
              lam * (r ^ 3)⁻¹ * Ξ ^ 2) + 6 * lam * (r ^ 2)⁻¹ * Z₂) * Real.exp (K / 2) * t ^ 2 ∧
        ‖(χ t j).2 - (ω t j).2‖ ≤
          2 * (C₀ * c * Nn ^ 2 * a * (1 + K) +
            C₀ * ((c ^ 2 * Nn ^ 4 * a + c * Nn ^ 2 * E + E ^ 2 * T ^ 2 / ρmin) * (1 + K) +
              lam * (r ^ 3)⁻¹ * Ξ ^ 2) + 6 * lam * (r ^ 2)⁻¹ * Z₂) * Real.exp (K / 2) * t := by
  obtain ⟨C, hC0, hC⟩ := exists_kZero_bounds (d := d)
  refine ⟨4 * C, by positivity, ?_⟩
  intro m n lam T a c Nn r Z₂ K ρmin E Ξ hlam ha hc hr hZ₂ hK hE τ₀ hτ₀ hρmin x g ξ ζ χ ω hχ0 hxNC hgNC
    hχ hω ρ hρ hρg hxg hsmall hMt hLT hcrudeζ hcrudeω hsep hωb hU hΞ
  have hρ0 : ∀ i, ∀ t ∈ Icc 0 T, 0 < ρ i t := fun i t ht => hρmin.trans_le (hρ i t ht)
  have hQ0 : 0 ≤ c ^ 2 * Nn ^ 4 * a + c * Nn ^ 2 * E + E ^ 2 * T ^ 2 / ρmin := by positivity
  have hA₁ : 0 ≤ 4 * C * c * Nn ^ 2 * a * (1 + K) := by positivity
  have hA₂ : 0 ≤ 4 * C * ((c ^ 2 * Nn ^ 4 * a + c * Nn ^ 2 * E + E ^ 2 * T ^ 2 / ρmin) * (1 + K) +
      lam * (r ^ 3)⁻¹ * Ξ ^ 2) := by positivity
  refine var2_bound (A₁ := 4 * C * c * Nn ^ 2 * a * (1 + K))
    (A₂ := 4 * C * ((c ^ 2 * Nn ^ 4 * a + c * Nn ^ 2 * E + E ^ 2 * T ^ 2 / ρmin) * (1 + K) +
      lam * (r ^ 3)⁻¹ * Ξ ^ 2)) (L := 6 * lam * (r ^ 2)⁻¹) hlam hA₁ hA₂
    (by positivity) hZ₂ hK hτ₀ hρmin hχ0 hxNC hgNC hχ hω (fun _ _ _ => rfl) ?_ hρ ?_ hMt hLT ?_ ?_ hωb
  · -- `hSvel`: exact minus isolated second-order source
    intro t ht j
    have hM := sq_mul_le_of_hMt (hτ₀ (grpOf j)) hK (hMt (grpOf j) t ht)
    refine (src2_sub_le hC0 hC hlam.le hc ha hE hr hρmin (hρ (grpOf j) t ht) ht j
      (fun j' hj' hg => hρg t ht j j' hj' hg) (hxg t ht) (hsmall (grpOf j) t ht)
      (fun j' hj' hg => hcrudeζ t ht j j' hj' hg) (hU t ht) (fun j' hj' => hsep t ht j j' hj')
      (hΞ t ht)).trans ?_
    have h0 : 0 ≤ 8 / 3 * C * (c ^ 2 * Nn ^ 4 * a + c * Nn ^ 2 * E + E ^ 2 * T ^ 2 / ρmin) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hM h0
    have h2 : 0 ≤ C * (c ^ 2 * Nn ^ 4 * a + c * Nn ^ 2 * E + E ^ 2 * T ^ 2 / ρmin) * (1 + K) := by positivity
    nlinarith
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
  · -- `hint` with `U := ω`
    intro t ht j
    have hM := sq_mul_le_of_hMt (hτ₀ (grpOf j)) hK (hMt (grpOf j) t ht)
    refine (hint_le_of_logcrude hC0 hC hlam.le hc ha (hρ0 (grpOf j) t ht) j
      (fun j' hj' hg => hρg t ht j j' hj' hg) (hxg t ht) (hsmall (grpOf j) t ht)
      (fun j' hj' hg => hcrudeω t ht j j' hj' hg)).trans ?_
    have h0 : 0 ≤ C * c * Nn ^ 2 * a := by positivity
    have h1 := mul_le_mul_of_nonneg_left hM h0
    have h2 : 0 ≤ C * c * Nn ^ 2 * a * (1 + K) := by positivity
    nlinarith
  · -- `hext` with `U := χ`
    intro t ht j
    exact hext_le_of_sep hlam.le hr j (fun j' hj' => hsep t ht j j' hj')

end KineticRiesz.Impl.LaneG.FailEnt
