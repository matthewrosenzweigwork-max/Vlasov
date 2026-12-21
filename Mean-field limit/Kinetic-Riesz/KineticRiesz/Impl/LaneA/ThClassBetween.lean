module

public import KineticRiesz.Impl.LaneA.ThClassTaylor
public import KineticRiesz.Impl.LaneA.ThClassAliasOp

/-!
# th:class TC-18b/c layer 2b (author A): the between-grid expansion (source l.4641-4650, l.4692-4752)

For two grids `G_I, G_J` and deformations `y_I, y_J`, the change of the rotated-back pair force
`M_J⁻¹ ∑_{α'} [F_β(y_I(α), y_J(α')) - F_β(0)]`, `β = θ(α') - θ(α)`, satisfies
`|·|_{ρ,0} ≤ 2 C_q A C d² (|y_I|_{ρ,0} + |y_J|_{ρ,0}) / b` (`pair_bound`), given the strip bound
`A (C/b)^n n! e^{-cb|k|₁}` for the Fourier coefficients of `B_n` (TC-17a with `A = C b^{-a}`) and the aliasing
hypotheses of TC-17c. Route: Taylor series in `(u,v)` (`hasSum_taylor`), expansion in the basis `E_τ`
(`multilinear_pair`), TC-17c per scalar coefficient, submultiplicativity for the monomials, geometric sum.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Finset Filter Topology

namespace KineticRiesz.Impl.LaneA.ThClassBetween

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneA.ThClassSubmult KineticRiesz.Impl.LaneA.ThClassTaylor

variable {d q : ℕ}

/-! ### 1. The norm of a pointwise series -/

/-- `y ↦ ŷ(k)` as a real linear map. -/
noncomputable def dftL {S : Fin q → ℕ} (k : GridIdx S) : (GridIdx S → Pos d) →ₗ[ℝ] EuclideanSpace ℂ (Fin d) where
  toFun y := gridDFT y k
  map_add' v w := gDFT_add v w k
  map_smul' a v := by
    rw [RingHom.id_apply, ← Complex.coe_smul]
    exact gDFT_smul a v k

theorem continuous_anorm {S : Fin q → ℕ} (ρ : ℝ) (j : ℕ) :
    Continuous (fun v : GridIdx S → Pos d => anorm ρ j v) := by
  unfold anorm
  refine continuous_finsetSum _ fun k _ => continuous_const.mul ?_
  exact (LinearMap.continuous_of_finiteDimensional (dftL (d := d) k)).norm

theorem anorm_zero {S : Fin q → ℕ} (ρ : ℝ) (j : ℕ) : anorm ρ j (0 : GridIdx S → Pos d) = 0 := by
  unfold anorm
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [show (0 : GridIdx S → Pos d) = fun _ => 0 from rfl, gDFT_zero, norm_zero, mul_zero]

theorem anorm_le_of_hasSum {S : Fin q → ℕ} (ρ : ℝ) (g : ℕ → GridIdx S → Pos d) (G : GridIdx S → Pos d)
    (hg : ∀ α, HasSum (fun n => g n α) (G α)) (c : ℕ → ℝ) (hc : ∀ n, anorm ρ 0 (g n) ≤ c n)
    (hcs : Summable c) : anorm ρ 0 G ≤ ∑' n, c n := by
  have hG : HasSum g G := Pi.hasSum.2 hg
  have ht := hG.tendsto_sum_nat
  have h1 : Tendsto (fun N => anorm ρ 0 (G - ∑ i ∈ range N, g i)) atTop (𝓝 0) := by
    have h2 := ((continuous_anorm (S := S) (d := d) ρ 0).tendsto (G - G)).comp
      ((tendsto_const_nhds (x := G)).sub ht)
    simpa [Function.comp_def, anorm_zero] using h2
  have hbound : ∀ N, anorm ρ 0 G ≤ anorm ρ 0 (G - ∑ i ∈ range N, g i) + ∑' n, c n := by
    intro N
    have e : G = fun α => (G - ∑ i ∈ range N, g i) α + ∑ i ∈ range N, g i α := by
      funext α; simp
    calc anorm ρ 0 G = anorm ρ 0 (fun α => (G - ∑ i ∈ range N, g i) α + ∑ i ∈ range N, g i α) := by
          rw [← e]
      _ ≤ anorm ρ 0 (G - ∑ i ∈ range N, g i) + anorm ρ 0 (fun α => ∑ i ∈ range N, g i α) :=
          anorm_add_le ρ 0 _ _
      _ ≤ anorm ρ 0 (G - ∑ i ∈ range N, g i) + ∑ i ∈ range N, c i := by
          gcongr
          exact (anorm_sum_le ρ 0 _ g).trans (Finset.sum_le_sum fun i _ => hc i)
      _ ≤ _ := by
          gcongr
          exact hcs.sum_le_tsum _ fun i _ => (anorm_nonneg ρ 0 (g i)).trans (hc i)
  have h3 : Tendsto (fun N => anorm ρ 0 (G - ∑ i ∈ range N, g i) + ∑' n, c n) atTop
      (𝓝 (0 + ∑' n, c n)) := h1.add tendsto_const_nhds
  rw [zero_add] at h3
  exact ge_of_tendsto' h3 hbound

/-! ### 2. Expansion in the basis `E_τ` -/

/-- The factor of `u` in the coefficient of `E_τ`. -/
noncomputable def uc : Fin d ⊕ Fin d → Pos d → ℝ := Sum.elim (fun c u => u.ofLp c) (fun _ _ => 1)

/-- The factor of `v` in the coefficient of `E_τ`. -/
noncomputable def vc : Fin d ⊕ Fin d → Pos d → ℝ := Sum.elim (fun _ _ => 1) (fun c v => v.ofLp c)

theorem pair_eq_sum (u v : Pos d) : ((u, v) : Pos d × Pos d) = ∑ τ, (uc τ u * vc τ v) • Eb τ := by
  rw [Fintype.sum_sum_type]
  simp only [uc, vc, Eb, Sum.elim_inl, Sum.elim_inr, mul_one, one_mul]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero, add_zero]
    exact sum_coord_eb u
  · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero, zero_add]
    exact sum_coord_eb v

theorem multilinear_pair {n : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin n => Pos d × Pos d) (Pos d))
    (u v : Pos d) :
    T (fun _ => (u, v)) = ∑ σ : Fin n → Fin d ⊕ Fin d,
      ((∏ t, uc (σ t) u) * (∏ t, vc (σ t) v)) • T (fun t => Eb (σ t)) := by
  classical
  conv_lhs => rw [show (fun _ : Fin n => ((u, v) : Pos d × Pos d)) =
    fun _ => ∑ τ, (uc τ u * vc τ v) • Eb τ from funext fun _ => pair_eq_sum u v]
  rw [ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, Finset.prod_mul_distrib]

/-- The monomial factors. -/
noncomputable def Uf {S : Fin q → ℕ} {n : ℕ} (y : GridIdx S → Pos d) (σ : Fin n → Fin d ⊕ Fin d)
    (α : GridIdx S) : ℝ := ∏ t, uc (σ t) (y α)

noncomputable def Vf {S : Fin q → ℕ} {n : ℕ} (y : GridIdx S → Pos d) (σ : Fin n → Fin d ⊕ Fin d)
    (α : GridIdx S) : ℝ := ∏ t, vc (σ t) (y α)

/-- The `n`-th Taylor term of the rotated-back pair force. -/
noncomputable def term (s : ℝ) (hq : 2 * q ≤ d) (x x' : Pos d) {sideI sideJ : Fin q → ℕ}
    (yI : GridIdx sideI → Pos d) (yJ : GridIdx sideJ → Pos d) (n : ℕ) (α : GridIdx sideI) : Pos d :=
  (Fintype.card (GridIdx sideJ) : ℝ)⁻¹ • ∑ α', ((n.factorial : ℝ))⁻¹ •
    Bm s q hq x x' n (gridAngle α' - gridAngle α) (fun _ => (yI α, yJ α'))

/-- The aliased piece for `(σ, e)`. -/
noncomputable def Wf (s : ℝ) (hq : 2 * q ≤ d) (x x' : Pos d) {sideI sideJ : Fin q → ℕ}
    (yJ : GridIdx sideJ → Pos d) {n : ℕ} (σ : Fin n → Fin d ⊕ Fin d) (e : Fin d) (α : GridIdx sideI) : Pos d :=
  ((n.factorial : ℝ))⁻¹ • ((Fintype.card (GridIdx sideJ) : ℝ)⁻¹ • ∑ α',
    Bsc s q hq x x' n σ e (gridAngle α' - gridAngle α) • (Vf yJ σ α' • eb e))

theorem term_expand (s : ℝ) (hq : 2 * q ≤ d) (x x' : Pos d) {sideI sideJ : Fin q → ℕ}
    (yI : GridIdx sideI → Pos d) (yJ : GridIdx sideJ → Pos d) (n : ℕ) (α : GridIdx sideI) :
    term s hq x x' yI yJ n α = ∑ σ : Fin n → Fin d ⊕ Fin d, ∑ e, Uf yI σ α • Wf s hq x x' yJ σ e α := by
  have hB : ∀ β σ, Bm s q hq x x' n β (fun t => Eb (σ t)) = ∑ e, Bsc s q hq x x' n σ e β • eb e :=
    fun β σ => sum_coord_eb _
  simp only [term, Wf, multilinear_pair, hB, Uf, Vf, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun α' _ => ?_
  congr 1
  ring

/-! ### 3. Norms of the monomial factors -/

theorem snorm_Uf_le {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) {ρ : ℝ} (hρ : 0 ≤ ρ) {n : ℕ}
    (y : GridIdx S → Pos d) (σ : Fin n → Fin d ⊕ Fin d) :
    snorm ρ (fun α => (Uf y σ α : ℂ)) ≤ ∏ t, Sum.elim (fun _ => anorm ρ 0 y) (fun _ => 1) (σ t) := by
  have h := snorm_prod_le hS hρ Finset.univ (fun t α => ((uc (σ t) (y α) : ℝ) : ℂ))
  simp only [← Complex.ofReal_prod] at h
  refine h.trans (Finset.prod_le_prod₀ (fun _ _ => snorm_nonneg _ _) fun t _ => ?_)
  generalize σ t = τ
  rcases τ with c | c
  · simpa [uc] using snorm_coord_le ρ y c
  · simpa [uc] using snorm_one_le hS hρ

theorem snorm_Vf_le {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) {ρ : ℝ} (hρ : 0 ≤ ρ) {n : ℕ}
    (y : GridIdx S → Pos d) (σ : Fin n → Fin d ⊕ Fin d) :
    snorm ρ (fun α => (Vf y σ α : ℂ)) ≤ ∏ t, Sum.elim (fun _ => 1) (fun _ => anorm ρ 0 y) (σ t) := by
  have h := snorm_prod_le hS hρ Finset.univ (fun t α => ((vc (σ t) (y α) : ℝ) : ℂ))
  simp only [← Complex.ofReal_prod] at h
  refine h.trans (Finset.prod_le_prod₀ (fun _ _ => snorm_nonneg _ _) fun t _ => ?_)
  generalize σ t = τ
  rcases τ with c | c
  · simpa [vc] using snorm_one_le hS hρ
  · simpa [vc] using snorm_coord_le ρ y c

theorem sum_prod_elim (n : ℕ) (a b : ℝ) :
    ∑ σ : Fin n → Fin d ⊕ Fin d, (∏ t, Sum.elim (fun _ => a) (fun _ => 1) (σ t)) *
      (∏ t, Sum.elim (fun _ => 1) (fun _ => b) (σ t)) = ((d : ℝ) * a + d * b) ^ n := by
  have h : ∀ τ : Fin d ⊕ Fin d, Sum.elim (fun _ => a) (fun _ => 1) τ * Sum.elim (fun _ => (1 : ℝ)) (fun _ => b) τ =
      Sum.elim (fun _ => a) (fun _ => b) τ := by
    rintro (c | c) <;> simp
  simp only [← Finset.prod_mul_distrib, h]
  have h2 : ((d : ℝ) * a + d * b) = ∑ τ : Fin d ⊕ Fin d, Sum.elim (fun _ => a) (fun _ => b) τ := by
    rw [Fintype.sum_sum_type]; simp
  rw [h2, ← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]

/-! ### 4. The bound for one Taylor term -/

/-- The aliasing property of TC-17c, specialized to two grids (an internal hypothesis, discharged by
`tc17c_aliasOp` in `pair_bound`). -/
def AliasProp (ρ c b Cq : ℝ) (sideI sideJ : Fin q → ℕ) : Prop :=
  ∀ (B : (Fin q → ℝ) → ℝ) (CB : ℝ), Continuous B →
    (∀ α (l : Fin q), B (Function.update α l (α l + 2 * Real.pi)) = B α) →
    (∀ k : Fin q → ℤ,
      |((2 * Real.pi) ^ q)⁻¹ * ∫ α in Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi)),
          Real.cos (∑ l, (k l : ℝ) * α l) * B α| +
        |((2 * Real.pi) ^ q)⁻¹ * ∫ α in Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi)),
          Real.sin (∑ l, (k l : ℝ) * α l) * B α| ≤
        CB * Real.exp (-(c * b * ∑ l, ((k l).natAbs : ℝ)))) →
    ∀ u : GridIdx sideJ → Pos d,
      anorm ρ 0 (fun α : GridIdx sideI => (Fintype.card (GridIdx sideJ) : ℝ)⁻¹ •
        ∑ α' : GridIdx sideJ, B (gridAngle α' - gridAngle α) • u α') ≤ Cq * CB * anorm ρ 0 u

theorem term_bound (s : ℝ) (hs : 0 ≤ s) (hq : 2 * q ≤ d) (x x' : Pos d) {sideI sideJ : Fin q → ℕ}
    (hI : ∀ l, 0 < sideI l) (hJ : ∀ l, 0 < sideJ l) {ρ c b Cq A C : ℝ} (hρ : 0 ≤ ρ) (hCq : 0 ≤ Cq)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hb : 0 < b)
    (hp : ∀ β, x - planeRotation q hq β x' ≠ 0) (hal : AliasProp (d := d) ρ c b Cq sideI sideJ)
    (hstrip : ∀ (n : ℕ) (k : Fin q → ℤ),
      ‖((2 * Real.pi) ^ q)⁻¹ • ∫ α in Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi)),
          Real.cos (∑ l, (k l : ℝ) * α l) • Bm s q hq x x' n α‖ +
        ‖((2 * Real.pi) ^ q)⁻¹ • ∫ α in Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi)),
          Real.sin (∑ l, (k l : ℝ) * α l) • Bm s q hq x x' n α‖ ≤
        A * (C / b) ^ n * (n.factorial : ℝ) * Real.exp (-(c * b * ∑ l, ((k l).natAbs : ℝ))))
    (yI : GridIdx sideI → Pos d) (yJ : GridIdx sideJ → Pos d) (n : ℕ) :
    anorm ρ 0 (term s hq x x' yI yJ n) ≤
      d * Cq * A * (C * d * (anorm ρ 0 yI + anorm ρ 0 yJ) / b) ^ n := by
  have hW : ∀ (σ : Fin n → Fin d ⊕ Fin d) (e : Fin d), anorm ρ 0 (Wf s hq x x' yJ σ e (sideI := sideI)) ≤
      Cq * A * (C / b) ^ n * snorm ρ (fun α => (Vf yJ σ α : ℂ)) := by
    intro σ e
    have hB := hal (Bsc s q hq x x' n σ e) (A * (C / b) ^ n * (n.factorial : ℝ))
      (continuous_Bsc s hs q hq x x' hp n σ e) (fun α l => Bsc_periodic s q hq x x' n σ e α l)
      (fun k => (add_le_add
        (abs_coeff_Bsc_le s hs q hq x x' hp n σ e Real.cos Real.continuous_cos k)
        (abs_coeff_Bsc_le s hs q hq x x' hp n σ e Real.sin Real.continuous_sin k)).trans (hstrip n k))
      (fun α' => Vf yJ σ α' • eb e)
    have hu := anorm_smul_const_le hJ hρ (Vf yJ σ) (eb e)
    rw [norm_eb, mul_one] at hu
    have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    unfold Wf
    rw [anorm_smul, abs_of_nonneg (inv_nonneg.2 hfac.le)]
    calc ((n.factorial : ℝ))⁻¹ * anorm ρ 0 (fun α : GridIdx sideI => (Fintype.card (GridIdx sideJ) : ℝ)⁻¹ •
          ∑ α', Bsc s q hq x x' n σ e (gridAngle α' - gridAngle α) • (Vf yJ σ α' • eb e))
        ≤ ((n.factorial : ℝ))⁻¹ * (Cq * (A * (C / b) ^ n * (n.factorial : ℝ)) *
            snorm ρ (fun α => (Vf yJ σ α : ℂ))) := by
          gcongr
          exact hB.trans (mul_le_mul_of_nonneg_left hu (by positivity))
      _ = _ := by field_simp
  have hexp := term_expand s hq x x' yI yJ n
  rw [show term s hq x x' yI yJ n = fun α => ∑ σ : Fin n → Fin d ⊕ Fin d, ∑ e, Uf yI σ α •
      Wf s hq x x' yJ σ e α from funext hexp]
  refine (anorm_sum_le ρ 0 _ _).trans ?_
  calc ∑ σ : Fin n → Fin d ⊕ Fin d, anorm ρ 0 (fun α => ∑ e, Uf yI σ α • Wf s hq x x' yJ σ e α)
      ≤ ∑ σ : Fin n → Fin d ⊕ Fin d, ∑ _e : Fin d, snorm ρ (fun α => (Uf yI σ α : ℂ)) *
          (Cq * A * (C / b) ^ n * snorm ρ (fun α => (Vf yJ σ α : ℂ))) := by
        refine Finset.sum_le_sum fun σ _ => (anorm_sum_le ρ 0 _ _).trans (Finset.sum_le_sum fun e _ => ?_)
        exact (anorm_smul_le hI hρ _ _).trans
          (mul_le_mul_of_nonneg_left (hW σ e) (snorm_nonneg _ _))
    _ = d * Cq * A * (C / b) ^ n * ∑ σ : Fin n → Fin d ⊕ Fin d,
          snorm ρ (fun α => (Uf yI σ α : ℂ)) * snorm ρ (fun α => (Vf yJ σ α : ℂ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ d * Cq * A * (C / b) ^ n * ((d : ℝ) * anorm ρ 0 yI + d * anorm ρ 0 yJ) ^ n := by
        gcongr
        rw [← sum_prod_elim]
        exact Finset.sum_le_sum fun σ _ => mul_le_mul (snorm_Uf_le hI hρ yI σ) (snorm_Vf_le hJ hρ yJ σ)
          (snorm_nonneg _ _) (Finset.prod_nonneg fun t _ => by
            generalize σ t = τ; rcases τ with c | c <;> simp [anorm_nonneg])
    _ = _ := by
        rw [mul_assoc ((d : ℝ) * Cq * A), ← mul_pow]
        congr 2
        field_simp

/-! ### 5. The pair bound -/

theorem Fr_zero (s : ℝ) (hq : 2 * q ≤ d) (x x' : Pos d) (α : Fin q → ℝ) :
    Fr s q hq x x' α 0 = rieszForce s (x - planeRotation q hq α x') := by
  have h0 : planeRotation q hq α 0 = 0 := by
    ext i; simp only [planeRotation, PiLp.toLp_apply, WithLp.ofLp_zero, Pi.zero_apply]; split_ifs <;> simp
  simp [Fr, h0]

theorem term_zero (s : ℝ) (hq : 2 * q ≤ d) (x x' : Pos d) {sideI sideJ : Fin q → ℕ}
    (yI : GridIdx sideI → Pos d) (yJ : GridIdx sideJ → Pos d) (α : GridIdx sideI) :
    term s hq x x' yI yJ 0 α = (Fintype.card (GridIdx sideJ) : ℝ)⁻¹ •
      ∑ α' : GridIdx sideJ, Fr s q hq x x' (gridAngle α' - gridAngle α) 0 := by
  simp only [term, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Bm_zero_apply, Fr_zero]

/-- Between-grid bound for one pair (source l.4742-4752): the change of the rotated-back pair force under the
deformations is `≤ 2 d C_q A t`, `t = C d (|y_I|_{ρ,0} + |y_J|_{ρ,0}) / b ≤ 1/2`. -/
theorem pair_bound (hq0 : 0 < q) : ∃ Cq : ℝ, 0 < Cq ∧
    ∀ (s : ℝ), 0 ≤ s → ∀ (hq : 2 * q ≤ d) (x x' : Pos d) (sideI sideJ : Fin q → ℕ) (m : ℕ)
      (b c C A r ρ : ℝ), 0 < b → (∀ β, b ≤ ‖x - planeRotation q hq β x'‖) → r ≤ 1 →
      r * (8 * ‖x'‖ + 11) ≤ b / (8 * d) → (∀ l, m ≤ sideI l) → (∀ l, m ≤ sideJ l) → 0 < c →
      1 ≤ c * m * b → (∀ l, |(sideI l : ℝ) - sideJ l| ≤ c * m * b / 2) → 0 ≤ ρ → ρ ≤ 1 → 0 ≤ C → 0 ≤ A →
      (∀ (n : ℕ) (k : Fin q → ℤ),
        ‖((2 * Real.pi) ^ q)⁻¹ • ∫ α in Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi)),
            Real.cos (∑ l, (k l : ℝ) * α l) • Bm s q hq x x' n α‖ +
          ‖((2 * Real.pi) ^ q)⁻¹ • ∫ α in Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi)),
            Real.sin (∑ l, (k l : ℝ) * α l) • Bm s q hq x x' n α‖ ≤
          A * (C / b) ^ n * (n.factorial : ℝ) * Real.exp (-(c * b * ∑ l, ((k l).natAbs : ℝ)))) →
      ∀ (yI : GridIdx sideI → Pos d) (yJ : GridIdx sideJ → Pos d),
        anorm ρ 0 yI + anorm ρ 0 yJ < r → C * d * (anorm ρ 0 yI + anorm ρ 0 yJ) / b ≤ 1 / 2 →
        anorm ρ 0 (fun α : GridIdx sideI => (Fintype.card (GridIdx sideJ) : ℝ)⁻¹ •
          ∑ α' : GridIdx sideJ, (Fr s q hq x x' (gridAngle α' - gridAngle α) (yI α, yJ α') -
            Fr s q hq x x' (gridAngle α' - gridAngle α) 0)) ≤
          2 * d * Cq * A * (C * d * (anorm ρ 0 yI + anorm ρ 0 yJ) / b) := by
  obtain ⟨Cq, hCq0, hCq⟩ := KineticRiesz.Impl.LaneA.ThClassAliasOp.tc17c_aliasOp d q hq0
  refine ⟨Cq, hCq0, ?_⟩
  intro s hs hq x x' sideI sideJ m b c C A r ρ hb0 hb hr1 hr hmI hmJ hc hcmb hside hρ0 hρ1 hC hA hstrip
    yI yJ hsmall ht
  have hm1 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hcmb; simp at hcmb; linarith
    · exact h
  have hI : ∀ l, 0 < sideI l := fun l => lt_of_lt_of_le hm1 (hmI l)
  have hJ : ∀ l, 0 < sideJ l := fun l => lt_of_lt_of_le hm1 (hmJ l)
  have hp : ∀ β, x - planeRotation q hq β x' ≠ 0 := fun β h => by
    have := hb β; rw [h, norm_zero] at this; linarith
  have hal : AliasProp (d := d) ρ c b Cq sideI sideJ := by
    intro B CB hBc hBper hBcoef u
    have h := hCq sideI sideJ m b c CB ρ B hmI hmJ hc hcmb hρ0 hρ1 hside hBc hBper hBcoef u
    simpa [anorm] using h
  set a := anorm ρ 0 yI + anorm ρ 0 yJ with ha
  set t := C * d * a / b with htdef
  have ht0 : 0 ≤ t := by
    have : 0 ≤ a := add_nonneg (anorm_nonneg _ _ _) (anorm_nonneg _ _ _)
    positivity
  have hT : ∀ (α : GridIdx sideI) (α' : GridIdx sideJ), HasSum (fun n => ((n.factorial : ℝ))⁻¹ •
      Bm s q hq x x' n (gridAngle α' - gridAngle α) (fun _ => (yI α, yJ α')))
      (Fr s q hq x x' (gridAngle α' - gridAngle α) (yI α, yJ α')) := by
    intro α α'
    refine hasSum_taylor s hs q hq x x' _ (hp _) hr1
      (hr.trans (div_le_div_of_nonneg_right (hb _) (by positivity))) _ ?_
    calc ‖(yI α, yJ α')‖ = max ‖yI α‖ ‖yJ α'‖ := Prod.norm_def _
      _ ≤ a := max_le ((norm_le_anorm hI hρ0 yI α).trans (le_add_of_nonneg_right (anorm_nonneg _ _ _)))
          ((norm_le_anorm hJ hρ0 yJ α').trans (le_add_of_nonneg_left (anorm_nonneg _ _ _)))
      _ < r := hsmall
  have hG : ∀ α : GridIdx sideI, HasSum (fun n => term s hq x x' yI yJ (n + 1) α)
      ((Fintype.card (GridIdx sideJ) : ℝ)⁻¹ • ∑ α' : GridIdx sideJ,
        (Fr s q hq x x' (gridAngle α' - gridAngle α) (yI α, yJ α') -
          Fr s q hq x x' (gridAngle α' - gridAngle α) 0)) := by
    intro α
    have h1 : HasSum (fun n => term s hq x x' yI yJ n α) ((Fintype.card (GridIdx sideJ) : ℝ)⁻¹ •
        ∑ α' : GridIdx sideJ, Fr s q hq x x' (gridAngle α' - gridAngle α) (yI α, yJ α')) :=
      (hasSum_sum fun α' _ => hT α α').const_smul _
    have h2 := (hasSum_nat_add_iff' 1).2 h1
    simp only [Finset.range_one, Finset.sum_singleton, term_zero] at h2
    rw [Finset.sum_sub_distrib, smul_sub]
    exact h2
  have hb1 : ∀ n, anorm ρ 0 (term s hq x x' yI yJ (n + 1)) ≤ d * Cq * A * t * t ^ n := by
    intro n
    have := term_bound s hs hq x x' hI hJ hρ0 hCq0.le hA hC hb0 hp hal hstrip yI yJ (n + 1)
    rw [pow_succ'] at this
    linarith
  have hsum : Summable fun n : ℕ => d * Cq * A * t * t ^ n :=
    (summable_geometric_of_lt_one ht0 (by linarith)).mul_left _
  refine (anorm_le_of_hasSum ρ _ _ hG _ hb1 hsum).trans ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one ht0 (by linarith)]
  have h1t : (1 - t)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hk : 0 ≤ (d : ℝ) * Cq * A * t := by positivity
  calc (d : ℝ) * Cq * A * t * (1 - t)⁻¹ ≤ d * Cq * A * t * 2 := mul_le_mul_of_nonneg_left h1t hk
    _ = _ := by rw [htdef]; ring

end KineticRiesz.Impl.LaneA.ThClassBetween
