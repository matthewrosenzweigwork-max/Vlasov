module

public import KineticRiesz.Impl.LaneA.ThClassWithinGrid
public import KineticRiesz.Impl.LaneA.ThClassQuad

/-!
# th:class TC-18b/c piece 5a (author A): one pair of distinct grids (source l.4641-4762)

For representatives `X, X'` in a compact set with radii `≥ δ`, `b = D(X,X') > 0`, sides `≥ m` with
`1 ≤ c m b` and `|m_i - m_j|_∞ ≤ c m b / 2` (`c` the strip constant of TC-17a):
- `between_pair_le` (1): the deformation part
  `|M_j⁻¹ ∑_{α'} (K_s(X + y_i(α) - O_{α'-α}(X' + y_j(α'))) - K_s(X - O_{α'-α}X'))|_{ρ,0} ≤ C b^{-a-1}(|y_i|_{ρ,0} + |y_j|_{ρ,0})`
  when `C_x (|y_i|_{ρ,0} + |y_j|_{ρ,0}) ≤ b` (TC-17a + TC-17c via `pair_bound`, l.4741-4752);
- `between_pair_le` (2): the quadrature part
  `|M_j⁻¹ ∑_{α'} K_s(X - O_{α'-α}X') - J(X,X')|_{ρ,0} ≤ C b^{-a} ((1 + 2r/(1-r))^q - 1)`, `r = e^{-cmb/2}`
  (`quad_bound`, l.4735-4740);
- `sum_rot_shift`: for two grids with equal sides the shifted cube sum is the unshifted one, so for two ordinary
  grids there is no quadrature error (l.4738-4740).
-/

set_option autoImplicit false

@[expose] public section

open Finset MeasureTheory Set

namespace KineticRiesz.Impl.LaneA.ThClassFb

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA.ThClass
  KineticRiesz.Impl.LaneA.ThClassSubmult KineticRiesz.Impl.LaneA.ThClassTaylor
  KineticRiesz.Impl.LaneA.ThClassBetween KineticRiesz.Impl.LaneA.ThClassQuad
  KineticRiesz.Impl.LaneA.ThClassWithinGrid KineticRiesz.Impl.LaneA.ThClassAliasOp

variable {d q : ℕ}

/-! ### 1. Vector norm versus scalar coordinates -/

theorem norm_le_sum_coord (v : EuclideanSpace ℂ (Fin d)) : ‖v‖ ≤ ∑ e, ‖v.ofLp e‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _

theorem anorm_le_sum_snorm {S : Fin q → ℕ} (ρ : ℝ) (v : GridIdx S → Pos d) :
    anorm ρ 0 v ≤ ∑ e, snorm ρ (fun α => (((v α).ofLp e : ℝ) : ℂ)) := by
  unfold anorm snorm
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [pow_zero, mul_one, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (norm_le_sum_coord _).trans (le_of_eq (Finset.sum_congr rfl fun e _ => ?_))
  rw [sDFT_coord]

/-! ### 2. Equal sides: no quadrature error -/

/-- For grids with equal sides, shifting the angles by a grid angle of the other grid permutes the sum. -/
theorem sum_rot_shift (hq : 2 * q ≤ d) {sideI sideJ : Fin q → ℕ} (hJ : ∀ l, 0 < sideJ l)
    (h : ∀ l, sideI l = sideJ l) (α : GridIdx sideI) (g : (Pos d → Pos d) → Pos d) :
    ∑ α' : GridIdx sideJ, g (planeRotation q hq (gridAngle α' - gridAngle α)) =
      ∑ α' : GridIdx sideJ, g (planeRotation q hq (gridAngle α')) := by
  have : ∀ l, NeZero (sideJ l) := fun l => ⟨(hJ l).ne'⟩
  set α₀ : GridIdx sideJ := fun l => ⟨(α l).val, by rw [← h l]; exact (α l).isLt⟩ with hα₀
  have hg : gridAngle α₀ = gridAngle α := by
    funext l; simp only [gridAngle, hα₀, h l]
  rw [← hg]
  refine (Fintype.sum_equiv (Equiv.addRight α₀) _ _ fun α'' => ?_).symm
  simp only [Equiv.coe_addRight]
  congr 1
  funext z
  symm
  rw [show gridAngle (α'' + α₀) - gridAngle α₀ = -gridAngle α₀ + gridAngle (α'' + α₀) by abel,
    ← rot_comp, rot_gridAngle_add, rot_comp]
  congr 1
  abel

/-! ### 3. The pair bound -/

/-- **One pair of distinct grids** (source l.4641-4762). -/
theorem between_pair_le (hq : 2 * q ≤ d) (hq0 : 0 < q) (s : ℝ) (hs : 0 ≤ s) (hsd : s < (d : ℝ) - 1)
    (hdq : 2 ≤ d - q) (K : Set (Pos d)) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C c Cx : ℝ, 0 < C ∧ 0 < c ∧ 0 < Cx ∧
      ∀ X ∈ K, ∀ X' ∈ K, (∀ l, δ ≤ planeRadius q hq l X) → (∀ l, δ ≤ planeRadius q hq l X') →
      0 < gridDist q hq X X' →
      ∀ (sideI sideJ : Fin q → ℕ) (m : ℕ) (ρ : ℝ), (∀ l, m ≤ sideI l) → (∀ l, m ≤ sideJ l) →
      1 ≤ c * m * gridDist q hq X X' →
      (∀ l, |(sideI l : ℝ) - sideJ l| ≤ c * m * gridDist q hq X X' / 2) → 0 ≤ ρ → ρ ≤ 1 →
      (∀ (yI : GridIdx sideI → Pos d) (yJ : GridIdx sideJ → Pos d),
        Cx * (anorm ρ 0 yI + anorm ρ 0 yJ) ≤ gridDist q hq X X' →
        anorm ρ 0 (fun α : GridIdx sideI => (Fintype.card (GridIdx sideJ) : ℝ)⁻¹ •
          ∑ α' : GridIdx sideJ,
            (rieszForce s (X + yI α - planeRotation q hq (gridAngle α' - gridAngle α) (X' + yJ α')) -
              rieszForce s (X - planeRotation q hq (gridAngle α' - gridAngle α) X'))) ≤
          C * gridDist q hq X X' ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s) - 1) *
            (anorm ρ 0 yI + anorm ρ 0 yJ)) ∧
      anorm ρ 0 (fun α : GridIdx sideI => (Fintype.card (GridIdx sideJ) : ℝ)⁻¹ •
          ∑ α' : GridIdx sideJ, rieszForce s (X - planeRotation q hq (gridAngle α' - gridAngle α) X') -
          angAvgForce s q hq X X') ≤
        C * gridDist q hq X X' ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) *
          ((1 + 2 * Real.exp (-(c * m * gridDist q hq X X' / 2)) /
              (1 - Real.exp (-(c * m * gridDist q hq X X' / 2)))) ^ q - 1) := by
  obtain ⟨C₁, c, hC₁, hc, hstrip⟩ := ThClassStrip.tc17a_strip d q s hq hs hsd hdq hq0 K hK δ hδ
  obtain ⟨Cq, hCq, hpair⟩ := pair_bound (d := d) hq0
  obtain ⟨R1, hR1⟩ := hK.isBounded.exists_norm_le
  set R0 : ℝ := max R1 0 with hR0
  have hR00 : 0 ≤ R0 := le_max_right _ _
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  set Cx : ℝ := 8 * d * (8 * R0 + 11) + 2 * R0 + 1 + 2 * C₁ * d with hCx
  set C : ℝ := 2 * d * Cq * C₁ * (C₁ * d) + d * C₁ with hCdef
  refine ⟨C, c, Cx, by positivity, hc, by positivity, ?_⟩
  intro X hX X' hX' hXδ hX'δ hb0 sideI sideJ m ρ hmI hmJ hcmb hside hρ0 hρ1
  set b : ℝ := gridDist q hq X X' with hbdef
  set a : ℝ := ((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s with hadef
  have hXR : ‖X‖ ≤ R0 := (hR1 X hX).trans (le_max_left _ _)
  have hX'R : ‖X'‖ ≤ R0 := (hR1 X' hX').trans (le_max_left _ _)
  have hbrot : ∀ θ, b ≤ ‖X - planeRotation q hq θ X'‖ := fun θ => gridDist_le_dist_rot q hq X X' θ
  have hp : ∀ θ, X - planeRotation q hq θ X' ≠ 0 := fun θ h => by
    have := hbrot θ; rw [h, norm_zero] at this; linarith
  have hb2 : b ≤ 2 * R0 := by
    refine (hbrot 0).trans ?_
    rw [rot_zero]
    exact (norm_sub_le _ _).trans (by linarith)
  have hm1 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hcmb; simp at hcmb; linarith
    · exact h
  have hI : ∀ l, 0 < sideI l := fun l => lt_of_lt_of_le hm1 (hmI l)
  have hba : 0 < b ^ (-a) := Real.rpow_pos_of_pos hb0 _
  -- the TC-17a coefficient bounds, specialized
  have hcoef : ∀ (n : ℕ) (k : Fin q → ℤ),
      ‖((2 * Real.pi) ^ q)⁻¹ • ∫ α in Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi)),
          Real.cos (∑ l, (k l : ℝ) * α l) • Bm s q hq X X' n α‖ +
        ‖((2 * Real.pi) ^ q)⁻¹ • ∫ α in Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi)),
          Real.sin (∑ l, (k l : ℝ) * α l) • Bm s q hq X X' n α‖ ≤
        C₁ * b ^ (-a) * (C₁ / b) ^ n * (n.factorial : ℝ) * Real.exp (-(c * b * ∑ l, ((k l).natAbs : ℝ))) := by
    intro n k
    have h := hstrip X hX X' hX' hXδ hX'δ hb0 n k
    refine h.trans (le_of_eq ?_)
    rw [show -(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s) - (n : ℝ) = -a - n by rw [hadef],
      Real.rpow_sub hb0, Real.rpow_natCast, div_pow, pow_succ]
    field_simp
    rw [hbdef]
    ring_nf
  refine ⟨?_, ?_⟩
  · -- the deformation part
    intro yI yJ hsmall
    set A0 : ℝ := anorm ρ 0 yI + anorm ρ 0 yJ with hA0
    have hA00 : 0 ≤ A0 := add_nonneg (anorm_nonneg _ _ _) (anorm_nonneg _ _ _)
    set r : ℝ := min 1 (b / (8 * d * (8 * R0 + 11))) with hrdef
    have hr1 : r ≤ 1 := min_le_left _ _
    have hrb : r * (8 * ‖X'‖ + 11) ≤ b / (8 * d) := by
      have h1 : r ≤ b / (8 * d * (8 * R0 + 11)) := min_le_right _ _
      have h2 : r * (8 * ‖X'‖ + 11) ≤ b / (8 * d * (8 * R0 + 11)) * (8 * R0 + 11) := by
        have hr0 : 0 ≤ r := le_min (by norm_num) (by positivity)
        calc r * (8 * ‖X'‖ + 11) ≤ r * (8 * R0 + 11) := by gcongr
          _ ≤ _ := by gcongr
      refine h2.trans (le_of_eq ?_)
      field_simp
    have hCxb : A0 ≤ b / Cx := by rw [le_div_iff₀ (by positivity)]; linarith
    have hlt : A0 < r := by
      have hx1 : 0 ≤ 8 * (d : ℝ) * (8 * R0 + 11) := by positivity
      have hx2 : 0 ≤ 2 * C₁ * (d : ℝ) := by positivity
      refine lt_of_le_of_lt hCxb (lt_min ?_ ?_)
      · rw [div_lt_one (by positivity)]; linarith
      · refine div_lt_div_of_pos_left hb0 (by positivity) ?_
        linarith
    have ht : C₁ * d * A0 / b ≤ 1 / 2 := by
      rw [div_le_iff₀ hb0]
      have : A0 * Cx ≤ b := by rw [mul_comm]; exact hsmall
      have h2 : C₁ * d * A0 * 2 ≤ A0 * Cx := by
        have : 2 * C₁ * d ≤ Cx := by rw [hCx]; nlinarith
        nlinarith
      linarith
    have hmain := hpair s hs hq X X' sideI sideJ m b c C₁ (C₁ * b ^ (-a)) r ρ hb0 hbrot hr1 hrb hmI hmJ hc
      hcmb hside hρ0 hρ1 hC₁.le (by positivity) hcoef yI yJ hlt ht
    have hfun : (fun α : GridIdx sideI => (Fintype.card (GridIdx sideJ) : ℝ)⁻¹ •
        ∑ α' : GridIdx sideJ,
          (rieszForce s (X + yI α - planeRotation q hq (gridAngle α' - gridAngle α) (X' + yJ α')) -
            rieszForce s (X - planeRotation q hq (gridAngle α' - gridAngle α) X'))) =
        fun α : GridIdx sideI => (Fintype.card (GridIdx sideJ) : ℝ)⁻¹ •
          ∑ α' : GridIdx sideJ, (Fr s q hq X X' (gridAngle α' - gridAngle α) (yI α, yJ α') -
            Fr s q hq X X' (gridAngle α' - gridAngle α) 0) := by
      funext α
      congr 1
      refine Finset.sum_congr rfl fun α' _ => ?_
      simp only [Fr, Prod.fst_zero, Prod.snd_zero, ThClassWithin.planeRotation_zero_vec, rot_add_vec]
      congr 2 <;> abel
    rw [hfun]
    refine hmain.trans ?_
    rw [Real.rpow_sub_one hb0.ne']
    have hk : 0 ≤ b ^ (-a) / b * A0 := by positivity
    have hCge : 2 * d * Cq * C₁ * (C₁ * d) ≤ C := by
      rw [hCdef]; have : 0 ≤ (d : ℝ) * C₁ := by positivity
      linarith
    calc 2 * d * Cq * (C₁ * b ^ (-a)) * (C₁ * d * A0 / b)
        = 2 * d * Cq * C₁ * (C₁ * d) * (b ^ (-a) / b * A0) := by ring
      _ ≤ C * (b ^ (-a) / b * A0) := mul_le_mul_of_nonneg_right hCge hk
      _ = C * (b ^ (-a) / b) * A0 := by ring
  · -- the quadrature part
    set Q : ℝ := (1 + 2 * Real.exp (-(c * m * b / 2)) / (1 - Real.exp (-(c * m * b / 2)))) ^ q - 1 with hQ
    have hf : Continuous (fun θ : Fin q → ℝ => X - planeRotation q hq θ X') :=
      continuous_const.sub (continuous_planeRotation q hq X')
    have hcK : Continuous (fun θ : Fin q → ℝ => rieszForce s (X - planeRotation q hq θ X')) :=
      continuous_iff_continuousAt.2 fun θ =>
        ContinuousAt.comp (g := rieszForce s) (f := fun θ : Fin q → ℝ => X - planeRotation q hq θ X')
          (contDiffAt_rieszForce s (hp θ) (n := 0)).continuousAt hf.continuousAt
    have hint : Integrable (fun θ : Fin q → ℝ => rieszForce s (X - planeRotation q hq θ X'))
        (volume.restrict (Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi)))) :=
      hcK.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
    have he : ∀ e : Fin d, snorm ρ (fun α : GridIdx sideI =>
        (((((Fintype.card (GridIdx sideJ) : ℝ)⁻¹ •
          ∑ α' : GridIdx sideJ, rieszForce s (X - planeRotation q hq (gridAngle α' - gridAngle α) X') -
          angAvgForce s q hq X X') : Pos d).ofLp e : ℝ) : ℂ)) ≤ C₁ * b ^ (-a) * Q := by
      intro e
      set σ : Fin 0 → Fin d ⊕ Fin d := fun t => Fin.elim0 t with hσ
      set B : (Fin q → ℝ) → ℝ := Bsc s q hq X X' 0 σ e with hB
      have hBval : ∀ θ, B θ = (rieszForce s (X - planeRotation q hq θ X')).ofLp e := by
        intro θ; simp only [hB, Bsc, Bm_zero_apply]
      have hper : ∀ α (l : Fin q), B (Function.update α l (α l + 2 * Real.pi)) = B α :=
        fun α l => Bsc_periodic s q hq X X' 0 σ e α l
      have hJ : UnitAddTorus.mFourierCoeff (Blift B) 0 = (((angAvgForce s q hq X X').ofLp e : ℝ) : ℂ) := by
        rw [mFourierCoeff_Blift_zero B hper]
        congr 1
        unfold angAvgForce
        rw [PiLp.smul_apply, smul_eq_mul]
        congr 1
        simp_rw [hBval]
        exact (EuclideanSpace.proj e : Pos d →L[ℝ] ℝ).integral_comp_comm hint
      have hdec : ∀ k : Fin q → ℤ,
          |((2 * Real.pi) ^ q)⁻¹ * ∫ α in Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi)),
              Real.cos (∑ l, (k l : ℝ) * α l) * B α| +
            |((2 * Real.pi) ^ q)⁻¹ * ∫ α in Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi)),
              Real.sin (∑ l, (k l : ℝ) * α l) * B α| ≤
            C₁ * b ^ (-a) * Real.exp (-(c * b * ∑ l, ((k l).natAbs : ℝ))) := by
        intro k
        have h1 := abs_coeff_Bsc_le s hs q hq X X' hp 0 σ e Real.cos Real.continuous_cos k
        have h2 := abs_coeff_Bsc_le s hs q hq X X' hp 0 σ e Real.sin Real.continuous_sin k
        have h3 := hcoef 0 k
        simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one] at h3
        linarith
      have hq' := quad_bound (m := m) (b := b) (c := c) (CB := C₁ * b ^ (-a)) (ρ := ρ) B hI hmJ hside hc hcmb
        hρ0 hρ1 (continuous_Bsc s hs q hq X X' hp 0 σ e) hper hdec
      rw [hJ] at hq'
      refine le_of_eq_of_le ?_ hq'
      congr 1
      funext α
      simp only [PiLp.sub_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, hBval]
      push_cast
      rfl
    have hQ0 : 0 ≤ Q := by
      have hr : Real.exp (-(c * m * b / 2)) < 1 := Real.exp_lt_one_iff.2 (by
        have : 0 < c * m * b := by linarith
        linarith)
      have h0 : 0 ≤ 2 * Real.exp (-(c * m * b / 2)) / (1 - Real.exp (-(c * m * b / 2))) :=
        div_nonneg (by positivity) (by linarith)
      rw [hQ, sub_nonneg]
      exact one_le_pow₀ (by linarith)
    refine (anorm_le_sum_snorm ρ _).trans ?_
    refine (Finset.sum_le_sum fun e _ => he e).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hCge : (d : ℝ) * C₁ ≤ C := by
      rw [hCdef]; have : 0 ≤ 2 * (d : ℝ) * Cq * C₁ * (C₁ * d) := by positivity
      linarith
    calc (d : ℝ) * (C₁ * b ^ (-a) * Q) = d * C₁ * (b ^ (-a) * Q) := by ring
      _ ≤ C * (b ^ (-a) * Q) := mul_le_mul_of_nonneg_right hCge (by positivity)
      _ = C * b ^ (-a) * Q := by ring

end KineticRiesz.Impl.LaneA.ThClassFb
