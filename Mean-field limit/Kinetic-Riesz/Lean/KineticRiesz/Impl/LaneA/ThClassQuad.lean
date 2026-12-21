module

public import KineticRiesz.Impl.LaneA.ThClassAliasOp
public import KineticRiesz.Impl.LaneA.ThClassSubmult

/-!
# th:class TC-18b/c layer 3 (author A): the quadrature error of a pair of grids (source l.4753-4762)

For a continuous `2π`-periodic `B` with Fourier coefficients `≤ C_B e^{-cb|k|₁}` and grids with
`‖m_I - m_J‖_∞ ≤ cmb/2`, `cmb ≥ 1`, sides of `G_J` at least `m`:
`|α ↦ M_J⁻¹ ∑_{α' ∈ G_J} B(θ(α') - θ(α)) - B̂(0)|_{ρ,0} ≤ C_B((1 + 2r/(1-r))^q - 1)`, `r = e^{-cmb/2}`
(`quad_bound`): only the aliased frequencies `h ≠ 0` remain (`hasSum_Wsc_h` at source frequency `0`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Finset Complex

namespace KineticRiesz.Impl.LaneA.ThClassQuad

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneA.ThClassAliasOp KineticRiesz.Impl.LaneA.ThClassSubmult
  KineticRiesz.Impl.LaneA.ThClassAlias KineticRiesz.Impl.LaneA.ThClassStrip

variable {q : ℕ}

/-- The zero frequency of a grid with positive sides. -/
def k0 {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) : GridIdx S := fun l => ⟨0, hS l⟩

theorem kRep_k0 {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) : kRep (k0 hS) = 0 := by
  funext l; simp [kRep, k0, shortRep]

theorem gJ_k0 {sideJ : Fin q → ℕ} (hJ : ∀ l, 0 < sideJ l) (h : Fin q → ℤ) :
    gJ (k0 hJ) h = fun l => (sideJ l : ℤ) * h l := by
  funext l; simp [gJ, kRep_k0]

/-- The DFT of the averaged kernel is the aliasing coefficient from frequency `0`. -/
theorem sDFT_avg {sideI sideJ : Fin q → ℕ} (hJ : ∀ l, 0 < sideJ l) (B : (Fin q → ℝ) → ℝ) (k' : GridIdx sideI) :
    sDFT (fun α : GridIdx sideI => (Fintype.card (GridIdx sideJ) : ℂ)⁻¹ *
      ∑ α' : GridIdx sideJ, (B (gridAngle α' - gridAngle α) : ℂ)) k' = Wsc B (k0 hJ) k' := by
  unfold sDFT Wsc
  simp only [kRep_k0, gchar_zero, mul_one]

theorem sDFT_const {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) (z : ℂ) (k' : GridIdx S) :
    sDFT (fun _ : GridIdx S => z) k' = z * if ∀ l, (S l : ℤ) ∣ (-kRep k') l then 1 else 0 := by
  unfold sDFT
  rw [← avg_gchar hS, ← Finset.mul_sum]
  ring

theorem mFourierCoeff_Blift_zero (B : (Fin q → ℝ) → ℝ)
    (hper : ∀ α (l : Fin q), B (Function.update α l (α l + 2 * Real.pi)) = B α) :
    UnitAddTorus.mFourierCoeff (Blift B) 0 =
      ((((2 * Real.pi) ^ q)⁻¹ * ∫ α in Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi)), B α : ℝ) : ℂ) := by
  rw [KineticRiesz.Impl.LaneA.ThClassAliasOp.mFourierCoeff_Blift B hper]
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, Complex.ofReal_zero, neg_zero,
    Complex.exp_zero, one_smul]
  rw [integral_complex_ofReal]
  push_cast
  rw [Complex.real_smul]
  push_cast
  rfl

/-- The quadrature error of the grid average (source l.4753-4762). -/
theorem quad_bound {sideI sideJ : Fin q → ℕ} {m : ℕ} {b c CB ρ : ℝ} (B : (Fin q → ℝ) → ℝ)
    (hI : ∀ l, 0 < sideI l) (hmJ : ∀ l, m ≤ sideJ l)
    (hδ : ∀ l, |(sideI l : ℝ) - sideJ l| ≤ c * m * b / 2) (hc : 0 < c) (hcmb : 1 ≤ c * m * b)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hB : Continuous B)
    (hper : ∀ α (l : Fin q), B (Function.update α l (α l + 2 * Real.pi)) = B α)
    (hdec : ∀ k : Fin q → ℤ,
      |((2 * Real.pi) ^ q)⁻¹ * ∫ α in Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi)),
          Real.cos (∑ l, (k l : ℝ) * α l) * B α| +
        |((2 * Real.pi) ^ q)⁻¹ * ∫ α in Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi)),
          Real.sin (∑ l, (k l : ℝ) * α l) * B α| ≤
        CB * Real.exp (-(c * b * ∑ l, ((k l).natAbs : ℝ)))) :
    snorm ρ (fun α : GridIdx sideI => (Fintype.card (GridIdx sideJ) : ℂ)⁻¹ *
        ∑ α' : GridIdx sideJ, (B (gridAngle α' - gridAngle α) : ℂ) - UnitAddTorus.mFourierCoeff (Blift B) 0) ≤
      CB * ((1 + 2 * Real.exp (-(c * m * b / 2)) / (1 - Real.exp (-(c * m * b / 2)))) ^ q - 1) := by
  classical
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hcmb; simp at hcmb; linarith
    · exact h0
  have hJ : ∀ l, 0 < sideJ l := fun l => lt_of_lt_of_le hm (hmJ l)
  have hmb : 0 < (m : ℝ) * b := by
    have : 0 < c * ((m : ℝ) * b) := by nlinarith
    exact pos_of_mul_pos_right this hc.le
  have hb : 0 < b := pos_of_mul_pos_right hmb (Nat.cast_nonneg m)
  have hdec' : ∀ ν, ‖UnitAddTorus.mFourierCoeff (Blift B) ν‖ ≤
      CB * Real.exp (-(c * b * ∑ l, ((ν l).natAbs : ℝ))) :=
    fun ν => (KineticRiesz.Impl.LaneA.ThClassAliasOp.norm_mFourierCoeff_Blift_le B hB hper ν).trans (hdec ν)
  have hCB : 0 ≤ CB := by
    have h0 := (norm_nonneg _).trans (hdec' 0)
    exact nonneg_of_mul_nonneg_left h0 (Real.exp_pos _)
  set rb : ℝ := Real.exp (-(c * b)) with hrb
  have hrb0 : 0 ≤ rb := (Real.exp_pos _).le
  have hrb1 : rb < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hsum : Summable (UnitAddTorus.mFourierCoeff (Blift B)) := by
    have hs0 : Summable fun h : Fin q → ℤ => rb ^ (∑ l, (h l).natAbs) :=
      summable_of_sum_le (fun _ => pow_nonneg hrb0 _) (sum_pow_l1_le hrb0 hrb1)
    refine Summable.of_norm_bounded (hs0.mul_left CB) fun ν => (hdec' ν).trans_eq ?_
    rw [hrb, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring_nf
  set r : ℝ := Real.exp (-(c * m * b / 2)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hs0 : Summable fun h : Fin q → ℤ => r ^ (∑ l, (h l).natAbs) :=
    summable_of_sum_le (fun _ => pow_nonneg hr0 _) (sum_pow_l1_le hr0 hr1)
  set a : (Fin q → ℤ) → ℝ := fun h =>
    if h = 0 then 0 else ‖UnitAddTorus.mFourierCoeff (Blift B) (gJ (k0 hJ) h)‖ with ha
  set P : (Fin q → ℤ) → ℝ := fun h => ∑ l, (((((sideI l : ℤ) - sideJ l) * h l) : ℤ).natAbs : ℝ) with hP
  set Mj : (Fin q → ℤ) → ℝ := fun h => if h = 0 then 0 else CB * r ^ (∑ l, (h l).natAbs) with hMj
  have hMs : Summable Mj := (hs0.mul_left CB).of_nonneg_of_le
    (fun h => by simp only [hMj]; split_ifs <;> positivity)
    (fun h => by simp only [hMj]; split_ifs <;> [positivity; exact le_rfl])
  have hAM : ∀ h, a h * Real.exp (ρ * P h) ≤ Mj h := by
    intro h
    simp only [ha, hMj]
    split_ifs with h0
    · simp
    · have hA := hdec' (gJ (k0 hJ) h)
      have hE := (Real.exp_pos (ρ * P h)).le
      refine (mul_le_mul_of_nonneg_right hA hE).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hCB
      rw [hr, ← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hcoord : ∀ l, -(c * b * (((gJ (k0 hJ) h) l).natAbs : ℝ)) +
          ρ * (((((sideI l : ℤ) - sideJ l) * h l) : ℤ).natAbs : ℝ) ≤
          -(c * m * b / 2) * ((h l).natAbs : ℝ) := by
        intro l
        simp only [gJ_k0, natAbs_cast_real]
        push_cast
        rw [abs_mul, abs_mul]
        have hH : 0 ≤ |(h l : ℝ)| := abs_nonneg _
        have hsJ : (m : ℝ) ≤ |(sideJ l : ℝ)| := by
          rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hmJ l
        have h1 : c * b * ((m : ℝ) * |(h l : ℝ)|) ≤ c * b * (|(sideJ l : ℝ)| * |(h l : ℝ)|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsJ hH) (by positivity)
        have h2 : ρ * (|(sideI l : ℝ) - sideJ l| * |(h l : ℝ)|) ≤ |(sideI l : ℝ) - sideJ l| * |(h l : ℝ)| := by
          have := mul_nonneg (abs_nonneg ((sideI l : ℝ) - sideJ l)) hH
          nlinarith
        have h3 : |(sideI l : ℝ) - sideJ l| * |(h l : ℝ)| ≤ c * m * b / 2 * |(h l : ℝ)| :=
          mul_le_mul_of_nonneg_right (hδ l) hH
        nlinarith
      have hsum' := Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin q))) => hcoord l
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum'
      simp only [Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum'
      rw [hP]
      push_cast
      linarith
  have ha0 : ∀ h, 0 ≤ a h := fun h => by simp only [ha]; split_ifs <;> positivity
  have hP0 : ∀ h, 1 ≤ Real.exp (ρ * P h) := fun h =>
    Real.one_le_exp (mul_nonneg hρ0 (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
  have hAs : Summable fun h => a h * Real.exp (ρ * P h) :=
    hMs.of_nonneg_of_le (fun h => mul_nonneg (ha0 h) (Real.exp_pos _).le) hAM
  have has : Summable a := hAs.of_nonneg_of_le ha0 fun h => le_mul_of_one_le_right (ha0 h) (hP0 h)
  set ind : GridIdx sideI → (Fin q → ℤ) → ℝ := fun k' h =>
    if ∀ l, (sideI l : ℤ) ∣ -(gJ (k0 hJ) h l) - kRep k' l then 1 else 0 with hind
  have hind01 : ∀ k' h, 0 ≤ ind k' h ∧ ind k' h ≤ 1 := by
    intro k' h; simp only [hind]; split_ifs <;> norm_num
  have hgs : ∀ k', Summable fun h => a h * ind k' h := fun k' =>
    has.of_nonneg_of_le (fun h => mul_nonneg (ha0 h) (hind01 k' h).1)
      fun h => mul_le_of_le_one_right (ha0 h) (hind01 k' h).2
  -- the DFT of the error at `k'`
  have hW : ∀ k', ‖sDFT (fun α : GridIdx sideI => (Fintype.card (GridIdx sideJ) : ℂ)⁻¹ *
        ∑ α' : GridIdx sideJ, (B (gridAngle α' - gridAngle α) : ℂ) -
          UnitAddTorus.mFourierCoeff (Blift B) 0) k'‖ ≤ ∑' h, a h * ind k' h := by
    intro k'
    have hH := hasSum_Wsc_h hI hJ B hB hper hsum (k0 hJ) k'
    have hU := hH.update 0 0
    rw [sDFT_sub, sDFT_avg hJ, sDFT_const hI]
    have hz : UnitAddTorus.mFourierCoeff (Blift B) (gJ (k0 hJ) 0) *
        (if ∀ l, (sideI l : ℤ) ∣ -(gJ (k0 hJ) 0 l) - kRep k' l then 1 else 0) =
        UnitAddTorus.mFourierCoeff (Blift B) 0 * (if ∀ l, (sideI l : ℤ) ∣ (-kRep k') l then 1 else 0) := by
      have : gJ (k0 hJ) 0 = 0 := by rw [gJ_k0]; funext l; simp
      simp only [this, Pi.zero_apply, neg_zero, zero_sub, Pi.neg_apply]
    rw [hz] at hU
    have hval : 0 - UnitAddTorus.mFourierCoeff (Blift B) 0 *
        (if ∀ l, (sideI l : ℤ) ∣ (-kRep k') l then 1 else 0) + Wsc B (k0 hJ) k' =
        Wsc B (k0 hJ) k' - UnitAddTorus.mFourierCoeff (Blift B) 0 *
          (if ∀ l, (sideI l : ℤ) ∣ (-kRep k') l then 1 else 0) := by ring
    rw [hval] at hU
    refine hU.norm_le_of_bounded (hgs k').hasSum fun h => ?_
    rcases eq_or_ne h 0 with rfl | h0
    · simp only [Function.update_self, norm_zero, ha, ↓reduceIte, zero_mul, le_refl]
    · rw [Function.update_of_ne h0]
      simp only [ha, h0, ↓reduceIte, hind]
      split_ifs <;> simp
  have hinner : ∀ h, ∑ k' : GridIdx sideI, Real.exp (ρ * freqL1 k') * (a h * ind k' h) ≤
      a h * Real.exp (ρ * P h) := by
    intro h
    have hx := sum_exp_freqL1_ind_le (S := sideI) (fun l => -(gJ (k0 hJ) h l))
      (fun l => ((sideI l : ℤ) - sideJ l) * h l)
      (fun l => ⟨h l, by simp only [gJ_k0]; ring⟩) hρ0
    have e : ∑ k' : GridIdx sideI, Real.exp (ρ * freqL1 k') * (a h * ind k' h) =
        a h * ∑ k' : GridIdx sideI, (if ∀ l, (sideI l : ℤ) ∣ -(gJ (k0 hJ) h l) - kRep k' l
          then Real.exp (ρ * freqL1 k') else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k' _ => ?_
      simp only [hind]
      split_ifs <;> ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hx (ha0 h)
  unfold snorm
  calc ∑ k' : GridIdx sideI, Real.exp (ρ * freqL1 k') * ‖sDFT (fun α : GridIdx sideI =>
        (Fintype.card (GridIdx sideJ) : ℂ)⁻¹ * ∑ α' : GridIdx sideJ, (B (gridAngle α' - gridAngle α) : ℂ) -
          UnitAddTorus.mFourierCoeff (Blift B) 0) k'‖
      ≤ ∑ k' : GridIdx sideI, Real.exp (ρ * freqL1 k') * ∑' h, a h * ind k' h :=
        Finset.sum_le_sum fun k' _ => mul_le_mul_of_nonneg_left (hW k') (Real.exp_pos _).le
    _ = ∑' h, ∑ k' : GridIdx sideI, Real.exp (ρ * freqL1 k') * (a h * ind k' h) := by
        rw [Summable.tsum_finsetSum fun k' _ => (hgs k').mul_left _]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [Summable.tsum_mul_left _ (hgs k')]
    _ ≤ ∑' h, Mj h := by
        refine Summable.tsum_le_tsum (fun h => (hinner h).trans (hAM h)) ?_ hMs
        exact summable_of_sum_le (fun h => Finset.sum_nonneg fun k' _ =>
            mul_nonneg (Real.exp_pos _).le (mul_nonneg (ha0 h) (hind01 k' h).1))
          fun T => (Finset.sum_le_sum fun h _ => (hinner h).trans (hAM h)).trans
            (hMs.sum_le_tsum T fun h _ => by simp only [hMj]; split_ifs <;> positivity)
    _ = CB * ∑' h : Fin q → ℤ, (if h = 0 then 0 else r ^ (∑ l, (h l).natAbs)) := by
        rw [← Summable.tsum_mul_left]
        · refine tsum_congr fun h => ?_
          simp only [hMj]; split_ifs <;> simp
        · exact hs0.of_nonneg_of_le (fun h => by split_ifs <;> positivity)
            (fun h => by split_ifs <;> [positivity; exact le_rfl])
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ hCB
        refine tsum_le_of_sum_le' ?_ (sum_pow_l1_ne_zero_le hr0 hr1)
        have h1 : 1 ≤ 1 + 2 * r / (1 - r) := by
          have : 0 ≤ 2 * r / (1 - r) := div_nonneg (by positivity) (by linarith)
          linarith
        have := one_le_pow₀ (n := q) h1
        linarith

end KineticRiesz.Impl.LaneA.ThClassQuad
