module

public import KineticRiesz.Impl.LaneA.ThClassPerLift
public import KineticRiesz.Impl.LaneA.ThClassGridChar

/-!
# th:class TC-17c (author A): the aliasing operator on the analytic norm (l.4692-4740)

For `(𝓑u)(α) = M_J⁻¹ ∑_{α'∈G_J} B(θ(α') - θ(α)) u(α')`, `α ∈ G_I`: `|𝓑u|_{ρ,0} ≤ C_q C_B |u|_{ρ,0}`.
The statement of `tc17c_aliasOp` is the TC-17c text of the accepted interface `shared/TC17_19_interface.lean.txt`
(fce11d8c), third `example`, verbatim.

Route (source l.4692-4740): expand `B` in its Fourier series (ThClassPerLift), use orthogonality on both grids
(ThClassGridChar) to get `(𝓑 e^{ik̃·})^(k') = ∑_h B̂(-k̃ + m_J h) 1[k̃ - m_J h ≡ k̃' mod m_I]`, bound the output frequency
by the representative `k̃ + (m_I - m_J)h`, and sum the per-coordinate estimate
`ρ|k̃ + (m_I - m_J)h| - cb|-k̃ + m_J h| ≤ ρ|k̃| + 1/2 - |h|/4`, giving `C_q = e^{q/2}(1 + 2r₀/(1-r₀))^q`, `r₀ = e^{-1/4}`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Complex

namespace KineticRiesz.Impl.LaneA.ThClassAliasOp

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneA.ThClassStrip KineticRiesz.Impl.LaneA.ThClassCube
  KineticRiesz.Impl.LaneA.ThClassAlias

variable {q : ℕ}

/-- The per-coordinate exponent estimate. -/
theorem coord_exp_le {kt h : ℤ} {mI mJ m : ℕ} {b c ρ : ℝ} (hmJ : m ≤ mJ) (hk : 2 * |kt| ≤ (mJ : ℤ))
    (hδ : |(mI : ℝ) - mJ| ≤ c * m * b / 2) (hc : 0 < c) (hcmb : 1 ≤ c * m * b) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ρ * |((kt + ((mI : ℤ) - mJ) * h : ℤ) : ℝ)| - c * b * |((-kt + (mJ : ℤ) * h : ℤ) : ℝ)| ≤
      ρ * |(kt : ℝ)| + 1 / 2 - |(h : ℝ)| / 4 := by
  have hmb : 0 < (m : ℝ) * b := by
    have : 0 < c * ((m : ℝ) * b) := by nlinarith
    exact pos_of_mul_pos_right this hc.le
  have hb : 0 < b := pos_of_mul_pos_right hmb (Nat.cast_nonneg m)
  have hcb : 0 < c * b := mul_pos hc hb
  set K : ℝ := |(kt : ℝ)| with hK
  set H : ℝ := |(h : ℝ)| with hH
  set δ : ℝ := |(mI : ℝ) - mJ| with hδdef
  have hK0 : 0 ≤ K := abs_nonneg _
  have hH0 : 0 ≤ H := abs_nonneg _
  have hδ0 : 0 ≤ δ := abs_nonneg _
  have hA : |((kt + ((mI : ℤ) - mJ) * h : ℤ) : ℝ)| ≤ K + δ * H := by
    push_cast
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
  have hρA : ρ * |((kt + ((mI : ℤ) - mJ) * h : ℤ) : ℝ)| ≤ ρ * K + c * m * b / 2 * H := by
    have h1 : ρ * |((kt + ((mI : ℤ) - mJ) * h : ℤ) : ℝ)| ≤ ρ * K + ρ * (δ * H) := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left hA hρ0
    have h2 : ρ * (δ * H) ≤ δ * H := by nlinarith [mul_nonneg hδ0 hH0]
    have h3 : δ * H ≤ c * m * b / 2 * H := mul_le_mul_of_nonneg_right hδ hH0
    linarith
  have hP0 : 0 ≤ |((-kt + (mJ : ℤ) * h : ℤ) : ℝ)| := abs_nonneg _
  rcases eq_or_ne h 0 with rfl | hh
  · have : H = 0 := by rw [hH]; simp
    rw [this] at hρA
    nlinarith [mul_nonneg hcb.le hP0]
  · have hH1 : 1 ≤ H := by
      rw [hH, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hh
    have hkR : 2 * K ≤ (mJ : ℝ) := by
      rw [hK, ← Int.cast_abs]; exact_mod_cast hk
    have hP : (mJ : ℝ) * H - K ≤ |((-kt + (mJ : ℤ) * h : ℤ) : ℝ)| := by
      push_cast
      have : |(mJ : ℝ) * h| - |(kt : ℝ)| ≤ |-(kt : ℝ) + mJ * h| := by
        have := abs_sub_abs_le_abs_sub ((mJ : ℝ) * h) (kt : ℝ)
        rwa [show (mJ : ℝ) * h - kt = -(kt : ℝ) + mJ * h by ring] at this
      rw [abs_mul, Nat.abs_cast] at this
      linarith
    have hmJR : (m : ℝ) ≤ mJ := by exact_mod_cast hmJ
    have hP2 : (m : ℝ) * (H - 1 / 2) ≤ |((-kt + (mJ : ℤ) * h : ℤ) : ℝ)| := by
      have : (m : ℝ) * (H - 1 / 2) ≤ (mJ : ℝ) * (H - 1 / 2) :=
        mul_le_mul_of_nonneg_right hmJR (by linarith)
      nlinarith
    have hcbP : c * b * ((m : ℝ) * (H - 1 / 2)) ≤ c * b * |((-kt + (mJ : ℤ) * h : ℤ) : ℝ)| :=
      mul_le_mul_of_nonneg_left hP2 hcb.le
    have hfin : c * m * b / 2 * H - c * b * ((m : ℝ) * (H - 1 / 2)) ≤ 1 / 2 - H / 4 := by
      have e : c * m * b / 2 * H - c * b * ((m : ℝ) * (H - 1 / 2)) = -(c * m * b) * (H - 1) / 2 := by ring
      rw [e]
      nlinarith
    linarith

/-- `e^{iν·(θ(α') - θ(α))}` splits into characters of the two grids. -/
theorem exp_diff_eq_gchar {sideI sideJ : Fin q → ℕ} (ν : Fin q → ℤ) (α : GridIdx sideI) (α' : GridIdx sideJ) :
    Complex.exp (I * ∑ l, (((ν l : ℝ) * (gridAngle α' - gridAngle α) l : ℝ) : ℂ)) =
      gchar ν α' * gchar (-ν) α := by
  unfold gchar
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.sub_apply, Pi.neg_apply, Int.cast_neg]
  push_cast
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The orthogonality average as an indicator. -/
theorem avg_gchar {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) (p : Fin q → ℤ) :
    (Fintype.card (GridIdx S) : ℂ)⁻¹ * ∑ α : GridIdx S, gchar p α = if ∀ l, (S l : ℤ) ∣ p l then 1 else 0 := by
  have hM : (Fintype.card (GridIdx S) : ℂ) ≠ 0 := by
    rw [card_gridIdx]; push_cast
    exact Finset.prod_ne_zero_iff.2 fun l _ => by exact_mod_cast (hS l).ne'
  rw [sum_gchar hS]
  split_ifs
  · exact inv_mul_cancel₀ hM
  · exact mul_zero _

/-- The matrix coefficient of the aliasing operator from frequency `k` (on `G_J`) to `k'` (on `G_I`). -/
noncomputable def Wsc {sideI sideJ : Fin q → ℕ} (B : (Fin q → ℝ) → ℝ) (k : GridIdx sideJ) (k' : GridIdx sideI) : ℂ :=
  (Fintype.card (GridIdx sideI) : ℂ)⁻¹ * ∑ α : GridIdx sideI,
    ((Fintype.card (GridIdx sideJ) : ℂ)⁻¹ * ∑ α' : GridIdx sideJ,
      (B (gridAngle α' - gridAngle α) : ℂ) * gchar (kRep k) α') * gchar (-kRep k') α

theorem hasSum_Wsc {sideI sideJ : Fin q → ℕ} (hI : ∀ l, 0 < sideI l) (hJ : ∀ l, 0 < sideJ l)
    (B : (Fin q → ℝ) → ℝ) (hB : Continuous B)
    (hper : ∀ α (l : Fin q), B (Function.update α l (α l + 2 * Real.pi)) = B α)
    (hsum : Summable (UnitAddTorus.mFourierCoeff (Blift B))) (k : GridIdx sideJ) (k' : GridIdx sideI) :
    HasSum (fun ν : Fin q → ℤ => UnitAddTorus.mFourierCoeff (Blift B) ν *
        (if ∀ l, (sideJ l : ℤ) ∣ (ν + kRep k) l then 1 else 0) *
        (if ∀ l, (sideI l : ℤ) ∣ (-ν - kRep k') l then 1 else 0)) (Wsc B k k') := by
  set cI : ℂ := (Fintype.card (GridIdx sideI) : ℂ)⁻¹
  set cJ : ℂ := (Fintype.card (GridIdx sideJ) : ℂ)⁻¹
  set Bh := UnitAddTorus.mFourierCoeff (Blift B)
  have hterm : ∀ (α : GridIdx sideI) (α' : GridIdx sideJ), HasSum (fun ν : Fin q → ℤ =>
      cI * (cJ * (Bh ν * gchar ν α' * gchar (-ν) α * gchar (kRep k) α' * gchar (-kRep k') α)))
      (cI * (cJ * ((B (gridAngle α' - gridAngle α) : ℂ) * gchar (kRep k) α' * gchar (-kRep k') α))) := by
    intro α α'
    have h := hasSum_B B hB hper hsum (gridAngle α' - gridAngle α)
    simp only [exp_diff_eq_gchar] at h
    have h3 := (((h.mul_right (gchar (kRep k) α')).mul_right (gchar (-kRep k') α)).mul_left cJ).mul_left cI
    convert h3 using 1
    funext ν
    ring
  have h2 := hasSum_sum fun α (_ : α ∈ (Finset.univ : Finset (GridIdx sideI))) =>
    hasSum_sum fun α' (_ : α' ∈ (Finset.univ : Finset (GridIdx sideJ))) => hterm α α'
  have hW : Wsc B k k' = ∑ α : GridIdx sideI, ∑ α' : GridIdx sideJ,
      cI * (cJ * ((B (gridAngle α' - gridAngle α) : ℂ) * gchar (kRep k) α' * gchar (-kRep k') α)) := by
    unfold Wsc
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α' _ => ?_
    ring
  rw [hW]
  convert h2 using 1
  funext ν
  rw [← avg_gchar hJ, ← avg_gchar hI, show -ν - kRep k' = -ν + -kRep k' by abel]
  simp only [gchar_add]
  rw [mul_assoc, mul_mul_mul_comm, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun (α' : GridIdx sideJ) _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun (α : GridIdx sideI) _ => ?_
  simp only [cI, cJ]
  ring

/-- The lattice `ν = -k̃ + m_J h` of frequencies surviving orthogonality on `G_J`. -/
def gJ {sideJ : Fin q → ℕ} (k : GridIdx sideJ) (h : Fin q → ℤ) : Fin q → ℤ :=
  fun l => -(kRep k l) + (sideJ l : ℤ) * h l

theorem hasSum_Wsc_h {sideI sideJ : Fin q → ℕ} (hI : ∀ l, 0 < sideI l) (hJ : ∀ l, 0 < sideJ l)
    (B : (Fin q → ℝ) → ℝ) (hB : Continuous B)
    (hper : ∀ α (l : Fin q), B (Function.update α l (α l + 2 * Real.pi)) = B α)
    (hsum : Summable (UnitAddTorus.mFourierCoeff (Blift B))) (k : GridIdx sideJ) (k' : GridIdx sideI) :
    HasSum (fun h : Fin q → ℤ => UnitAddTorus.mFourierCoeff (Blift B) (gJ k h) *
        (if ∀ l, (sideI l : ℤ) ∣ -(gJ k h l) - kRep k' l then 1 else 0)) (Wsc B k k') := by
  classical
  have h0 := hasSum_Wsc hI hJ B hB hper hsum k k'
  have hinj : Function.Injective (gJ k) := by
    intro a b hab
    funext l
    have := congrFun hab l
    simp only [gJ] at this
    have hJl : (sideJ l : ℤ) ≠ 0 := by exact_mod_cast (hJ l).ne'
    exact mul_left_cancel₀ hJl (by linarith)
  have hsupp : ∀ ν ∉ Set.range (gJ k), UnitAddTorus.mFourierCoeff (Blift B) ν *
      (if ∀ l, (sideJ l : ℤ) ∣ (ν + kRep k) l then 1 else 0) *
      (if ∀ l, (sideI l : ℤ) ∣ (-ν - kRep k') l then 1 else 0) = 0 := by
    intro ν hν
    have hnd : ¬ ∀ l, (sideJ l : ℤ) ∣ (ν + kRep k) l := by
      intro hd
      apply hν
      refine ⟨fun l => (hd l).choose, funext fun l => ?_⟩
      have := (hd l).choose_spec
      simp only [Pi.add_apply] at this
      simp only [gJ]
      linarith
    simp only [hnd, ↓reduceIte, mul_zero, zero_mul]
  have h1 := (hinj.hasSum_iff hsupp).2 h0
  convert h1 using 1
  funext h
  simp only [Function.comp_apply]
  have hJd : ∀ l, (sideJ l : ℤ) ∣ (gJ k h + kRep k) l := fun l => ⟨h l, by simp [gJ]⟩
  simp only [hJd, implies_true, ↓reduceIte, mul_one]
  simp only [Pi.sub_apply, Pi.neg_apply]

theorem natAbs_cast_real (n : ℤ) : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

/-- The single-term bound `‖B̂(ν_h)‖ e^{ρ|p_h|₁} ≤ C_B e^{ρ|k|} e^{q/2} r₀^{|h|₁}`. -/
theorem term_le {sideI sideJ : Fin q → ℕ} {m : ℕ} {b c ρ CB A : ℝ} (hmJ : ∀ l, m ≤ sideJ l)
    (hδ : ∀ l, |(sideI l : ℝ) - sideJ l| ≤ c * m * b / 2) (hc : 0 < c) (hcmb : 1 ≤ c * m * b)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hCB : 0 ≤ CB) (k : GridIdx sideJ) (h : Fin q → ℤ)
    (hA : A ≤ CB * Real.exp (-(c * b * ∑ l, ((gJ k h l).natAbs : ℝ)))) :
    A * Real.exp (ρ * ∑ l, (((kRep k l + ((sideI l : ℤ) - sideJ l) * h l) : ℤ).natAbs : ℝ)) ≤
      CB * (Real.exp (ρ * freqL1 k) * Real.exp ((q : ℝ) / 2) *
        Real.exp (-(1 / 4 : ℝ)) ^ (∑ l, (h l).natAbs)) := by
  have hE := (Real.exp_pos (ρ * ∑ l, (((kRep k l + ((sideI l : ℤ) - sideJ l) * h l) : ℤ).natAbs : ℝ))).le
  refine (mul_le_mul_of_nonneg_right hA hE).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hCB
  rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hcoord : ∀ l, ρ * (((kRep k l + ((sideI l : ℤ) - sideJ l) * h l) : ℤ).natAbs : ℝ) -
      c * b * ((gJ k h l).natAbs : ℝ) ≤ ρ * ((kRep k l).natAbs : ℝ) + 1 / 2 - ((h l).natAbs : ℝ) / 4 := by
    intro l
    simp only [natAbs_cast_real, gJ]
    exact coord_exp_le (hmJ l) (two_mul_abs_shortRep_le (sideJ l) (k l)) (hδ l) hc hcmb hρ0 hρ1
  have hsum := Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin q))) => hcoord l
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hf : (freqL1 k : ℝ) = ∑ l, ((kRep k l).natAbs : ℝ) := by
    simp only [freqL1, kRep]; push_cast; rfl
  have hdiv : ∑ x, ((h x).natAbs : ℝ) / 4 = (∑ x, ((h x).natAbs : ℝ)) / 4 := (Finset.sum_div _ _ _).symm
  rw [hf]
  push_cast
  linarith

/-- The scalar claim: `∑_{k'} e^{ρ|k'|} |(𝓑 e_k)^(k')| ≤ C_q C_B e^{ρ|k|}`. -/
theorem sum_Wsc_le {sideI sideJ : Fin q → ℕ} (hI : ∀ l, 0 < sideI l) (hJ : ∀ l, 0 < sideJ l)
    (B : (Fin q → ℝ) → ℝ) (hB : Continuous B)
    (hper : ∀ α (l : Fin q), B (Function.update α l (α l + 2 * Real.pi)) = B α)
    (hsum : Summable (UnitAddTorus.mFourierCoeff (Blift B))) {m : ℕ} {b c ρ CB : ℝ} (hmJ : ∀ l, m ≤ sideJ l)
    (hδ : ∀ l, |(sideI l : ℝ) - sideJ l| ≤ c * m * b / 2) (hc : 0 < c) (hcmb : 1 ≤ c * m * b)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hCB : 0 ≤ CB)
    (hdec : ∀ ν, ‖UnitAddTorus.mFourierCoeff (Blift B) ν‖ ≤ CB * Real.exp (-(c * b * ∑ l, ((ν l).natAbs : ℝ))))
    (k : GridIdx sideJ) :
    ∑ k' : GridIdx sideI, Real.exp (ρ * freqL1 k') * ‖Wsc B k k'‖ ≤
      Real.exp ((q : ℝ) / 2) * (1 + 2 * Real.exp (-(1 / 4 : ℝ)) / (1 - Real.exp (-(1 / 4 : ℝ)))) ^ q * CB *
        Real.exp (ρ * freqL1 k) := by
  classical
  set r₀ : ℝ := Real.exp (-(1 / 4 : ℝ)) with hr₀
  have hr00 : 0 ≤ r₀ := (Real.exp_pos _).le
  have hr01 : r₀ < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hs0 : Summable fun h : Fin q → ℤ => r₀ ^ (∑ l, (h l).natAbs) :=
    summable_of_sum_le (fun _ => pow_nonneg hr00 _) (sum_pow_l1_le hr00 hr01)
  set a : (Fin q → ℤ) → ℝ := fun h => ‖UnitAddTorus.mFourierCoeff (Blift B) (gJ k h)‖ with ha
  set P : (Fin q → ℤ) → ℝ := fun h =>
    ∑ l, (((kRep k l + ((sideI l : ℤ) - sideJ l) * h l) : ℤ).natAbs : ℝ) with hP
  set K0 : ℝ := CB * (Real.exp (ρ * freqL1 k) * Real.exp ((q : ℝ) / 2)) with hK0
  have hK00 : 0 ≤ K0 := by positivity
  set Mj : (Fin q → ℤ) → ℝ := fun h => K0 * r₀ ^ (∑ l, (h l).natAbs) with hMj
  have hMs : Summable Mj := hs0.mul_left K0
  have hAM : ∀ h, a h * Real.exp (ρ * P h) ≤ Mj h := by
    intro h
    have := term_le hmJ hδ hc hcmb hρ0 hρ1 hCB k h (hdec (gJ k h))
    simp only [hMj, hK0]
    linarith [this, show CB * (Real.exp (ρ * freqL1 k) * Real.exp ((q : ℝ) / 2) * r₀ ^ (∑ l, (h l).natAbs)) =
      CB * (Real.exp (ρ * freqL1 k) * Real.exp ((q : ℝ) / 2)) * r₀ ^ (∑ l, (h l).natAbs) by ring]
  have ha0 : ∀ h, 0 ≤ a h := fun h => norm_nonneg _
  have hP0 : ∀ h, 1 ≤ Real.exp (ρ * P h) := fun h =>
    Real.one_le_exp (mul_nonneg hρ0 (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
  have hAs : Summable fun h => a h * Real.exp (ρ * P h) :=
    hMs.of_nonneg_of_le (fun h => mul_nonneg (ha0 h) (Real.exp_pos _).le) hAM
  have has : Summable a := hAs.of_nonneg_of_le ha0 fun h => le_mul_of_one_le_right (ha0 h) (hP0 h)
  set ind : GridIdx sideI → (Fin q → ℤ) → ℝ := fun k' h =>
    if ∀ l, (sideI l : ℤ) ∣ -(gJ k h l) - kRep k' l then 1 else 0 with hind
  have hind01 : ∀ k' h, 0 ≤ ind k' h ∧ ind k' h ≤ 1 := by
    intro k' h; simp only [hind]; split_ifs <;> norm_num
  have hgs : ∀ k', Summable fun h => a h * ind k' h := fun k' =>
    has.of_nonneg_of_le (fun h => mul_nonneg (ha0 h) (hind01 k' h).1)
      fun h => mul_le_of_le_one_right (ha0 h) (hind01 k' h).2
  have hW : ∀ k', ‖Wsc B k k'‖ ≤ ∑' h, a h * ind k' h := by
    intro k'
    refine (hasSum_Wsc_h hI hJ B hB hper hsum k k').norm_le_of_bounded (hgs k').hasSum fun h => ?_
    simp only [ha, hind]
    split_ifs <;> simp
  have hinner : ∀ h, ∑ k' : GridIdx sideI, Real.exp (ρ * freqL1 k') * (a h * ind k' h) ≤
      a h * Real.exp (ρ * P h) := by
    intro h
    have hx := sum_exp_freqL1_ind_le (S := sideI) (fun l => -(gJ k h l))
      (fun l => kRep k l + ((sideI l : ℤ) - sideJ l) * h l)
      (fun l => ⟨h l, by simp only [gJ]; ring⟩) hρ0
    have e : ∑ k' : GridIdx sideI, Real.exp (ρ * freqL1 k') * (a h * ind k' h) =
        a h * ∑ k' : GridIdx sideI, (if ∀ l, (sideI l : ℤ) ∣ -(gJ k h l) - kRep k' l
          then Real.exp (ρ * freqL1 k') else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k' _ => ?_
      simp only [hind]
      split_ifs <;> ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hx (ha0 h)
  calc ∑ k' : GridIdx sideI, Real.exp (ρ * freqL1 k') * ‖Wsc B k k'‖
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
            (hMs.sum_le_tsum T fun h _ => by simp only [hMj]; positivity)
    _ = K0 * ∑' h : Fin q → ℤ, r₀ ^ (∑ l, (h l).natAbs) := Summable.tsum_mul_left _ hs0
    _ ≤ K0 * (1 + 2 * r₀ / (1 - r₀)) ^ q := by
        refine mul_le_mul_of_nonneg_left ?_ hK00
        exact tsum_le_of_sum_le' (by
          have : 0 ≤ 2 * r₀ / (1 - r₀) := div_nonneg (by positivity) (by linarith)
          positivity) (sum_pow_l1_le hr00 hr01)
    _ = _ := by rw [hK0]; ring

/-- The aliasing operator in frequency space: `(𝓑u)^(k') = ∑_k W(k,k') û(k)`. -/
theorem gridDFT_op {d : ℕ} {sideI sideJ : Fin q → ℕ} (hJ : ∀ l, 0 < sideJ l) (B : (Fin q → ℝ) → ℝ)
    (u : GridIdx sideJ → Pos d) (k' : GridIdx sideI) :
    gridDFT (fun α : GridIdx sideI => (Fintype.card (GridIdx sideJ) : ℝ)⁻¹ •
        ∑ α' : GridIdx sideJ, B (gridAngle α' - gridAngle α) • u α') k' =
      ∑ k : GridIdx sideJ, Wsc B k k' • gridDFT u k := by
  refine PiLp.ext fun c => ?_
  rw [gridDFT_apply]
  have hR : (∑ k : GridIdx sideJ, Wsc B k k' • gridDFT u k).ofLp c =
      ∑ k : GridIdx sideJ, Wsc B k k' * (gridDFT u k).ofLp c := by
    simp [Finset.sum_apply]
  rw [hR]
  have hv : ∀ α : GridIdx sideI, ((((Fintype.card (GridIdx sideJ) : ℝ)⁻¹ •
      ∑ α' : GridIdx sideJ, B (gridAngle α' - gridAngle α) • u α').ofLp c : ℝ) : ℂ) =
      (Fintype.card (GridIdx sideJ) : ℂ)⁻¹ *
        ∑ α' : GridIdx sideJ, (B (gridAngle α' - gridAngle α) : ℂ) * (((u α').ofLp c : ℝ) : ℂ) := by
    intro α
    simp [Finset.sum_apply]
  simp only [hv, gridDFT_inv hJ u]
  unfold Wsc
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun (α : GridIdx sideI) _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun (α' : GridIdx sideJ) _ => Finset.sum_congr rfl fun (k : GridIdx sideJ) _ => ?_
  ring

/-- The `q`-dependent constant `C_q = e^{q/2}(1 + 2r₀/(1-r₀))^q`, `r₀ = e^{-1/4}`. -/
noncomputable def cqAlias (q : ℕ) : ℝ :=
  Real.exp ((q : ℝ) / 2) * (1 + 2 * Real.exp (-(1 / 4 : ℝ)) / (1 - Real.exp (-(1 / 4 : ℝ)))) ^ q

theorem cqAlias_pos (q : ℕ) : 0 < cqAlias q := by
  have h1 : Real.exp (-(1 / 4 : ℝ)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have : 0 < 1 + 2 * Real.exp (-(1 / 4 : ℝ)) / (1 - Real.exp (-(1 / 4 : ℝ))) := by
    have : 0 ≤ 2 * Real.exp (-(1 / 4 : ℝ)) / (1 - Real.exp (-(1 / 4 : ℝ))) :=
      div_nonneg (by positivity) (by linarith)
    linarith
  unfold cqAlias
  positivity

/-- TC-17c (l.4692-4740). The statement is the TC-17c text of the accepted interface
`shared/TC17_19_interface.lean.txt` (fce11d8c), third `example`, verbatim. -/
theorem tc17c_aliasOp :
  ∀ (d q : ℕ), 0 < q → ∃ Cq : ℝ, 0 < Cq ∧
    ∀ (sideI sideJ : Fin q → ℕ) (m : ℕ) (b c CB ρ : ℝ) (B : (Fin q → ℝ) → ℝ),
      (∀ l, m ≤ sideI l) → (∀ l, m ≤ sideJ l) → 0 < c → 1 ≤ c * m * b → 0 ≤ ρ → ρ ≤ 1 →
      (∀ l, |(sideI l : ℝ) - sideJ l| ≤ c * m * b / 2) → Continuous B →
      (∀ α (l : Fin q), B (Function.update α l (α l + 2 * Real.pi)) = B α) →
      (∀ k : Fin q → ℤ,
        |((2 * Real.pi) ^ q)⁻¹ * ∫ α in Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi)),
            Real.cos (∑ l, (k l : ℝ) * α l) * B α| +
          |((2 * Real.pi) ^ q)⁻¹ * ∫ α in Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi)),
            Real.sin (∑ l, (k l : ℝ) * α l) * B α| ≤
          CB * Real.exp (-(c * b * ∑ l, ((k l).natAbs : ℝ)))) →
      ∀ u : GridIdx sideJ → Pos d,
        let anorm : ∀ {sd : Fin q → ℕ}, (GridIdx sd → Pos d) → ℝ := fun v =>
          ∑ k, Real.exp (ρ * freqL1 k) * ‖gridDFT v k‖
        anorm (fun α : GridIdx sideI => (Fintype.card (GridIdx sideJ) : ℝ)⁻¹ •
            ∑ α' : GridIdx sideJ, B (gridAngle α' - gridAngle α) • u α') ≤ Cq * CB * anorm u := by
  intro d q hq0
  refine ⟨cqAlias q, cqAlias_pos q, ?_⟩
  intro sideI sideJ m b c CB ρ B hmI hmJ hc hcmb hρ0 hρ1 hδ hBc hper hdec u
  dsimp only
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hcmb; simp at hcmb; linarith
    · exact h0
  have hI : ∀ l, 0 < sideI l := fun l => lt_of_lt_of_le hm (hmI l)
  have hJ : ∀ l, 0 < sideJ l := fun l => lt_of_lt_of_le hm (hmJ l)
  have hmb : 0 < (m : ℝ) * b := by
    have : 0 < c * ((m : ℝ) * b) := by nlinarith
    exact pos_of_mul_pos_right this hc.le
  have hb : 0 < b := pos_of_mul_pos_right hmb (Nat.cast_nonneg m)
  have hdec' : ∀ ν, ‖UnitAddTorus.mFourierCoeff (Blift B) ν‖ ≤
      CB * Real.exp (-(c * b * ∑ l, ((ν l).natAbs : ℝ))) :=
    fun ν => (norm_mFourierCoeff_Blift_le B hBc hper ν).trans (hdec ν)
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
  have hop := gridDFT_op (sideI := sideI) hJ B u
  simp only [hop]
  calc ∑ k' : GridIdx sideI, Real.exp (ρ * freqL1 k') * ‖∑ k : GridIdx sideJ, Wsc B k k' • gridDFT u k‖
      ≤ ∑ k' : GridIdx sideI, Real.exp (ρ * freqL1 k') * ∑ k : GridIdx sideJ, ‖Wsc B k k'‖ * ‖gridDFT u k‖ := by
        refine Finset.sum_le_sum fun k' _ => mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_smul]
    _ = ∑ k : GridIdx sideJ, ‖gridDFT u k‖ *
          ∑ k' : GridIdx sideI, Real.exp (ρ * freqL1 k') * ‖Wsc B k k'‖ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
        ring
    _ ≤ ∑ k : GridIdx sideJ, ‖gridDFT u k‖ * (cqAlias q * CB * Real.exp (ρ * freqL1 k)) := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact sum_Wsc_le hI hJ B hBc hper hsum hmJ hδ hc hcmb hρ0 hρ1 hCB hdec' k
    _ = cqAlias q * CB * ∑ k : GridIdx sideJ, Real.exp (ρ * freqL1 k) * ‖gridDFT u k‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring

end KineticRiesz.Impl.LaneA.ThClassAliasOp
