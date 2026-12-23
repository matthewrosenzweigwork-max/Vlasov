module

public import KineticRiesz.Impl.LaneC.PropGradientMeas
public import KineticRiesz.Impl.LaneC.LemPairG
public import KineticRiesz.Impl.LaneC.ShiftsPointwise
public import KineticRiesz.Impl.LaneC.ShiftsUDVal
public import KineticRiesz.Impl.LaneC.ShiftsAdd
public import KineticRiesz.Impl.LaneC.ShiftsJ
public import KineticRiesz.Impl.LaneC.ShiftsWeight
public import KineticRiesz.Impl.LaneC.LemFieldderLpW
public import KineticRiesz.Frozen.LaneC.Sec2.HitDiff

/-!
# prop:gradient node G11 (bad-event sup bounds), pair level

The square expansion (G4) is applied to `T_ξ` and to the colour restriction `Q^{col}` written as
sums of pair terms. Here: the pair terms `tPair`, `qPair`, the sum identities, measurability of each
pair term in the configuration, and deterministic bounds on each pair term that are explicit in
`N, h, b, r` (used for the bad event of `sec:shifts#good`, whose probability is `O(N^{-D})`).
Also the first steps of G5 (#intersecting, l.2519-2526): the hit majorants `tPair_le_hit`,
`qPair_le_hit`, transport of the length `aAt_flowAt`, and the absorption `dens_regSigma_pow_le`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Exponents
open scoped ENNReal NNReal

variable {d : ℕ}

/-- One pair term of `T_ξ` (eq:Tfine), normalisations included. -/
@[expose] def tPair (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H α r b h u₀ t : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ}
    (src : Finset (Fin N)) (ξ : ℝ → ℝ) (Z : Config d N) (i j : Fin N) : ℝ :=
  ((N : ℝ) - 1)⁻¹ * (h⁻¹ * ∫ u in u₀..t, ξ u *
      inner ℝ (ψ (aAt a₀ Zf u (flowAt Zf u t (Z i)) / b) • velScore (f u) (flowAt Zf u t (Z i)))
        (Kr K χ r (Xhat K χ r₀ M δ H α f Zf src Z i j t u - Xhat K χ r₀ M δ H α f Zf src Z j i t u)))

theorem Tfine_eq_sum_tPair (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H α r b h u₀ t : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ}
    (keep src : Finset (Fin N)) (ξ : ℝ → ℝ) (Z : Config d N) :
    Tfine K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf keep src ξ Z =
      ∑ i ∈ keep, ∑ j ∈ keep.filter (fun j => j ≠ i),
        tPair K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf src ξ Z i j := by
  unfold Tfine tPair
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

/-- One pair term of `Q^{col}` (displayed field with sources `I₂`, shifts with sources `keep`). -/
@[expose] def qPair (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H α r b h u₀ t ζ : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (keep : Finset (Fin N))
    (ξ : ℝ → ℝ) (P : ℝ → Phase d → Pos d →L[ℝ] Pos d) (Achoice scoreAt orient : Bool)
    (I₂ : Finset (Fin N)) (Z : Config d N) (i j : Fin N) : ℝ :=
  h / ((N : ℝ) - 1) *
    ∫ u in u₀..t, qIntegrand K χ ψ r₀ M δ H α r b t ζ f a₀ Zf keep ξ P scoreAt orient Z i j
      (Afield K χ r₀ M δ H α f Zf I₂ Z i j t Achoice) u

theorem QgradCol_eq_sum_qPair (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H α r b h u₀ t ζ : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (keep : Finset (Fin N))
    (ξ : ℝ → ℝ) (P : ℝ → Phase d → Pos d →L[ℝ] Pos d) (Achoice scoreAt orient : Bool)
    (I₀ I₁ I₂ : Finset (Fin N)) (Z : Config d N) :
    QgradCol K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient I₀ I₁ I₂ Z =
      ∑ i ∈ I₀, ∑ j ∈ I₁,
        qPair K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient I₂ Z i j := by
  unfold QgradCol qPair
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]


/-- Deterministic bound for the majorant `g` (eq:g): at most `H + S·(H M^{-α-1} + (N^{-1+δ}H)⁻¹)`,
`S = K₀⁺ log N / log 2 + 1` the number of active scales. -/
theorem gMaj_le_sup {N δ H α M r₀ K₀ : ℝ} (hN : 1 ≤ N) (hH : 0 < H) (hM : 0 < M)
    (hMK : N ^ (-K₀) ≤ M) (hα : 0 ≤ α + 1) (z z' : Phase d) :
    gMaj N δ H α M r₀ z z' ≤
      H + (max K₀ 0 / Real.log 2 * Real.log N + 1) * (H * M ^ (-α - 1) + (N ^ (-1 + δ) * H)⁻¹) := by
  have hN0 : 0 < N := by linarith
  obtain ⟨n, hn⟩ := exists_dyadic_lt hM
  set X : ℝ := H * M ^ (-α - 1) + (N ^ (-1 + δ) * H)⁻¹ with hX
  have hX0 : 0 ≤ X := by positivity
  rw [gMaj_eq_sum N δ H α r₀ hn z z']
  refine add_le_add le_rfl ?_
  refine (Finset.sum_le_sum (g := fun _ => X) fun m hm => ?_).trans ?_
  · have hm' := (Finset.mem_filter.1 hm).2
    set L : ℝ := (2 : ℝ) ^ (-(m : ℝ)) with hL
    have hL0 : 0 < L := by positivity
    have hδL := deltaL_pos (α := α) (δ := δ) hN0 hH hL0
    have h2 : L ^ (-α - 1) ≤ M ^ (-α - 1) := Real.rpow_le_rpow_of_nonpos hM hm'.1 (by linarith)
    have heq : L ^ (-α) * (deltaL N δ H α L)⁻¹ = (N ^ (-1 + δ) * H)⁻¹ := by
      unfold deltaL
      have : 0 < L ^ (-α) := Real.rpow_pos_of_pos hL0 _
      field_simp
    have ha : 0 ≤ H * L ^ (-α - 1) := by positivity
    have hb : 0 ≤ L ^ (-α) * (deltaL N δ H α L)⁻¹ := by positivity
    have h1 := add_le_add (mul_le_of_le_one_right ha (fastMaj_le_one (deltaL N δ H α L) (z.2 - z'.2)))
      (mul_le_of_le_one_right hb (bandMaj_le_one (deltaL N δ H α L) (z.2 - z'.2)))
    have h0 := add_nonneg (mul_nonneg ha (fastMaj_nonneg (deltaL N δ H α L) (z.2 - z'.2)))
      (mul_nonneg hb (bandMaj_nonneg (deltaL N δ H α L) (z.2 - z'.2)))
    refine (mul_le_of_le_one_left h0 (posMaj_le_one _ _)).trans (h1.trans ?_)
    rw [heq, hX]
    exact add_le_add (mul_le_mul_of_nonneg_left h2 hH.le) le_rfl
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_scales_le hN hMK n) hX0

section Regular

variable (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM in
/-- Measurability in the configuration of one pair term of `Q^{col}`. -/
theorem measurable_qPair {a₀ : Phase d → ℝ} (ha₀L : ∃ L : ℝ≥0, LipschitzWith L a₀)
    (ha₀01 : ∀ z, a₀ z ∈ Icc (0 : ℝ) 1) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) {b : ℝ} (hb : 0 < b)
    (δ : ℝ) {H : ℝ} (hH : 0 < H) (α r h ζ : ℝ) {t u₀ : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hu₀ : 0 ≤ u₀)
    (hu₀t : u₀ ≤ t) {N : ℕ} (keep I₂ : Finset (Fin N)) {ξ : ℝ → ℝ} (hξ : Measurable ξ)
    {P : ℝ → Phase d → Pos d →L[ℝ] Pos d} (hP : StronglyMeasurable (Function.uncurry P))
    (Achoice scoreAt orient : Bool) (i j : Fin N) :
    Measurable fun Z : Config d N =>
      qPair K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient I₂ Z i j :=
  measurable_const.mul (measurable_pairIntegral hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM ha₀L ha₀01
    hψ hb δ hH α r ζ ht hu₀ hu₀t keep I₂ hξ hP Achoice scoreAt orient i j)

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM in
/-- Measurability in the configuration of one pair term of `T_ξ`. -/
theorem measurable_tPair {a₀ : Phase d → ℝ} (ha₀L : ∃ L : ℝ≥0, LipschitzWith L a₀)
    (ha₀01 : ∀ z, a₀ z ∈ Icc (0 : ℝ) 1) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) {b : ℝ} (hb : 0 < b)
    (δ H α : ℝ) {r : ℝ} (hrpos : 0 < r) (h : ℝ) {t u₀ : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (hu₀ : 0 ≤ u₀) (hu₀t : u₀ ≤ t) {N : ℕ} (src : Finset (Fin N)) {ξ : ℝ → ℝ}
    (hξ : Measurable ξ) (i j : Fin N) :
    Measurable fun Z : Config d N =>
      tPair K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf src ξ Z i j := by
  obtain ⟨-, hfc, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hS := regScore_proj_measurable hd hs hK2 hKb hr hw hf₀ hsol hZ ha₀L ha₀01 hψ hb
  have hKr : Continuous (Kr K χ r) :=
    (KineticRiesz.Impl.LaneC.LemFieldderAux.Kr_contDiff hχ hK2 hrpos).continuous
  unfold tPair
  refine measurable_const.mul (measurable_const.mul ?_)
  obtain ⟨Ei, hEic, hEi⟩ := Eshift_eq_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α src
    i j ht
  obtain ⟨Ej, hEjc, hEj⟩ := Eshift_eq_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α src
    j i ht
  have hfl : ∀ m : Fin N, Continuous fun q : Config d N × ℝ => flowAt Zf q.2 t (q.1 m) := fun m =>
    hfc.comp (continuous_snd.prodMk (continuous_const.prodMk
      ((continuous_apply m).comp continuous_fst)))
  have hXd : Continuous fun q : Config d N × ℝ =>
      ((flowAt Zf q.2 t (q.1 i)).1 + Ei (q.2, q.1)) - ((flowAt Zf q.2 t (q.1 j)).1 + Ej (q.2, q.1)) :=
    (((hfl i).fst).add (hEic.comp (continuous_snd.prodMk continuous_fst))).sub
      (((hfl j).fst).add (hEjc.comp (continuous_snd.prodMk continuous_fst)))
  have hG : Measurable fun q : Config d N × ℝ => ξ q.2 *
      inner ℝ (ψ (aAt a₀ Zf q.2 (flowAt Zf q.2 t (q.1 i)) / b) •
          velScore (f (projIcc 0 (T : ℝ) T.2 q.2)) (flowAt Zf q.2 t (q.1 i)))
        (Kr K χ r (((flowAt Zf q.2 t (q.1 i)).1 + Ei (q.2, q.1)) -
          ((flowAt Zf q.2 t (q.1 j)).1 + Ej (q.2, q.1)))) := by
    refine (hξ.comp measurable_snd).mul (Measurable.inner ?_ (hKr.comp hXd).measurable)
    exact hS.comp (measurable_snd.prodMk (hfl i).measurable)
  refine measurable_intervalIntegral_of_eqOn hG hu₀t fun Z u hu => ?_
  have huT : u ∈ Icc (0 : ℝ) T := ⟨hu₀.trans hu.1.le, hu.2.trans ht.2⟩
  have e : ((projIcc 0 (T : ℝ) T.2 u : Icc (0 : ℝ) T) : ℝ) = u :=
    congrArg Subtype.val (projIcc_of_mem _ huT)
  simp only [Xhat, e, hEi u huT Z, hEj u huT Z]

include hd hs hK2 hKb hr hw hf₀ hsol hZ in
/-- The cut-off score is bounded by `C b⁻¹`, with `C` independent of `b > 0`. -/
theorem regScore_le_inv {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ b : ℝ, 0 < b → ∀ u ∈ Icc (0 : ℝ) T, ∀ z,
      ‖ψ (aAt a₀ Zf u z / b) • velScore (f u) z‖ ≤ Cs * b⁻¹ := by
  have ha01 : ∀ u z, aAt a₀ Zf u z ∈ Icc (0 : ℝ) 1 := fun u z => ha₀.2.1 _
  obtain ⟨C, hC⟩ := KineticRiesz.Impl.LaneB.Vacuum.scorebounds hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol
    hZ hψ
  refine ⟨max C 0, le_max_right _ _, fun b hb u hu z => ?_⟩
  rcases le_or_gt 1 b with hb1 | hb1
  · have h0 : ψ (aAt a₀ Zf u z / b) = 0 := hψ.2.2.1 _
      ⟨div_nonneg (ha01 u z).1 hb.le, (div_le_one hb).2 ((ha01 u z).2.trans hb1)⟩
    rw [h0, zero_smul, norm_zero]
    exact mul_nonneg (le_max_right _ _) (inv_nonneg.2 hb.le)
  · have h2 := (hC b ⟨hb, hb1.le⟩ u hu).2.1 z
    simp only [KineticRiesz.Impl.LaneB.Vacuum.regScore,
      KineticRiesz.Impl.LaneB.Vacuum.regSigma] at h2
    refine h2.trans ?_
    have hσ : (aAt a₀ Zf u z + b)⁻¹ ≤ b⁻¹ := inv_anti₀ hb (by linarith [(ha01 u z).1])
    have hσ0 : 0 ≤ (aAt a₀ Zf u z + b)⁻¹ := inv_nonneg.2 (by linarith [(ha01 u z).1])
    calc C * (aAt a₀ Zf u z + b)⁻¹ ≤ max C 0 * (aAt a₀ Zf u z + b)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hσ0
      _ ≤ max C 0 * b⁻¹ := mul_le_mul_of_nonneg_left hσ (le_max_right _ _)

include hd hs hKb hχ in
/-- `|K_r| ≤ C_K 2^{1+s} r^{-(1+s)}` everywhere, `0 < r ≤ 1/2`. -/
theorem Kr_norm_le_const {r : ℝ} (hrpos : 0 < r) (hr1 : r ≤ 1 / 2) (y : Pos d) :
    ‖Kr K χ r y‖ ≤ CK * 2 ^ (1 + s) * r ^ (-(1 + s)) := by
  have h0 := KineticRiesz.Impl.LaneC.LemPairAux.Kr_norm_le hd hs hKb hχ hrpos hr1 (0 : Pos d)
  have hc : 0 ≤ CK * 2 ^ (1 + s) * r ^ (-(1 + s)) := by
    have hm : (0 : Pos d) ∈ Metric.closedBall (0 : Pos d) (2 * r) :=
      Metric.mem_closedBall_self (by linarith)
    rw [indicator_of_mem hm, Pi.one_apply, mul_one] at h0
    exact (norm_nonneg _).trans h0
  refine (KineticRiesz.Impl.LaneC.LemPairAux.Kr_norm_le hd hs hKb hχ hrpos hr1 y).trans ?_
  refine mul_le_of_le_one_right hc ?_
  exact indicator_le_self' (fun _ _ => zero_le_one) y |>.trans (by simp)

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ in
/-- **G11 (third range).** Deterministic bound on one pair term of `T_ξ`, explicit in `N, h, b, r`. -/
theorem tPair_abs_le {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ (r₀ M δ H α r b h u₀ t : ℝ) (N : ℕ) (src : Finset (Fin N))
      (ξ : ℝ → ℝ) (Z : Config d N) (i j : Fin N), 0 < r → r ≤ 1 / 2 → 0 < b → 0 < h →
      1 < (N : ℝ) → (∀ u, |ξ u| ≤ 1) → t ∈ Icc (0 : ℝ) T → 0 ≤ u₀ → u₀ ≤ t →
      |tPair K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf src ξ Z i j| ≤
        ((N : ℝ) - 1)⁻¹ * (h⁻¹ * ((t - u₀) * (Cs * b⁻¹ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s)))))) := by
  obtain ⟨Cs, hCs0, hCs⟩ := regScore_le_inv hd hs hK2 hKb hr hw hf₀ hsol hZ ha₀ hT hψ
  refine ⟨Cs, hCs0, fun r₀ M δ H α r b h u₀ t N src ξ Z i j hrpos hr1 hb hh hN hξ1 ht hu₀ hu₀t => ?_⟩
  unfold tPair
  have hN0 : (0 : ℝ) ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  rw [abs_mul, abs_of_nonneg hN0, abs_mul, abs_of_nonneg (inv_nonneg.2 hh.le)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hh.le)) hN0
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := u₀) (b := t)
    (C := Cs * b⁻¹ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s))))
    (f := fun u => ξ u *
      inner ℝ (ψ (aAt a₀ Zf u (flowAt Zf u t (Z i)) / b) • velScore (f u) (flowAt Zf u t (Z i)))
        (Kr K χ r (Xhat K χ r₀ M δ H α f Zf src Z i j t u - Xhat K χ r₀ M δ H α f Zf src Z j i t u)))
    (fun u hu => by
      rw [uIoc_of_le hu₀t] at hu
      have huT : u ∈ Icc (0 : ℝ) T := ⟨hu₀.trans hu.1.le, hu.2.trans ht.2⟩
      rw [norm_mul, Real.norm_eq_abs]
      refine (mul_le_mul (hξ1 u) ((norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_) (norm_nonneg _)
        zero_le_one).trans (le_of_eq (one_mul _))
      exact mul_le_mul (hCs b hb u huT _) (Kr_norm_le_const hd hs hKb hχ hrpos hr1 _) (norm_nonneg _)
        (mul_nonneg hCs0 (inv_nonneg.2 hb.le)))
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hu₀t)] at hI
  exact hI.trans (le_of_eq (mul_comm _ _))

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ in
/-- **G11 (second range).** Deterministic bound on one pair term of `Q^{col}`, explicit in
`N, h, b, r` and in the size of the displayed field `A`. -/
theorem qPair_abs_le {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ (r₀ M δ H α r b h u₀ t ζ : ℝ) (N : ℕ)
      (keep I₂ : Finset (Fin N)) (ξ : ℝ → ℝ) (P : ℝ → Phase d → Pos d →L[ℝ] Pos d)
      (Achoice scoreAt orient : Bool) (Z : Config d N) (i j : Fin N),
      0 < r → r ≤ 1 / 2 → 0 < b → 0 ≤ h → 1 < (N : ℝ) → (∀ u, |ξ u| ≤ 1) → (∀ u z, ‖P u z‖ ≤ 1) →
      t ∈ Icc (0 : ℝ) T → 0 ≤ u₀ → u₀ ≤ t →
      |qPair K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient I₂ Z i j| ≤
        h / ((N : ℝ) - 1) * ((t - u₀) * (Cs * b⁻¹ * (A * r ^ (-(1 + s + 1)) *
          ‖Afield K χ r₀ M δ H α f Zf I₂ Z i j t Achoice‖))) := by
  obtain ⟨Cs, hCs0, hCs⟩ := regScore_le_inv hd hs hK2 hKb hr hw hf₀ hsol hZ ha₀ hT hψ
  obtain ⟨A, hA0, hA⟩ := KineticRiesz.Impl.LaneC.ShiftsAux.Kr_quant hd hs hK2 hKb hχ (α := 1 + s) (r₀ := 1 / 2) le_rfl (by norm_num)
  refine ⟨Cs, hCs0, A, hA0, fun r₀ M δ H α r b h u₀ t ζ N keep I₂ ξ P Achoice scoreAt orient Z i j
    hrpos hr1 hb hh hN hξ1 hP1 ht hu₀ hu₀t => ?_⟩
  unfold qPair
  have hN0 : (0 : ℝ) ≤ h / ((N : ℝ) - 1) := div_nonneg hh (by linarith)
  rw [abs_mul, abs_of_nonneg hN0]
  refine mul_le_mul_of_nonneg_left ?_ hN0
  set v := Afield K χ r₀ M δ H α f Zf I₂ Z i j t Achoice
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := u₀) (b := t)
    (C := Cs * b⁻¹ * (A * r ^ (-(1 + s + 1)) * ‖v‖))
    (f := qIntegrand K χ ψ r₀ M δ H α r b t ζ f a₀ Zf keep ξ P scoreAt orient Z i j v)
    (fun u hu => by
      rw [uIoc_of_le hu₀t] at hu
      have huT : u ∈ Icc (0 : ℝ) T := ⟨hu₀.trans hu.1.le, hu.2.trans ht.2⟩
      simp only [qIntegrand]
      rw [norm_mul, Real.norm_eq_abs]
      refine (mul_le_mul (hξ1 u) ((norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_) (norm_nonneg _)
        zero_le_one).trans (le_of_eq (one_mul _))
      refine mul_le_mul (hCs b hb u huT _) ?_ (norm_nonneg _)
        (mul_nonneg hCs0 (inv_nonneg.2 hb.le))
      refine ((fderiv ℝ (Kr K χ r) _).le_opNorm _).trans ?_
      refine mul_le_mul (hA r hrpos hr1 _).2.1 (((P u (Z i)).le_opNorm v).trans ?_) (norm_nonneg _)
        (mul_nonneg hA0 (Real.rpow_nonneg hrpos.le _))
      exact (mul_le_mul_of_nonneg_right (hP1 u (Z i)) (norm_nonneg v)).trans (by rw [one_mul]))
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hu₀t)] at hI
  exact hI.trans (le_of_eq (mul_comm _ _))

include hd hs hK2 hKb hχ hw hsol in
/-- **G11 (displayed field).** Deterministic bound on `A = V` or `U/H`, explicit in the regime data:
`|A| ≤ 2C(1 + G + S H^{-α})`, `G` the bound of `gMaj_le_sup`. -/
theorem Afield_norm_le {e : ℝ} (hαs : 1 + s ≤ alpha d e) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ K₀ δ H M : ℝ) (N : ℕ), 0 < κ → ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ (src : Finset (Fin N)) (Z : Config d N) (i j : Fin N) (Achoice : Bool),
      ‖Afield K χ r₀ M δ H (alpha d e) f Zf src Z i j t Achoice‖ ≤
        2 * C * (1 + (H + (max K₀ 0 / Real.log 2 * Real.log N + 1) *
            (H * M ^ (-alpha d e - 1) + ((N : ℝ) ^ (-1 + δ) * H)⁻¹)) +
          (max K₀ 0 / Real.log 2 * Real.log N + 1) * H ^ (-alpha d e)) := by
  obtain ⟨C1, hC1, hL⟩ := Lsharp_norm_le hd hs hK2 hKb hχ hαs hr₀ hw hsol
  refine ⟨C1, hC1, fun κ K₀ δ H M N hκ hR t ht src Z i j Achoice => ?_⟩
  obtain ⟨hN2, hM, hH, hMH, hH1, hδ, -, -⟩ := regime_basic hκ hR
  have hMK : (N : ℝ) ^ (-K₀) ≤ M := hR.2.2.2.2.2.1
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hα0 : 0 ≤ alpha d e := by linarith
  set S : ℝ := max K₀ 0 / Real.log 2 * Real.log N + 1 with hS
  have hS0 : 0 ≤ S := by
    have : 0 ≤ max K₀ 0 / Real.log 2 * Real.log N :=
      mul_nonneg (div_nonneg (le_max_right _ _) (Real.log_pos (by norm_num)).le) (Real.log_nonneg hN1)
    linarith
  set G : ℝ := H + S * (H * M ^ (-alpha d e - 1) + ((N : ℝ) ^ (-1 + δ) * H)⁻¹) with hG
  set X : ℝ := 2 * C1 * (1 + G + S * H ^ (-alpha d e)) with hXd
  -- pointwise bound on `B` in the window
  have hBw : ∀ w ∈ Icc (0 : ℝ) T,
      ‖Bfield K χ r₀ M δ H (alpha d e) f Zf src Z i j t w‖ ≤ X := by
    intro w hw
    refine (Bfield_norm_le_of Zf (by linarith) src Z i j t w hC1.le
      (fun z z' => gMaj_nonneg (by linarith) hH.le hM z z') (hL κ K₀ δ N H M hR w hw)).trans ?_
    have hk : ∀ k ∈ src, C1 * (1 + gMaj N δ H (alpha d e) M r₀ (flowAt Zf w t (Z i))
        (flowAt Zf w t (Z k)) + gFar H (alpha d e) r₀ (flowAt Zf w t (Z i)) (flowAt Zf w t (Z k))) ≤
        C1 * (1 + G + S * H ^ (-alpha d e)) := by
      intro k _
      refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl ?_) ?_) hC1.le
      · exact gMaj_le_sup hN1 hH hM hMK (by linarith) _ _
      · exact gFar_le hN1 hM hMK hMH hα0 _ _
    have hY0 : 0 ≤ C1 * (1 + G + S * H ^ (-alpha d e)) := by
      have : 0 ≤ G := by positivity
      have : 0 ≤ S * H ^ (-alpha d e) := mul_nonneg hS0 (Real.rpow_nonneg hH.le _)
      exact mul_nonneg hC1.le (by linarith)
    have hcard : ((src.card : ℕ) : ℝ) ≤ N := by
      exact_mod_cast (Finset.card_le_univ src).trans (by simp)
    have hN1' : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    calc ((N : ℝ) - 1)⁻¹ * ∑ k ∈ src, _ ≤ ((N : ℝ) - 1)⁻¹ * ∑ k ∈ src,
          C1 * (1 + G + S * H ^ (-alpha d e)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hk) (inv_nonneg.2 hN1'.le)
      _ = (((N : ℝ) - 1)⁻¹ * src.card) * (C1 * (1 + G + S * H ^ (-alpha d e))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 2 * (C1 * (1 + G + S * H ^ (-alpha d e))) := by
          refine mul_le_mul_of_nonneg_right ?_ hY0
          rw [inv_mul_le_iff₀ hN1']; linarith
      _ = X := by rw [hXd]; ring
  have ht0 : max (t - H) 0 ≤ t := max_le (by linarith) ht.1
  have hlen : |t - max (t - H) 0| ≤ H := by
    rw [abs_of_nonneg (by linarith)]; linarith [le_max_left (t - H) 0]
  have hwin : ∀ w ∈ Set.uIoc (max (t - H) 0) t, w ∈ Icc (0 : ℝ) T ∧ |1 - (t - w) / H| ≤ 1 := by
    intro w hw
    rw [uIoc_of_le ht0] at hw
    refine ⟨⟨(le_max_right _ _).trans hw.1.le, hw.2.trans ht.2⟩, ?_⟩
    have h1 : 0 ≤ (t - w) / H := div_nonneg (by linarith [hw.2]) hH.le
    have h2 : (t - w) / H ≤ 1 := by
      rw [div_le_one hH]; linarith [hw.1, le_max_left (t - H) 0]
    rw [abs_le]; constructor <;> linarith
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hBw t ht)
  have hHX : H⁻¹ * (X * H) = X := by field_simp
  unfold Afield
  cases Achoice
  · simp only [Bool.false_eq_true, ite_false]
    unfold Ushift
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hH.le)]
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := max (t - H) 0) (b := t)
      (C := X) (f := fun w => (1 - (t - w) / H) • Bfield K χ r₀ M δ H (alpha d e) f Zf src Z i j t w)
      (fun w hw => by
        obtain ⟨hwT, hc⟩ := hwin w hw
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hBw w hwT))
    calc H⁻¹ * ‖_‖ ≤ H⁻¹ * (X * H) :=
          mul_le_mul_of_nonneg_left (hI.trans (mul_le_mul_of_nonneg_left hlen hX0))
            (inv_nonneg.2 hH.le)
      _ = X := hHX
  · simp only [ite_true]
    unfold Vshift
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hH.le)]
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := max (t - H) 0) (b := t)
      (C := X) (f := fun w => Bfield K χ r₀ M δ H (alpha d e) f Zf src Z i j t w)
      (fun w hw => hBw w (hwin w hw).1)
    calc H⁻¹ * ‖_‖ ≤ H⁻¹ * (X * H) :=
          mul_le_mul_of_nonneg_left (hI.trans (mul_le_mul_of_nonneg_left hlen hX0))
            (inv_nonneg.2 hH.le)
      _ = X := hHX

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ in
/-- **G5a (third range).** Pointwise hit majorant of one pair term of `T_ξ` (l.2519-2523):
`|T_{ij}| ≤ (N-1)⁻¹ h⁻¹ C C_K 2^{1+s} r^{-(1+s)} ∫_{u₀}^t σ_u[b](z_i(u)) 1{|Ŷ_{ij}(u)| ≤ 2r} du`. -/
theorem tPair_le_hit {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) :
    ∃ Cσ : ℝ, 0 ≤ Cσ ∧ ∀ (r₀ M δ H α r b h u₀ t : ℝ) (N : ℕ) (src : Finset (Fin N))
      (ξ : ℝ → ℝ) (Z : Config d N) (i j : Fin N), 0 < r → r ≤ 1 / 2 → 0 < b → 0 < h →
      1 < (N : ℝ) → (∀ u, |ξ u| ≤ 1) → t ∈ Icc (0 : ℝ) T → 0 ≤ u₀ → u₀ ≤ t →
      ENNReal.ofReal |tPair K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf src ξ Z i j| ≤
        ENNReal.ofReal (((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s))))) *
          ∫⁻ u in Ioc u₀ t,
            ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf u)
                (flowAt Zf u t (Z i))) *
              (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inr ())) Z i j t u) := by
  have ha01 : ∀ u z, aAt a₀ Zf u z ∈ Icc (0 : ℝ) 1 := fun u z => ha₀.2.1 _
  obtain ⟨C, hC⟩ := KineticRiesz.Impl.LaneB.Vacuum.scorebounds hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol
    hZ hψ
  refine ⟨max C 0, le_max_right _ _, fun r₀ M δ H α r b h u₀ t N src ξ Z i j hrpos hr1 hb hh hN hξ1
    ht hu₀ hu₀t => ?_⟩
  set Kc : ℝ := CK * 2 ^ (1 + s) * r ^ (-(1 + s)) with hKc
  have hKc0 : 0 ≤ Kc := (norm_nonneg _).trans (Kr_norm_le_const hd hs hKb hχ hrpos hr1 (0 : Pos d))
  have hN0 : (0 : ℝ) ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  have hc0 : 0 ≤ ((N : ℝ) - 1)⁻¹ * h⁻¹ := mul_nonneg hN0 (inv_nonneg.2 hh.le)
  -- pointwise score bound `‖ψ(a/b) ℓ‖ ≤ C⁺ σ[b]`
  have hsc : ∀ u ∈ Icc (0 : ℝ) T, ∀ z,
      ‖ψ (aAt a₀ Zf u z / b) • velScore (f u) z‖ ≤
        max C 0 * KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf u) z := by
    intro u hu z
    have hσ0 : 0 ≤ KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf u) z := by
      unfold KineticRiesz.Impl.LaneB.Vacuum.regSigma
      exact inv_nonneg.2 (by linarith [(ha01 u z).1])
    rcases le_or_gt 1 b with hb1 | hb1
    · have h0 : ψ (aAt a₀ Zf u z / b) = 0 := hψ.2.2.1 _
        ⟨div_nonneg (ha01 u z).1 hb.le, (div_le_one hb).2 ((ha01 u z).2.trans hb1)⟩
      rw [h0, zero_smul, norm_zero]
      exact mul_nonneg (le_max_right _ _) hσ0
    · have h2 := (hC b ⟨hb, hb1.le⟩ u hu).2.1 z
      simp only [KineticRiesz.Impl.LaneB.Vacuum.regScore] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hσ0)
  set F : ℝ → ℝ := fun u => ξ u *
      inner ℝ (ψ (aAt a₀ Zf u (flowAt Zf u t (Z i)) / b) • velScore (f u) (flowAt Zf u t (Z i)))
        (Kr K χ r (Xhat K χ r₀ M δ H α f Zf src Z i j t u - Xhat K χ r₀ M δ H α f Zf src Z j i t u))
    with hF
  have hpt : ∀ u ∈ Ioc u₀ t, ‖F u‖ₑ ≤ ENNReal.ofReal (max C 0 * Kc) *
      (ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf u) (flowAt Zf u t (Z i))) *
        (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
          (hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inr ())) Z i j t u)) := by
    intro u hu
    have huT : u ∈ Icc (0 : ℝ) T := ⟨hu₀.trans hu.1.le, hu.2.trans ht.2⟩
    set σ := KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf u) (flowAt Zf u t (Z i))
    set Y := hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inr ())) Z i j t u with hY
    have hYe : Xhat K χ r₀ M δ H α f Zf src Z i j t u - Xhat K χ r₀ M δ H α f Zf src Z j i t u = Y :=
      rfl
    have hKr := KineticRiesz.Impl.LaneC.LemPairAux.Kr_norm_le hd hs hKb hχ hrpos hr1 Y
    have hreal : |F u| ≤ max C 0 * σ * (Kc * (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1 Y) := by
      simp only [hF, hYe]
      rw [abs_mul]
      refine (mul_le_mul (hξ1 u) ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
        zero_le_one).trans (le_of_eq (one_mul _))
      exact mul_le_mul (hsc u huT _) hKr (norm_nonneg _)
        (mul_nonneg (le_max_right _ _) (by
          unfold σ KineticRiesz.Impl.LaneB.Vacuum.regSigma
          exact inv_nonneg.2 (by linarith [(ha01 u (flowAt Zf u t (Z i))).1])))
    rw [Real.enorm_eq_ofReal_abs]
    refine (ENNReal.ofReal_le_ofReal hreal).trans (le_of_eq ?_)
    have hσ0 : 0 ≤ σ := by
      unfold σ KineticRiesz.Impl.LaneB.Vacuum.regSigma
      exact inv_nonneg.2 (by linarith [(ha01 u (flowAt Zf u t (Z i))).1])
    by_cases hm : Y ∈ Metric.closedBall (0 : Pos d) (2 * r)
    · simp only [indicator_of_mem hm, Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_mul (mul_nonneg (le_max_right _ _) hKc0)]
      congr 1; ring
    · simp only [indicator_of_notMem hm, mul_zero, ENNReal.ofReal_zero]
  unfold tPair
  rw [abs_mul, abs_mul, abs_of_nonneg hN0, abs_of_nonneg (inv_nonneg.2 hh.le), ← mul_assoc,
    ENNReal.ofReal_mul hc0, intervalIntegral.integral_of_le hu₀t]
  have hI : ENNReal.ofReal |∫ u in Ioc u₀ t, F u| ≤ ∫⁻ u in Ioc u₀ t, ENNReal.ofReal (max C 0 * Kc) *
      (ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf u) (flowAt Zf u t (Z i))) *
        (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
          (hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inr ())) Z i j t u)) := by
    rw [← Real.enorm_eq_ofReal_abs]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact hpt u hu
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hI
  calc ENNReal.ofReal (((N : ℝ) - 1)⁻¹ * h⁻¹) * ENNReal.ofReal |∫ u in Ioc u₀ t, F u|
      ≤ ENNReal.ofReal (((N : ℝ) - 1)⁻¹ * h⁻¹) * (ENNReal.ofReal (max C 0 * Kc) * _) := by
        gcongr
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hc0]

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ in
/-- **G5a (second range).** Pointwise hit majorant of one pair term of `Q^{col}` (l.2519-2523):
`|Q_{ij}| ≤ h (N-1)⁻¹ C A r^{-(2+s)} |A_I(z_i)| ∫_{u₀}^t σ_u[b](z_a(u)) 1{|Ỹ_{ij}(u)| ≤ 2r} du`
(either orientation; `a` the endpoint carrying the score). -/
theorem qPair_le_hit {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) :
    ∃ Cσ : ℝ, 0 ≤ Cσ ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ (r₀ M δ H α r b h u₀ t ζ : ℝ) (N : ℕ)
      (keep I₂ : Finset (Fin N)) (ξ : ℝ → ℝ) (P : ℝ → Phase d → Pos d →L[ℝ] Pos d)
      (Achoice scoreAt orient : Bool) (Z : Config d N) (i j : Fin N),
      0 < r → r ≤ 1 / 2 → 0 < b → 0 ≤ h → 1 < (N : ℝ) → (∀ u, |ξ u| ≤ 1) → (∀ u z, ‖P u z‖ ≤ 1) →
      t ∈ Icc (0 : ℝ) T → 0 ≤ u₀ → u₀ ≤ t →
      ENNReal.ofReal |qPair K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient I₂
          Z i j| ≤
        ENNReal.ofReal (h / ((N : ℝ) - 1) * (Cσ * (A * r ^ (-(1 + s + 1)))) *
            ‖Afield K χ r₀ M δ H α f Zf I₂ Z i j t Achoice‖) *
          ∫⁻ u in Ioc u₀ t,
            ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf u)
                (flowAt Zf u t (Z (if scoreAt then i else j)))) *
              (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H α f Zf keep (Sum.inr (Sum.inl ζ)) Z i j t u) := by
  have ha01 : ∀ u z, aAt a₀ Zf u z ∈ Icc (0 : ℝ) 1 := fun u z => ha₀.2.1 _
  obtain ⟨C, hC⟩ := KineticRiesz.Impl.LaneB.Vacuum.scorebounds hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol
    hZ hψ
  obtain ⟨A, hA0, hA⟩ := KineticRiesz.Impl.LaneC.ShiftsAux.Kr_quant hd hs hK2 hKb hχ (α := 1 + s)
    (r₀ := 1 / 2) le_rfl (by norm_num)
  refine ⟨max C 0, le_max_right _ _, A, hA0, fun r₀ M δ H α r b h u₀ t ζ N keep I₂ ξ P Achoice scoreAt
    orient Z i j hrpos hr1 hb hh hN hξ1 hP1 ht hu₀ hu₀t => ?_⟩
  set v := Afield K χ r₀ M δ H α f Zf I₂ Z i j t Achoice
  set Kc : ℝ := A * r ^ (-(1 + s + 1)) with hKc
  have hKc0 : 0 ≤ Kc := mul_nonneg hA0 (Real.rpow_nonneg hrpos.le _)
  have hN0 : (0 : ℝ) ≤ h / ((N : ℝ) - 1) := div_nonneg hh (by linarith)
  have hsc : ∀ u ∈ Icc (0 : ℝ) T, ∀ z,
      ‖ψ (aAt a₀ Zf u z / b) • velScore (f u) z‖ ≤
        max C 0 * KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf u) z := by
    intro u hu z
    have hσ0 : 0 ≤ KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf u) z := by
      unfold KineticRiesz.Impl.LaneB.Vacuum.regSigma
      exact inv_nonneg.2 (by linarith [(ha01 u z).1])
    rcases le_or_gt 1 b with hb1 | hb1
    · have h0 : ψ (aAt a₀ Zf u z / b) = 0 := hψ.2.2.1 _
        ⟨div_nonneg (ha01 u z).1 hb.le, (div_le_one hb).2 ((ha01 u z).2.trans hb1)⟩
      rw [h0, zero_smul, norm_zero]
      exact mul_nonneg (le_max_right _ _) hσ0
    · have h2 := (hC b ⟨hb, hb1.le⟩ u hu).2.1 z
      simp only [KineticRiesz.Impl.LaneB.Vacuum.regScore] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hσ0)
  -- `‖∇K_r(y)‖ ≤ Kc 1{|y| ≤ 2r}`
  have hDK : ∀ y : Pos d, ‖fderiv ℝ (Kr K χ r) y‖ ≤
      Kc * (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1 y := by
    intro y
    by_cases hm : y ∈ Metric.closedBall (0 : Pos d) (2 * r)
    · rw [indicator_of_mem hm, Pi.one_apply, mul_one]
      exact (hA r hrpos hr1 y).2.1
    · rw [indicator_of_notMem hm, mul_zero]
      have hy : 2 * r < ‖y‖ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hm; exact hm
      rw [((hA r hrpos hr1 y).2.2 (Or.inr hy)).2, norm_zero]
  set Y : ℝ → Pos d := fun u => hitDiff K χ r₀ M δ H α f Zf keep (Sum.inr (Sum.inl ζ)) Z i j t u
    with hY
  have hXd : ∀ u, ‖(if orient then
        Xtilde K χ r₀ M δ H α f Zf keep Z i j ζ t u - Xtilde K χ r₀ M δ H α f Zf keep Z j i ζ t u
      else
        Xtilde K χ r₀ M δ H α f Zf keep Z j i ζ t u - Xtilde K χ r₀ M δ H α f Zf keep Z i j ζ t u)‖ =
      ‖Y u‖ := by
    intro u
    cases orient
    · simp only [Bool.false_eq_true, ite_false, hY, hitDiff]; exact norm_sub_rev _ _
    · simp only [ite_true, hY, hitDiff]
  have hind : ∀ u, (Metric.closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ)
      (if orient then
        Xtilde K χ r₀ M δ H α f Zf keep Z i j ζ t u - Xtilde K χ r₀ M δ H α f Zf keep Z j i ζ t u
      else
        Xtilde K χ r₀ M δ H α f Zf keep Z j i ζ t u - Xtilde K χ r₀ M δ H α f Zf keep Z i j ζ t u) =
      (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1 (Y u) := by
    intro u
    have h := hXd u
    by_cases hm : Y u ∈ Metric.closedBall (0 : Pos d) (2 * r)
    · have hm' : (if orient then
          Xtilde K χ r₀ M δ H α f Zf keep Z i j ζ t u - Xtilde K χ r₀ M δ H α f Zf keep Z j i ζ t u
        else
          Xtilde K χ r₀ M δ H α f Zf keep Z j i ζ t u - Xtilde K χ r₀ M δ H α f Zf keep Z i j ζ t u) ∈
          Metric.closedBall (0 : Pos d) (2 * r) := by
        rw [Metric.mem_closedBall, dist_zero_right, h]
        rwa [Metric.mem_closedBall, dist_zero_right] at hm
      rw [indicator_of_mem hm, indicator_of_mem hm']; rfl
    · have hm' : (if orient then
          Xtilde K χ r₀ M δ H α f Zf keep Z i j ζ t u - Xtilde K χ r₀ M δ H α f Zf keep Z j i ζ t u
        else
          Xtilde K χ r₀ M δ H α f Zf keep Z j i ζ t u - Xtilde K χ r₀ M δ H α f Zf keep Z i j ζ t u) ∉
          Metric.closedBall (0 : Pos d) (2 * r) := by
        rw [Metric.mem_closedBall, dist_zero_right, h]
        rwa [Metric.mem_closedBall, dist_zero_right] at hm
      rw [indicator_of_notMem hm, indicator_of_notMem hm']
  set F := qIntegrand K χ ψ r₀ M δ H α r b t ζ f a₀ Zf keep ξ P scoreAt orient Z i j v with hF
  have hpt : ∀ u ∈ Ioc u₀ t, ‖F u‖ₑ ≤ ENNReal.ofReal (max C 0 * Kc * ‖v‖) *
      (ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf u)
          (flowAt Zf u t (Z (if scoreAt then i else j)))) *
        (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1 (Y u)) := by
    intro u hu
    have huT : u ∈ Icc (0 : ℝ) T := ⟨hu₀.trans hu.1.le, hu.2.trans ht.2⟩
    set σ := KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf u)
      (flowAt Zf u t (Z (if scoreAt then i else j)))
    have hσ0 : 0 ≤ σ := by
      unfold σ KineticRiesz.Impl.LaneB.Vacuum.regSigma
      exact inv_nonneg.2 (by linarith [(ha01 u (flowAt Zf u t (Z (if scoreAt then i else j)))).1])
    have hreal : |F u| ≤ max C 0 * σ *
        (Kc * (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1 (Y u) * ‖v‖) := by
      simp only [hF, qIntegrand]
      rw [abs_mul]
      refine (mul_le_mul (hξ1 u) ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
        zero_le_one).trans (le_of_eq (one_mul _))
      refine mul_le_mul (hsc u huT _) ?_ (norm_nonneg _) (mul_nonneg (le_max_right _ _) hσ0)
      refine ((fderiv ℝ (Kr K χ r) _).le_opNorm _).trans ?_
      refine mul_le_mul ((hDK _).trans_eq (by rw [hind u])) (((P u (Z i)).le_opNorm v).trans ?_)
        (norm_nonneg _) (mul_nonneg hKc0 (indicator_nonneg (fun _ _ => zero_le_one) _))
      exact (mul_le_mul_of_nonneg_right (hP1 u (Z i)) (norm_nonneg v)).trans (by rw [one_mul])
    rw [Real.enorm_eq_ofReal_abs]
    refine (ENNReal.ofReal_le_ofReal hreal).trans (le_of_eq ?_)
    by_cases hm : Y u ∈ Metric.closedBall (0 : Pos d) (2 * r)
    · simp only [indicator_of_mem hm, Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (le_max_right _ _) hKc0) (norm_nonneg _))]
      congr 1; ring
    · simp only [indicator_of_notMem hm, mul_zero, zero_mul, ENNReal.ofReal_zero]
  unfold qPair
  rw [abs_mul, abs_of_nonneg hN0, ENNReal.ofReal_mul hN0, intervalIntegral.integral_of_le hu₀t]
  have hI : ENNReal.ofReal |∫ u in Ioc u₀ t, F u| ≤ ∫⁻ u in Ioc u₀ t,
      ENNReal.ofReal (max C 0 * Kc * ‖v‖) *
      (ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf u)
          (flowAt Zf u t (Z (if scoreAt then i else j)))) *
        (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1 (Y u)) := by
    rw [← Real.enorm_eq_ofReal_abs]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact hpt u hu
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hI
  calc ENNReal.ofReal (h / ((N : ℝ) - 1)) * ENNReal.ofReal |∫ u in Ioc u₀ t, F u|
      ≤ ENNReal.ofReal (h / ((N : ℝ) - 1)) * (ENNReal.ofReal (max C 0 * Kc * ‖v‖) * _) := by
        gcongr
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hN0]
        congr 2; ring

include hd hs hK2 hKb hr hw hsol hZ in
/-- **G5b.** The length `a` is transported: `a_u(Z_{u,t} z) = a_t(z)` on `[0,T]`, so the score
weight of a pair term is `σ_t[b](z_a)` at every time of the window. -/
theorem aAt_flowAt {a₀ : Phase d → ℝ} {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T)
    (z : Phase d) : aAt a₀ Zf u (flowAt Zf u t z) = aAt a₀ Zf t z := by
  obtain ⟨CF, hCF⟩ := KineticRiesz.Impl.LaneA.ForceC1.forceC1 hd hK2 hs hKb hr hw hsol
  have hFL : ∀ r ∈ Icc (0 : ℝ) T, LipschitzWith CF (vlasovForce K (f r)) := fun r hr =>
    lipschitzWith_of_nnnorm_fderiv_le ((hCF r hr).1.differentiable one_ne_zero) fun x => by
      rw [← NNReal.coe_le_coe, coe_nnnorm]; exact ((hCF r hr).2.1 x).2
  have hpu : projIcc 0 (T : ℝ) T.2 u = ⟨u, hu⟩ := projIcc_of_mem _ hu
  have hpt : projIcc 0 (T : ℝ) T.2 t = ⟨t, ht⟩ := projIcc_of_mem _ ht
  unfold aAt flowAt
  rw [hpu, hpt]
  exact congrArg a₀ (KineticRiesz.Impl.LaneC.LemPairAux.flow_cocycle_zero hZ hFL ⟨u, hu⟩ ⟨t, ht⟩ z)

include hd hs hK2 hKb hr hw hf₀ hsol hZ in
/-- **G5c (eq:glaeser absorption, l.2524-2526).** `f_t σ_t[b]^k ≤ C ω_t` for `k ≤ 2`, uniformly in
`b > 0` and `t ∈ [0,T]`. -/
theorem dens_regSigma_pow_le {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ k : ℕ, k ≤ 2 → ∀ z : Phase d,
      f t z * KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) z ^ k ≤
        C * shearWeight w t z := by
  obtain ⟨C, L, hG⟩ := KineticRiesz.Impl.LaneB.Vacuum.glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  refine ⟨max C 0, le_max_right _ _, fun t ht b hb k hk z => ?_⟩
  obtain ⟨-, hW, -⟩ := hG t ht
  have hω0 : 0 ≤ shearWeight w t z := (hw.1 _).le
  have hf0 : 0 ≤ f t z := hsol.nonneg t ht z
  have ha01 := hW.2.1 z
  rcases hf0.lt_or_eq with hfp | hfz
  · have hap : 0 < aAt a₀ Zf t z := (hW.2.2.1 z).2 hfp
    have hle := hW.2.2.2.1 z hfp
    set a := aAt a₀ Zf t z with ha
    have hσ : KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) z ≤ a⁻¹ := by
      unfold KineticRiesz.Impl.LaneB.Vacuum.regSigma
      exact inv_anti₀ hap (by linarith)
    have hσ0 : 0 ≤ KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) z := by
      unfold KineticRiesz.Impl.LaneB.Vacuum.regSigma
      exact inv_nonneg.2 (by linarith)
    have h1 : f t z * KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) z ^ k ≤ f t z * a⁻¹ ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ0 hσ k) hf0
    have h2 : f t z * a⁻¹ ^ k ≤ max C 0 * shearWeight w t z * a ^ 2 * a⁻¹ ^ k :=
      mul_le_mul_of_nonneg_right (hle.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hω0) (sq_nonneg _))) (by positivity)
    have h3 : a ^ 2 * a⁻¹ ^ k ≤ 1 := by
      interval_cases k
      · simp only [pow_zero, mul_one]; nlinarith [ha01.2]
      · rw [pow_one, sq, mul_assoc, mul_inv_cancel₀ hap.ne', mul_one]; exact ha01.2
      · rw [← mul_pow, mul_inv_cancel₀ hap.ne', one_pow]
    have hc : 0 ≤ max C 0 * shearWeight w t z := mul_nonneg (le_max_right _ _) hω0
    calc _ ≤ f t z * a⁻¹ ^ k := h1
      _ ≤ max C 0 * shearWeight w t z * a ^ 2 * a⁻¹ ^ k := h2
      _ = max C 0 * shearWeight w t z * (a ^ 2 * a⁻¹ ^ k) := by ring
      _ ≤ max C 0 * shearWeight w t z * 1 := mul_le_mul_of_nonneg_left h3 hc
      _ = _ := mul_one _
  · rw [← hfz, zero_mul]
    exact mul_nonneg (le_max_right _ _) hω0

end Regular

end KineticRiesz.Impl.LaneC.PropGradientAux
