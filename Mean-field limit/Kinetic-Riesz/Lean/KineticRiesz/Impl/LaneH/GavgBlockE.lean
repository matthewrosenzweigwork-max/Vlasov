module

public import KineticRiesz.Impl.LaneH.GavgBlockD
public import KineticRiesz.Impl.LaneH.GavgMeanThm

/-! # Lane H checked helpers: lem:gavg chain, node G8 (block average), part E: per-L inputs of `block_kl`
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidates, not anchors.
* `block_good`: the eq:ideal clauses give, a.s., the per-sample facts used by `block_kl` for the measurable
  components `compLoc` (l.7726-7734, l.7796-7800, separation of the centers);
* `block_branch_int`: the majorant integral `≤ (1+ε₁) f°` on `K_η` for both branches (l.7817-7834);
* `log_rep_le`, `block_numeric`: the final arithmetic of eq:blockavg (l.7862-7866). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter Topology InformationTheory
open scoped ENNReal NNReal ContDiff
open KineticRiesz KineticRiesz.LaneH

variable {d : ℕ} {s : ℝ}

theorem block_good (hd : 2 ≤ d) (hs : 0 < s ∧ s < d) {G : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} (hG0nn : ∀ z, 0 ≤ G 0 z)
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ)
    {L : ℕ} (hL : 1 ≤ L) {ℓ A : ℝ} (hℓ : 0 < ℓ) (hA0 : 0 < A)
    {π : Measure (Fin L → Pos d × Pos d)} {B r : ℝ}
    {sol : (Fin L → Pos d × Pos d) → ℝ → Phase d → ℝ}
    {comp : (Fin L → Pos d × Pos d) → Fin L → ℝ → Phase d → ℝ} {K : Set (Phase d)}
    {εL εm κ Rmax S m : ℝ} (hεm : εL ≤ εm) (hεm0 : 0 ≤ εm) (hεm1 : εm ≤ 1)
    (hRm : ∀ w ∈ tsupport (G (-A)), ‖w‖ ≤ Rmax) (hRp : ∀ w ∈ tsupport (G A), ‖w‖ ≤ Rmax)
    (hκ : A * r + Rmax + 1 ≤ κ) (hSm : ∀ z, G (-A) z ≤ S) (hSp : ∀ z, G A z ≤ S)
    (hκB : κ * ℓ < 4 * B) (hS0 : 0 ≤ S) {f : Phase d → ℝ} (hfnn : ∀ z, 0 ≤ f z) (hm0 : 0 < m)
    (hmK : ∀ z ∈ K, m ≤ f z)
    (hsum : ∀ᵐ ϖ ∂π, ∀ t ∈ Icc (-(A * ℓ)) (A * ℓ), ∀ z,
      sol ϖ t z = (1 / (L : ℝ)) * ∑ j, comp ϖ j t z)
    (hprob : ∀ᵐ ϖ ∂π, ∀ j, ∀ t ∈ Icc (-(A * ℓ)) (A * ℓ), IsProbDensity (comp ϖ j t))
    (hclose : ∀ᵐ ϖ ∂π, ∀ j, ∀ u ∈ Icc (-A) A, ∀ (y v : Pos d),
      |ℓ ^ d * comp ϖ j (u * ℓ) (ℓ • y, v) - G u (y - ℓ⁻¹ • (ϖ j).1 - u • (ϖ j).2, v - (ϖ j).2)|
        ≤ εL)
    (hsupp6 : ∀ᵐ ϖ ∂π, ∀ j, ∀ u ∈ Icc (-A) A, ∀ (y v : Pos d), comp ϖ j (u * ℓ) (ℓ • y, v) ≠ 0 →
      ∃ w ∈ tsupport (G u),
        ‖((y - ℓ⁻¹ • (ϖ j).1 - u • (ϖ j).2, v - (ϖ j).2) : Phase d) - w‖ ≤ εL)
    (hball : ∀ᵐ ϖ ∂π, ∀ j, ‖(ϖ j).1‖ ≤ r ∧ ‖(ϖ j).2‖ ≤ r)
    (hsep : ∀ᵐ ϖ ∂π, ∀ i j, i ≠ j → 8 * B < ‖(ϖ i).1 - (ϖ j).1‖)
    (hS' : ∀ᵐ ϖ ∂π, tsupport (sol ϖ (-(A * ℓ))) ⊆ K ∧
      tsupport (fun z => sol ϖ (A * ℓ) (swapPhase hd z)) ⊆ K) :
    ∀ᵐ ϖ ∂π, ∀ b : Bool,
      (∀ z, gBr hd sol (A * ℓ) (ϖ, b) z =
        (1 / (L : ℝ)) * ∑ j, compLoc hd sol (A * ℓ) (κ * ℓ) (ϖ, b) j z) ∧
      (∀ j z, 0 ≤ compLoc hd sol (A * ℓ) (κ * ℓ) (ϖ, b) j z) ∧
      (∀ j, ∫⁻ z, ENNReal.ofReal (compLoc hd sol (A * ℓ) (κ * ℓ) (ϖ, b) j z) = 1) ∧
      (∀ j z, compLoc hd sol (A * ℓ) (κ * ℓ) (ϖ, b) j z ≠ 0 → z ∈ K) ∧
      (∀ j z, ENNReal.ofReal (compLoc hd sol (A * ℓ) (κ * ℓ) (ϖ, b) j z) ≤
        majorant G (if b then A else -A) ℓ εm κ (zBr hd b z) (ϖ j)) ∧
      (∀ j z, compLoc hd sol (A * ℓ) (κ * ℓ) (ϖ, b) j z ≤ ((ℓ ^ d)⁻¹ * (S + 1) / m) * f z) := by
  set h := A * ℓ
  have hh0 : 0 ≤ h := by positivity
  have hth : h ∈ Icc (-h) h := ⟨by linarith, le_rfl⟩
  have hmh : -h ∈ Icc (-h) h := ⟨le_rfl, by linarith⟩
  have htm : -A * ℓ = -h := by simp only [h, neg_mul]
  have hSw := swapFirstTwo_isometry hd
  have hSc : Continuous (swapPhase hd) :=
    (hSw.2.2.2.comp continuous_fst).prodMk (hSw.2.2.2.comp continuous_snd)
  have hSS : ∀ z, swapPhase hd (swapPhase hd z) = z := fun z => by
    simp only [swapPhase, hSw.2.2.1]
  set ub : Bool → ℝ := fun b => if b then A else -A
  have hub : ∀ b, ub b ∈ Icc (-A) A := fun b => by
    cases b
    · simp only [ub, Bool.false_eq_true, ↓reduceIte]; exact ⟨le_rfl, by linarith⟩
    · simp only [ub, ↓reduceIte]; exact ⟨by linarith, le_rfl⟩
  have hgg : ∀ ϖ b z, gBr hd sol h (ϖ, b) z = sol ϖ (ub b * ℓ) (zBr hd b z) := fun ϖ b z => by
    cases b
    · simp only [gBr, ub, zBr, Bool.false_eq_true, ↓reduceIte, htm]
    · simp only [gBr, ub, zBr, ↓reduceIte, h]
  have htI : ∀ b, ub b * ℓ ∈ Icc (-h) h := fun b => by
    cases b
    · simp only [ub, Bool.false_eq_true, ↓reduceIte, htm]; exact hmh
    · simp only [ub, ↓reduceIte]; exact hth
  filter_upwards [hsum, hprob, hclose, hsupp6, hball, hsep, hS'] with ϖ h1 h2 h3 h4 h5 h6 h7
  intro b
  have hRu : ∀ w ∈ tsupport (G (ub b)), ‖w‖ ≤ Rmax := fun w hw => by
    cases b
    · exact hRm w hw
    · exact hRp w hw
  have hSu : ∀ z, G (ub b) z ≤ S := fun z => by
    cases b
    · exact hSm z
    · exact hSp z
  have hAu : |ub b| = A := by cases b <;> simp [ub, abs_of_pos hA0]
  have hloc : ∀ j z, comp ϖ j (ub b * ℓ) z ≠ 0 → ‖z.1 - (ϖ j).1‖ ≤ κ * ℓ := fun j z hne => by
    have := comp_loc (u := ub b) (ε := εm) hℓ hRu (h5 j).2
      (fun y v hne' => by
        obtain ⟨w, hw, hwd⟩ := h4 j (ub b) (hub b) y v hne'
        exact ⟨w, hw, hwd.trans hεm⟩) z hne
    refine this.trans ?_
    rw [mul_comm κ ℓ, hAu]
    refine mul_le_mul_of_nonneg_left ?_ hℓ.le
    linarith
  have hclose' : ∀ j (y v : Pos d), |ℓ ^ d * comp ϖ j (ub b * ℓ) (ℓ • y, v) -
      G (ub b) (y - ℓ⁻¹ • (ϖ j).1 - ub b • (ϖ j).2, v - (ϖ j).2)| ≤ εm := fun j y v =>
    (h3 j (ub b) (hub b) y v).trans hεm
  have hceq := comp_eq_loc hL (h1 _ (htI b)) ϖ h6 hκB hloc
  have hcp : ∀ j z, compLoc hd sol h (κ * ℓ) (ϖ, b) j z = comp ϖ j (ub b * ℓ) (zBr hd b z) :=
    fun j z => by
      rw [hceq j (zBr hd b z)]
      simp only [compLoc, hgg]
  have hnn : ∀ j z, 0 ≤ compLoc hd sol h (κ * ℓ) (ϖ, b) j z := fun j z => by
    rw [hcp]; exact (h2 j _ (htI b)).1 _
  have hK : ∀ j z, compLoc hd sol h (κ * ℓ) (ϖ, b) j z ≠ 0 → z ∈ K := fun j z hne => by
    have hg : gBr hd sol h (ϖ, b) z ≠ 0 := by
      intro h0; apply hne; simp only [compLoc, h0, mul_zero, ite_self]
    cases b
    · exact h7.1 (subset_tsupport _ hg)
    · exact h7.2 (subset_tsupport (fun z => sol ϖ h (swapPhase hd z)) hg)
  refine ⟨fun z => ?_, hnn, fun j => ?_, hK, fun j z => ?_, fun j z => ?_⟩
  · rw [hgg, h1 _ (htI b)]
    congr 1
    exact Finset.sum_congr rfl fun j _ => (hcp j z).symm
  · simp_rw [hcp]
    have hP := h2 j _ (htI b)
    have h1' : ∫⁻ z, ENNReal.ofReal (comp ϖ j (ub b * ℓ) z) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hP.2.1 (ae_of_all _ hP.1), hP.2.2,
        ENNReal.ofReal_one]
    cases b
    · exact h1'
    · let e : Phase d ≃ₜ Phase d :=
        { toFun := swapPhase hd, invFun := swapPhase hd, left_inv := hSS, right_inv := hSS,
          continuous_toFun := hSc, continuous_invFun := hSc }
      rw [← h1']
      exact (swapPhase_measurePreserving hd).lintegral_comp_emb e.measurableEmbedding
        (fun z => ENNReal.ofReal (comp ϖ j (ub true * ℓ) z))
  · rw [hcp]
    exact ofReal_comp_le_majorant hℓ (packet_nonneg hs hG0nn hG (ub b)) hεm0 (hclose' j)
      (hloc j) (zBr hd b z)
  · by_cases h0 : compLoc hd sol h (κ * ℓ) (ϖ, b) j z = 0
    · rw [h0]; exact mul_nonneg (by positivity) (hfnn z)
    · have hz := hK j z h0
      rw [hcp]
      have hb := comp_le (g := fun y v => G (ub b) (y - ℓ⁻¹ • (ϖ j).1 - ub b • (ϖ j).2, v - (ϖ j).2))
        hℓ (fun y v => hSu _) (hclose' j) (zBr hd b z)
      calc comp ϖ j (ub b * ℓ) (zBr hd b z) ≤ (ℓ ^ d)⁻¹ * (S + εm) := hb
        _ ≤ (ℓ ^ d)⁻¹ * (S + 1) := by gcongr
        _ = ((ℓ ^ d)⁻¹ * (S + 1) / m) * m := by field_simp
        _ ≤ ((ℓ ^ d)⁻¹ * (S + 1) / m) * f z :=
            mul_le_mul_of_nonneg_left (hmK z hz) (by positivity)

theorem block_branch_int (hd : 2 ≤ d) (hs : 0 < s ∧ s < d) {G : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} {Uplus Uminus : Phase d → Pos d} (hG0m : Measurable (G 0))
    (hG0nn : ∀ z, 0 ≤ G 0 z)
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ)
    (hUma : AEMeasurable Uminus (densMeas (G 0))) (hUpm : AEMeasurable Uplus (densMeas (G 0)))
    [IsProbabilityMeasure ((densMeas (G 0)).map Uminus)]
    [IsProbabilityMeasure ((densMeas (G 0)).map Uplus)]
    (hlaw : (densMeas (G 0)).map Uminus =
      (densMeas (G 0)).map (fun z => swapFirstTwo hd (Uplus z)))
    {positiveKind : Bool} {c p : Pos d → ℝ} (hc : RadialKind positiveKind c)
    (hp : RadialKind positiveKind p) {A ℓ : ℝ} (hA0 : 0 < A) (hℓ : 0 < ℓ)
    {cη pη : Pos d → ℝ} (hcη : Measurable cη) (hpη : IsProbDens pη) (hpηm : Measurable pη)
    {Zc Zp : ℝ} (hZc : 0 < Zc) (hZp : 0 < Zp)
    (hcle : ∀ x, cη x ≤ c x / Zc) (hple : ∀ x, pη x ≤ p x / Zp) {Mη : ℝ} (hMη : ∀ y, cη y ≤ Mη)
    (hMη0 : 0 ≤ Mη) {e κ : ℝ} (he0 : 0 ≤ e) (hκ0 : 0 ≤ κ) {Mc Mp : ℝ} (hMc : ∀ x, c x ≤ Mc)
    (hMp : ∀ y, p y ≤ Mp) {om m ε₁ : ℝ} (hom0 : 0 ≤ om) (hom1 : om ≤ 1) (hε₁ : 0 < ε₁)
    (hε₁1 : ε₁ ≤ 1) (hZ : 1 / (Zc * Zp) ≤ 1 + ε₁ / 8) (hωM : om * (Mc + Mp + 1) ≤ ε₁ * m / 8)
    (he : e * (Mη * κ ^ d * (volume (Metric.closedBall (0 : Pos d) 1)).toReal) ≤ ε₁ * m / 8)
    {K : Set (Phase d)} (hmK : ∀ z ∈ K, m ≤ fCirc c p (G 0) Uminus z)
    {RK RΦ ρ : ℝ} (hRK : ∀ z ∈ K, ‖z‖ ≤ RK)
    (hRΦ : ∀ w ∈ tsupport (G 0), ‖Φ (-A) w‖ ≤ RΦ ∧ ‖Φ A w‖ ≤ RΦ)
    (hρc : ∀ x Δ : Pos d, ‖Δ‖ ≤ ρ → c (x - Δ) ≤ c x + om)
    (hQL : ℓ * (A * (RK + RΦ) + RΦ) ≤ ρ)
    (hT1 : ∀ w ∈ tsupport (G 0), ∀ v : Pos d, p (v - (Φ (-A) w).2) ≤ p (v - Uminus w) + om)
    (hT2 : ∀ w ∈ tsupport (G 0), ∀ v : Pos d, p (v - (Φ A w).2) ≤ p (v - Uplus w) + om) :
    ∀ b, ∀ z ∈ K, ∫⁻ q, majorant G (if b then A else -A) ℓ e κ (zBr hd b z) q
      ∂((KineticRiesz.LaneG.densLaw cη).prod (KineticRiesz.LaneG.densLaw pη)) ≤
        ENNReal.ofReal ((1 + ε₁) * fCirc c p (G 0) Uminus z) := by
  have hSw := swapFirstTwo_isometry hd
  have hmA : -A ∈ Icc (-A) A := ⟨le_rfl, by linarith⟩
  have hpA : A ∈ Icc (-A) A := ⟨by linarith, le_rfl⟩
  have hshift : ∀ (u : ℝ), |u| = A → ∀ (z : Phase d) (w : Phase d), ‖z.2‖ ≤ RK →
      ‖Φ u w‖ ≤ RΦ → ‖ℓ • (u • (z.2 - (Φ u w).2) + (Φ u w).1)‖ ≤ ρ := by
    intro u hu z w hz2 hΦw
    have h1 : ‖(Φ u w).1‖ ≤ RΦ := (norm_fst_le _).trans hΦw
    have h2 : ‖(Φ u w).2‖ ≤ RΦ := (norm_snd_le _).trans hΦw
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hℓ]
    refine le_trans ?_ hQL
    refine mul_le_mul_of_nonneg_left ?_ hℓ.le
    calc ‖u • (z.2 - (Φ u w).2) + (Φ u w).1‖
        ≤ ‖u • (z.2 - (Φ u w).2)‖ + ‖(Φ u w).1‖ := norm_add_le _ _
      _ ≤ A * (‖z.2‖ + ‖(Φ u w).2‖) + ‖(Φ u w).1‖ := by
          rw [norm_smul, Real.norm_eq_abs, hu]
          gcongr
          exact norm_sub_le _ _
      _ ≤ A * (RK + RΦ) + RΦ := by gcongr
  intro b z hz
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, zBr]
    have hfz := fCirc_eq (c := c) hG0m hG0nn hUma hp.continuous z
    obtain ⟨hP0, hPM⟩ := integral_p_le (μ := (densMeas (G 0)).map Uminus) hp.continuous hp.1.1
      hMp z.2
    rw [hfz]
    refine majorant_int_le hs hG0m hG hA0 hmA hℓ hcη hpη hpηm hZc hZp hcle hple hMη hMη0 he0 hκ0
      hUma hp.continuous hp.1.1 hMp z hom0 (fun w hw => ?_) (fun w hw => hT1 w hw z.2)
      hε₁ hε₁1 hZ (hc.1.1 _) (herr_of (hMc _) hPM hom0 hom1 hωM) he (hfz ▸ hmK z hz)
    exact hρc z.1 _ (hshift (-A) (by rw [abs_neg, abs_of_pos hA0]) z w
      ((norm_snd_le _).trans (hRK z hz)) (hRΦ w hw).1)
  · simp only [↓reduceIte, zBr]
    set z' := swapPhase hd z
    have hz'1 : z'.1 = swapFirstTwo hd z.1 := rfl
    have hz'2 : z'.2 = swapFirstTwo hd z.2 := rfl
    have hfz : c z'.1 * ∫ y, p (z'.2 - y) ∂((densMeas (G 0)).map Uplus) =
        fCirc c p (G 0) Uminus z := by
      rw [← integral_G0_eq_map hG0m hG0nn hUpm hp.continuous, hz'1, hz'2]
      exact fCirc_swap hd hG0m hG0nn hUma hUpm hlaw hc.2.1 hp.2.1 hp.continuous z.1 z.2
    obtain ⟨hP0, hPM⟩ := integral_p_le (μ := (densMeas (G 0)).map Uplus) hp.continuous hp.1.1
      hMp z'.2
    rw [← hfz]
    refine majorant_int_le hs hG0m hG hA0 hpA hℓ hcη hpη hpηm hZc hZp hcle hple hMη hMη0 he0 hκ0
      hUpm hp.continuous hp.1.1 hMp z' hom0 (fun w hw => ?_) (fun w hw => hT2 w hw z'.2)
      hε₁ hε₁1 hZ (hc.1.1 _) (herr_of (hMc _) hPM hom0 hom1 hωM) he (hfz ▸ hmK z hz)
    have hz2 : ‖z'.2‖ ≤ RK := by rw [hz'2, hSw.1]; exact (norm_snd_le _).trans (hRK z hz)
    exact hρc z'.1 _ (hshift A (abs_of_pos hA0) z' w hz2 (hRΦ w hw).2)

theorem log_rep_le {k L : ℕ} (hL : 1 ≤ L) {s : ℝ} (hs : 0 < s) {S m : ℝ} (hS : 0 ≤ S) (hm : 0 < m) :
    Real.log (max 1 (((((L : ℝ) ^ (-1 / s)) ^ d)⁻¹ * (S + 1) / m) ^ k)) ≤
      k * (|Real.log ((S + 1) / m)| + (d : ℝ) / s * Real.log L) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
  have hR : 0 ≤ (k : ℝ) * (|Real.log ((S + 1) / m)| + (d : ℝ) / s * Real.log L) := by positivity
  set a := (((L : ℝ) ^ (-1 / s)) ^ d)⁻¹ * (S + 1) / m
  have ha : 0 < a := by positivity
  have hpow : (((L : ℝ) ^ (-1 / s)) ^ d)⁻¹ = (L : ℝ) ^ ((d : ℝ) / s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le, ← Real.rpow_neg hLpos.le]
    congr 1; ring
  have hloga : Real.log a = (d : ℝ) / s * Real.log L + Real.log ((S + 1) / m) := by
    simp only [a]
    rw [mul_div_assoc, Real.log_mul (by positivity) (by positivity), hpow,
      Real.log_rpow hLpos]
  rcases le_total (a ^ k) 1 with h | h
  · rw [max_eq_left h, Real.log_one]; exact hR
  · rw [max_eq_right h, Real.log_pow, hloga]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [le_abs_self (Real.log ((S + 1) / m))]

theorem block_numeric {k L : ℕ} (hL : 1 ≤ L) {ε δ e₁ Λ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ ε / 8)
    (he₁0 : 0 ≤ e₁) (he₁ : (k : ℝ) * e₁ ≤ ε / 8)
    (hrep : ((k : ℝ) * (k - 1) / L) * Λ ≤ ε / 2) {M₂ : ℝ} (hM₂ : 1 ≤ M₂) (hlogM₂ : Real.log M₂ ≤ Λ) :
    (1 - ((Finset.univ.filter (fun σ : Fin k → Fin L => Function.Injective σ))ᶜ.card : ℝ) /
        Fintype.card (Fin k → Fin L)) * Real.log ((1 + δ) * (1 + e₁) ^ k) +
      (((Finset.univ.filter (fun σ : Fin k → Fin L => Function.Injective σ))ᶜ.card : ℝ) /
        Fintype.card (Fin k → Fin L)) * Real.log M₂ ≤ ε := by
  set q : ℝ := ((Finset.univ.filter (fun σ : Fin k → Fin L => Function.Injective σ))ᶜ.card : ℝ) /
    Fintype.card (Fin k → Fin L)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hcard : (Fintype.card (Fin k → Fin L) : ℝ) = (L : ℝ) ^ k := by simp
  have hcpos : (0 : ℝ) < Fintype.card (Fin k → Fin L) := by rw [hcard]; positivity
  have hq0 : 0 ≤ q := by positivity
  have hcompl : (Finset.univ.filter (fun σ : Fin k → Fin L => Function.Injective σ))ᶜ =
      Finset.univ.filter (fun σ : Fin k → Fin L => ¬ Function.Injective σ) := by
    ext σ; simp
  have hq1 : q ≤ 1 := by
    rw [div_le_one hcpos]
    exact_mod_cast Finset.card_le_univ _
  have hqk : q ≤ (k : ℝ) * (k - 1) / L := by
    have h := card_not_injective_mul_le k L
    rw [← hcompl] at h
    have h' : ((Finset.univ.filter (fun σ : Fin k → Fin L => Function.Injective σ))ᶜ.card : ℝ) * L ≤
        k * (k - 1) * (L : ℝ) ^ k := by
      have : ((k * (k - 1) * L ^ k : ℕ) : ℝ) = k * ((k - 1 : ℕ) : ℝ) * (L : ℝ) ^ k := by push_cast; ring
      have hk1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) - 1 ∨ k = 0 := by
        rcases Nat.eq_zero_or_pos k with hk | hk
        · right; exact hk
        · left; rw [Nat.cast_sub hk]; simp
      rcases hk1 with hk1 | hk0
      · calc _ ≤ ((k * (k - 1) * L ^ k : ℕ) : ℝ) := by exact_mod_cast h
          _ = k * ((k - 1 : ℕ) : ℝ) * (L : ℝ) ^ k := this
          _ ≤ k * (k - 1) * (L : ℝ) ^ k := by gcongr
      · subst hk0
        have : (Finset.univ.filter (fun σ : Fin 0 → Fin L => Function.Injective σ))ᶜ.card = 0 := by
          rw [hcompl]; simp [Function.injective_of_subsingleton]
        rw [this]; simp
    simp only [q]
    rw [div_le_div_iff₀ hcpos hLpos, hcard]
    nlinarith [h']
  have hlog1 : Real.log ((1 + δ) * (1 + e₁) ^ k) ≤ ε / 4 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 + δ by linarith)
    have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + e₁ by linarith)
    have h3 : (k : ℝ) * Real.log (1 + e₁) ≤ k * e₁ := mul_le_mul_of_nonneg_left (by linarith)
      (by positivity)
    linarith
  have hlog1' : 0 ≤ Real.log ((1 + δ) * (1 + e₁) ^ k) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith)))
  have hlog2 : 0 ≤ Real.log M₂ := Real.log_nonneg hM₂
  have hA : (1 - q) * Real.log ((1 + δ) * (1 + e₁) ^ k) ≤ ε / 4 := by
    have : (1 - q) * Real.log ((1 + δ) * (1 + e₁) ^ k) ≤ 1 * Real.log ((1 + δ) * (1 + e₁) ^ k) :=
      mul_le_mul_of_nonneg_right (by linarith) hlog1'
    linarith
  have hB : q * Real.log M₂ ≤ ε / 2 := by
    calc q * Real.log M₂ ≤ ((k : ℝ) * (k - 1) / L) * Λ :=
          mul_le_mul hqk hlogM₂ hlog2 (le_trans hq0 hqk)
      _ ≤ ε / 2 := hrep
  have hε : 0 ≤ ε := by linarith [mul_nonneg (Nat.cast_nonneg k) he₁0]
  linarith

end KineticRiesz.Impl.LaneH
