module

public import KineticRiesz.Impl.LaneG.FailFiv5LowerSplit
public import KineticRiesz.Impl.LaneU.GlogChart
public import KineticRiesz.Impl.LaneG.I1C2Crude
public import KineticRiesz.Impl.LaneG.I1C2Window
public import KineticRiesz.Impl.LaneW.IsoVarFormula

/-!
# th:failure (iv), Fiv5 [CHART-LOWER] piece L4: E1 in every chart direction (lane F)

CHART_LOWER_SPLIT v1 (16527d73) `ChartE1GenP`, proved from the L3 pieces `IsoVarFormulaP`, `IsoVarOdeP` (premises until
L3 lands; then `chartE1Gen_holds` is one application). Route (source l.6540-6581): the staged `var1_bound_logcrude`
forward on `[0, h]` and, by time/velocity reversal (`revC`, also of the isolated field), on `[-h, 0]` (`e1_twosided_gen`),
with the isolated variation `ζ̂ t = D_z (grpConfig … t) ζ`. Its internal differences are those of pair `0` only,
`± 2 D_w y(t) ζ_w`, bounded by eq:logcrude through the chart (`chartPsi_crude`: staged `I1C2.Psi_crude` (j = 1) and lane U's
`Glog.norm_fderiv_chartQ_le`, reused with provenance R326); `‖ζ̂‖ ≤ (2 + C N²)‖ζ‖` uses the pair displacement bound of
`pairs_log_pkg`. Constants: `C₀ c N² a ≲ N²²`, `λ r⁻² Z₁ ≲ N²²`, stated with slack as `N⁵⁰`.
Author F; reviewer R.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt
open Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
  KineticRiesz.Impl.LaneG.Perturb
variable {d : ℕ}

/-- The isolated first variation commutes with velocity reversal. -/
theorem fderiv_intField_revC {m n : ℕ} (lam : ℝ) {X : Config d (m * n)} (hX : IntNoColl X) (U : Config d (m * n)) :
    fderiv ℝ (intField 0 lam) (revC X) (revC U) = revC (-(fderiv ℝ (intField 0 lam) X U)) := by
  have hX' : IntNoColl (revC X) := hX
  funext j
  rw [fderiv_intField_apply 0 lam hX']
  simp only [revC, Pi.neg_apply]
  rw [fderiv_intField_apply 0 lam hX]
  simp

/-- Reversal of the isolated variational equation. -/
theorem hasDerivWithinAt_rev_ivar {m n : ℕ} (lam : ℝ) {h : ℝ} {g ζ : ℝ → Config d (m * n)}
    (hgNC : ∀ t ∈ Icc (-h) h, IntNoColl (g t))
    (hζ : ∀ t ∈ Icc (-h) h, HasDerivWithinAt ζ (fderiv ℝ (intField 0 lam) (g t) (ζ t)) (Icc (-h) h) t) :
    ∀ t ∈ Icc 0 h, HasDerivWithinAt (fun t => revC (ζ (-t)))
      (fderiv ℝ (intField 0 lam) (revC (g (-t))) (revC (ζ (-t)))) (Icc 0 h) t := by
  intro t ht
  have hmaps : MapsTo (fun t : ℝ => -t) (Icc 0 h) (Icc (-h) h) :=
    fun u hu => ⟨by simp only; linarith [hu.1, hu.2], by simp only; linarith [hu.1, hu.2]⟩
  have hmt : -t ∈ Icc (-h) h := hmaps ht
  have hneg : HasDerivWithinAt (fun t : ℝ => -t) (-1) (Icc 0 h) t := (hasDerivAt_neg t).hasDerivWithinAt
  have h1 := (hζ (-t) hmt).scomp t hneg hmaps
  have h2 := (revCLM d (m * n)).hasFDerivAt.comp_hasDerivWithinAt t h1
  rw [fderiv_intField_revC lam (hgNC (-t) hmt)]
  rw [revCLM_apply, neg_one_smul] at h2
  exact h2

/-- **Two-sided E1** (`var1_bound_logcrude` forward on `[0, h]`, reversed on `[-h, 0]`) for pairs (`m = 2`) and a general
isolated variation `ζ`. -/
theorem e1_twosided_gen :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {n : ℕ} {lam h a c Nn r Z₁ K ρmin : ℝ}, 0 < lam → 0 ≤ a → 0 ≤ c → 0 < r →
      0 ≤ Z₁ → 0 ≤ K → ∀ {τ₀ : Fin n → ℝ}, (∀ i, 0 < τ₀ i) → 0 < ρmin →
      ∀ {x g v ζ : ℝ → Config d (2 * n)}, v 0 = ζ 0 →
      (∀ t ∈ Icc (-h) h, NoCollision (x t)) → (∀ t ∈ Icc (-h) h, IntNoColl (g t)) →
      (∀ t ∈ Icc (-h) h, HasDerivWithinAt v (fderiv ℝ (odeField 0 lam) (x t) (v t)) (Icc (-h) h) t) →
      (∀ t ∈ Icc (-h) h, HasDerivWithinAt ζ (fderiv ℝ (intField 0 lam) (g t) (ζ t)) (Icc (-h) h) t) →
      ∀ {ρ : Fin n → ℝ → ℝ}, (∀ i, ∀ t ∈ Icc (-h) h, ρmin ≤ ρ i t) →
      (∀ t ∈ Icc (-h) h, ∀ j j', j' ≠ j → grpOf j' = grpOf j → ρ (grpOf j) t ≤ ‖(g t j).1 - (g t j').1‖) →
      (∀ t ∈ Icc (-h) h, ∀ j, ‖(x t j).1 - (g t j).1‖ ≤ a * t ^ 2) →
      (∀ i, ∀ t ∈ Icc (-h) h, 4 * (a * t ^ 2) ≤ ρ i t) →
      (∀ i, ∀ t ∈ Icc (-h) h, t ^ 2 * Mint 0 lam 2 (2 * n) (ρ i t) ≤
        1 / 4 + K * t ^ 2 * τ₀ i ^ 2 / (τ₀ i ^ 2 + t ^ 2) ^ 2) →
      6 * lam * (r ^ 2)⁻¹ * h ^ 2 * Real.exp (K / 2) ≤ 1 / 4 →
      (∀ t ∈ Icc (-h) h, ∀ j j', j' ≠ j → grpOf j' = grpOf j →
        ‖(ζ t j).1 - (ζ t j').1‖ ≤ c * Nn ^ 2 * ‖(g t j).1 - (g t j').1‖) →
      (∀ t ∈ Icc (-h) h, ∀ j j', grpOf j' ≠ grpOf j → r ≤ ‖(x t j).1 - (x t j').1‖) →
      (∀ t ∈ Icc (-h) h, ∀ k, ‖(ζ t k).1‖ ≤ Z₁) →
      ∀ t ∈ Icc (-h) h, ∀ j,
        ‖(v t j).1 - (ζ t j).1‖ ≤
          2 * (C₀ * c * Nn ^ 2 * a * (1 + K) + 6 * lam * (r ^ 2)⁻¹ * Z₁) * Real.exp (K / 2) * t ^ 2 ∧
        ‖(v t j).2 - (ζ t j).2‖ ≤
          2 * (C₀ * c * Nn ^ 2 * a * (1 + K) + 6 * lam * (r ^ 2)⁻¹ * Z₁) * Real.exp (K / 2) * |t| := by
  obtain ⟨C₀, hC₀, hV⟩ := var1_bound_logcrude (d := d)
  refine ⟨C₀, hC₀, ?_⟩
  intro n lam h a c Nn r Z₁ K ρmin hlam ha hc hr hZ₁ hK τ₀ hτ₀ hρmin x g v ζ hv0 hxNC hgNC hv hζ ρ hρ hsg hxg
    hsm hMt hLT hcr hsep hζb t ht j
  have hpos : ∀ s ∈ Icc 0 h, s ∈ Icc (-h) h := fun s hs => ⟨by linarith [hs.1, hs.2], hs.2⟩
  have hneg : ∀ s ∈ Icc 0 h, -s ∈ Icc (-h) h := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1, hs.2]⟩
  by_cases h0 : 0 ≤ t
  · have hsub : Icc 0 h ⊆ Icc (-h) h := fun s hs => hpos s hs
    have hB := hV (m := 2) (T := h) hlam ha hc hr hZ₁ hK hτ₀ hρmin hv0 (fun s hs => hxNC s (hpos s hs))
      (fun s hs => hgNC s (hpos s hs)) (fun s hs => (hv s (hpos s hs)).mono hsub)
      (fun s hs => (hζ s (hpos s hs)).mono hsub)
      (fun i s hs => hρ i s (hpos s hs)) (fun s hs => hsg s (hpos s hs)) (fun s hs => hxg s (hpos s hs))
      (fun i s hs => hsm i s (hpos s hs)) (fun i s hs => hMt i s (hpos s hs)) hLT
      (fun s hs => hcr s (hpos s hs)) (fun s hs => hsep s (hpos s hs)) (fun s hs => hζb s (hpos s hs))
      t ⟨h0, ht.2⟩ j
    rw [abs_of_nonneg h0]
    exact hB
  · have hs : -t ∈ Icc 0 h := ⟨by linarith, by linarith [ht.1]⟩
    have hv0' : (fun s => revC (v (-s))) 0 = (fun s => revC (ζ (-s))) 0 := by
      simp only [neg_zero, hv0]
    have hB := hV (m := 2) (T := h) (x := fun s => revC (x (-s))) (g := fun s => revC (g (-s)))
      (ξ := fun s => revC (v (-s))) (ζ := fun s => revC (ζ (-s))) (ρ := fun i s => ρ i (-s))
      hlam ha hc hr hZ₁ hK hτ₀ hρmin hv0'
      (fun s hs => noCollision_revC (hxNC (-s) (hneg s hs)))
      (fun s hs => hgNC (-s) (hneg s hs))
      (hasDerivWithinAt_rev_var lam hxNC hv) (hasDerivWithinAt_rev_ivar lam hgNC hζ)
      (fun i s hs => hρ i (-s) (hneg s hs)) (fun s hs => hsg (-s) (hneg s hs))
      (fun s hs j => by simpa only [neg_sq, revC] using hxg (-s) (hneg s hs) j)
      (fun i s hs => by simpa only [neg_sq] using hsm i (-s) (hneg s hs))
      (fun i s hs => by simpa only [neg_sq] using hMt i (-s) (hneg s hs)) hLT
      (fun s hs => by simpa only [revC] using hcr (-s) (hneg s hs))
      (fun s hs => hsep (-s) (hneg s hs))
      (fun s hs => by simpa only [revC] using hζb (-s) (hneg s hs)) (-t) hs j
    simp only [neg_neg, revC, neg_sq] at hB
    rw [abs_of_neg (lt_of_not_ge h0)]
    rw [show (v t j).2 - (ζ t j).2 = -(-(v t j).2 - -(ζ t j).2) by abel, norm_neg]
    exact hB

end KineticRiesz.Impl.LaneG.FailEnt

namespace KineticRiesz.Impl.LaneG.FailEnt
open Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneU
variable {d : ℕ}

/-- eq:logcrude (`j = 1`) for the chart parameter: `‖D_w y(t)‖ ≤ C N² ‖y(t)‖`, uniformly on the cap. -/
theorem chartPsi_crude {lam : ℝ} (hlam : 0 < lam) {K : Set (PairParam d)} (hK : IsCompact K)
    (hKdom : ∀ κ ∈ K, IsPairParamDomain 0 κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ σ : ℝ, |σ| ≤ 1 → ∀ e : Pos d, ‖e‖ = 1 → ∀ (b u₀ : ℝ) (c : Pos d),
      ‖c‖ = 1 → ∀ w : Pos d, ‖‖w‖⁻¹ • w - e‖ ≤ 1 / 2 → chartK σ e b u₀ c w ∈ K → ∀ t : ℝ,
      |t| ≤ (N : ℝ) ^ (-(1000 : ℝ)) →
      ‖fderiv ℝ (fun w' : Pos d => (I1C2.Psi lam N (chartK σ e b u₀ c w') t 0).1) w‖ ≤
        C * (N : ℝ) ^ 2 * ‖(I1C2.Psi lam N (chartK σ e b u₀ c w) t 0).1‖ := by
  obtain ⟨C₁, hC₁⟩ := I1C2.Psi_crude (H := 1000) hlam (by norm_num) hK hKdom
  obtain ⟨p₁, hp₁, hp⟩ := I1C2.compact_p_lower hK hKdom
  refine ⟨max C₁ 0 * (1 + 10 / p₁), by positivity, ?_⟩
  filter_upwards [hC₁] with N hN
  intro σ hσ e he b u₀ c hc w hcap hκ t ht
  have hwp : p₁ ≤ ‖w‖ := hp _ hκ
  have hw0 : 0 < ‖w‖ := hp₁.trans_le hwp
  have hw : w ≠ 0 := norm_pos_iff.1 hw0
  have hm : ‖w‖⁻¹ • w + e ≠ 0 := by
    have := Glog.cap_add_norm_ge e w he hcap
    exact norm_pos_iff.1 (by linarith)
  set q := Glog.chartQ σ e b u₀ c w with hqdef
  set φ : ℝ × Pos d × Pos d → Pos d := fun q => (I1C2.Psi lam N (q.1, b, q.2.1, q.2.2, u₀) t 0).1 with hφ
  have hcomp : (fun w' : Pos d => (I1C2.Psi lam N (chartK σ e b u₀ c w') t 0).1) = φ ∘ Glog.chartQ σ e b u₀ c := by
    funext w'; rfl
  have hqpos : 0 < q.1 := hw0
  have hφd : DifferentiableAt ℝ φ q := by
    have hP := I1C2.contDiffOn_Psi (d := d) lam N ((hKdom _ hκ).2.2.1 rfl) u₀ t
    have h2 := hP.contDiffAt ((isOpen_lt continuous_const continuous_fst).mem_nhds hqpos)
    have h3 : ContDiffAt ℝ 2 φ q := contDiffAt_fst.comp q h2
    exact h3.differentiableAt (by norm_num)
  have hQd := Glog.differentiableAt_chartQ σ e b u₀ c w hw hm
  rw [hcomp, fderiv_comp w hφd hQd]
  have hQ := Glog.norm_fderiv_chartQ_le σ e b u₀ c w hσ he hc hw hcap
  have hQ' : ‖fderiv ℝ (Glog.chartQ σ e b u₀ c) w‖ ≤ 1 + 10 / p₁ := by
    refine hQ.trans ?_
    gcongr
  have hcr := (hN _ hκ t ht 1 (by norm_num)).1
  rw [norm_iteratedFDeriv_one] at hcr
  have hcr' : ‖fderiv ℝ φ q‖ ≤ max C₁ 0 * (N : ℝ) ^ 2 * ‖(I1C2.Psi lam N (chartK σ e b u₀ c w) t 0).1‖ := by
    refine hcr.trans ?_
    gcongr
    exact le_max_left _ _
  calc ‖(fderiv ℝ φ q).comp (fderiv ℝ (Glog.chartQ σ e b u₀ c) w)‖
      ≤ ‖fderiv ℝ φ q‖ * ‖fderiv ℝ (Glog.chartQ σ e b u₀ c) w‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (max C₁ 0 * (N : ℝ) ^ 2 * ‖(I1C2.Psi lam N (chartK σ e b u₀ c w) t 0).1‖) * (1 + 10 / p₁) := by
        gcongr
    _ = _ := by ring

end KineticRiesz.Impl.LaneG.FailEnt

namespace KineticRiesz.Impl.LaneG.FailEnt

variable {d : ℕ}
open Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneU

/-- Chart translation/boost coordinates of a direction are bounded by its norm. -/
theorem dirC_norm_le {n k : ℕ} (l : Fin n) (ζ : Fiv5In d k) (i : Fin n) :
    ‖(if h : i.val < k - 1 then (ζ.1 ⟨i.val, h⟩).1 else if i = l then ζ.2.2 else 0)‖ ≤ ‖ζ‖ := by
  split_ifs with h1 h2
  · exact (norm_fst_le _).trans ((norm_le_pi_norm ζ.1 _).trans (norm_fst_le ζ))
  · exact (norm_snd_le _).trans (norm_snd_le ζ)
  · simp

theorem dirP_norm_le {n k : ℕ} (ζ : Fiv5In d k) (i : Fin n) :
    ‖(if h : i.val < k - 1 then (ζ.1 ⟨i.val, h⟩).2 else 0)‖ ≤ ‖ζ‖ := by
  split_ifs with h1
  · exact (norm_snd_le _).trans ((norm_le_pi_norm ζ.1 _).trans (norm_fst_le ζ))
  · simp

theorem dirW_norm_le {k : ℕ} (ζ : Fiv5In d k) : ‖ζ.2.1‖ ≤ ‖ζ‖ :=
  (norm_fst_le _).trans (norm_snd_le ζ)

/-- Member `1` of the I1-C2 witness is the negative of member `0`, also after `D_w`. -/
theorem fderiv_chartPsi_one (lam : ℝ) (N : ℕ) (σ : ℝ) (e : Pos d) (b u₀ : ℝ) (c w : Pos d) (t : ℝ) :
    fderiv ℝ (fun w' : Pos d => (I1C2.Psi lam N (chartK σ e b u₀ c w') t 1).1) w =
      -fderiv ℝ (fun w' : Pos d => (I1C2.Psi lam N (chartK σ e b u₀ c w') t 0).1) w := by
  have : (fun w' : Pos d => (I1C2.Psi lam N (chartK σ e b u₀ c w') t 1).1) =
      fun w' => -(I1C2.Psi lam N (chartK σ e b u₀ c w') t 0).1 := by funext w'; rfl
  rw [this]
  exact fderiv_neg

theorem chartPsi_one_fst (lam : ℝ) (N : ℕ) (κ : PairParam d) (t : ℝ) :
    (I1C2.Psi lam N κ t 1).1 = -(I1C2.Psi lam N κ t 0).1 := rfl

theorem norm_add_self' (x : Pos d) : ‖x + x‖ = 2 * ‖x‖ := by
  rw [← two_smul ℝ x, norm_smul]; norm_num

theorem crude_pair_step {D : Pos d →L[ℝ] Pos d} {y u : Pos d} {C Z X2 : ℝ} (hD : ‖D‖ ≤ C * X2 * ‖y‖)
    (hu : ‖u‖ ≤ Z) (hC : 0 ≤ C) (hX2 : 0 ≤ X2) : ‖D u + D u‖ ≤ C * Z * X2 * ‖y + y‖ := by
  rw [norm_add_self', norm_add_self']
  calc 2 * ‖D u‖ ≤ 2 * (‖D‖ * ‖u‖) := by gcongr; exact D.le_opNorm u
    _ ≤ 2 * ((C * X2 * ‖y‖) * Z) := by gcongr
    _ = C * Z * X2 * (2 * ‖y‖) := by ring

/-- **L4 (CHART_LOWER_SPLIT `ChartE1GenP`)**, with the L3 pieces `IsoVarFormulaP`, `IsoVarOdeP` as premises. -/
theorem chart_e1_gen_of_iso (d : ℕ) (hF : ChartLowerSplit.IsoVarFormulaP d) (hO : ChartLowerSplit.IsoVarOdeP d) :
    ChartLowerSplit.ChartE1GenP d := by
  intro hd lam hlam K hK hKdom R Cst hCst
  obtain ⟨C₀, hC₀, hE⟩ := e1_twosided_gen (d := d)
  obtain ⟨Ccr, hCcr, hcrN⟩ := chartPsi_crude hlam hK hKdom
  obtain ⟨N₆, hN₆⟩ := eventually_atTop.1 hcrN
  obtain ⟨Kb, hKb, hP⟩ := Perturb.pairs_log_pkg (ρP := max R 1) (D := 3) hlam rfl hK hKdom
  obtain ⟨N₁, hN₁⟩ := hP Cst hCst
  set E := Real.exp (Kb / 2) with hEdef
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  obtain ⟨N₄, hN₄⟩ := Perturb.eventually_le_of_tendsto_zero (tendsto_lipL_zero (d := d))
    (ε := 1 / (24 * lam * E)) (by positivity)
  obtain ⟨N₅, hN₅⟩ := Perturb.eventually_le_of_tendsto_zero (tendsto_accelA_zero (d := d))
    (ε := 1 / Cst) (by positivity)
  refine ⟨2 * (C₀ * Ccr * Cst * (1 + Kb) + 6 * lam * (2 + Ccr)) * E, by positivity,
    max 1 (max N₁ (max N₄ (max N₅ N₆))), ?_⟩
  intro n hn hn0 k hk l hl σ hσ ρ pr δa z hz x hx hmot ζ v hv0 hv
  simp only [max_le_iff] at hn
  obtain ⟨hn1, hnN₁, hnN₄, hnN₅, hnN₆⟩ := hn
  set h := stepH 1000 (2 * n) with hhdef
  set B := sepB 3 (2 * n) with hBdef
  have hB : 0 < B := Perturb.sepB_pos (by omega)
  have hh : 0 < h := Perturb.stepH_pos (by omega)
  set X : ℝ := ((2 * n : ℕ) : ℝ) with hXdef
  have hX1 : 1 ≤ X := by rw [hXdef]; exact_mod_cast (show 1 ≤ 2 * n by omega)
  have hh1 : h ≤ 1 := by
    rw [hhdef, stepH]; exact Real.rpow_le_one_of_one_le_of_nonpos hX1 (by norm_num)
  have hB1 : B ≤ 1 := by
    rw [hBdef, sepB]; exact Real.rpow_le_one_of_one_le_of_nonpos hX1 (by norm_num)
  set W := chartW lam σ ρ pr z with hWdef
  set g : ℝ → Config d (2 * n) := fun t => grpConfig (chartC l ρ z) (chartP ρ z) W t with hgdef
  have hpk := fun i => hN₁ (2 * n) hnN₁ (W i) (orbits_of_fiv5SIn hlam hn0 hKdom hz i)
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
    exact (hmot t ht j).1.trans_eq (by rw [hadef]; ring)
  have hsm' : ∀ i, ∀ t ∈ Icc (-h) h, 4 * (a * t ^ 2) ≤ ρw i t := fun i t ht => by
    have h1 := hsm i t ht
    simp only [accelA, ↓reduceIte] at h1
    have h0 : 0 ≤ a * t ^ 2 := by positivity
    have h2 : 2 * (Cst * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ)) * E * t ^ 2 = 2 * (a * t ^ 2) * E := by rw [hadef]; ring
    rw [h2] at h1
    nlinarith
  have hinv := sepB_inv_sq_le (N := 2 * n) (by omega)
  have hLT : 6 * lam * (B ^ 2)⁻¹ * h ^ 2 * E ≤ 1 / 4 := by
    have h4 := hN₄ (2 * n) hnN₄
    simp only [lipL, ↓reduceIte] at h4
    have hc : 0 < 24 * lam * E := by positivity
    rw [le_div_iff₀ hc] at h4
    have hh2 : 0 ≤ h ^ 2 := sq_nonneg _
    calc 6 * lam * (B ^ 2)⁻¹ * h ^ 2 * E ≤ 6 * lam * ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) * h ^ 2 * E := by gcongr
      _ = ((2 * n : ℕ) : ℝ) ^ (20 : ℝ) * h ^ 2 * (24 * lam * E) / 4 := by ring
      _ ≤ 1 / 4 := by linarith
  have hah : a * h ^ 2 ≤ B := by
    have h5 := hN₅ (2 * n) hnN₅
    simp only [accelA, ↓reduceIte] at h5
    rw [div_le_div_iff₀ hB hCst] at h5
    rw [hadef]; nlinarith
  have hsep : ∀ t ∈ Icc (-h) h, ∀ j j', Perturb.grpOf j' ≠ Perturb.grpOf j → B ≤ ‖(x t j).1 - (x t j').1‖ := by
    intro t ht j j' hg
    have hat : a * t ^ 2 ≤ B := by
      have : t ^ 2 ≤ h ^ 2 := sq_le_sq' (by linarith [ht.1]) ht.2
      nlinarith
    have hCC := hz.2.1 _ _ hg
    set i := Perturb.grpOf j
    set i' := Perturb.grpOf j'
    have hPi : ‖chartP ρ z i‖ ≤ max R 1 := (hz.1 i).2.trans (le_max_left _ _)
    have hPi' : ‖chartP ρ z i'‖ ≤ max R 1 := (hz.1 i').2.trans (le_max_left _ _)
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
  -- chart smoothness hypotheses
  have hκ := hz.2.2.2.2.2.2.1
  have hb : 0 < pr.1 := (hKdom _ hκ).2.2.1 rfl
  have hcap := hz.2.2.2.2.2.1
  have he1 := norm_capRef hd σ
  have hw : z.2.1 ≠ 0 := by
    intro h0
    rw [h0] at hcap
    simp only [norm_zero, inv_zero, smul_zero, zero_sub, norm_neg] at hcap
    linarith
  have hne : ‖z.2.1‖⁻¹ • z.2.1 + capRef d σ ≠ 0 := by
    intro h0
    have h3 : ‖z.2.1‖⁻¹ • z.2.1 - capRef d σ = (-2 : ℝ) • capRef d σ := by
      rw [eq_neg_of_add_eq_zero_left h0]; module
    rw [h3, norm_smul, he1] at hcap
    norm_num at hcap
  have hσ1 : |σ| ≤ 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hW0 : W ⟨0, hn0⟩ = I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1) := by
    funext t'; simp [hWdef, chartW]
  -- eq:logcrude and the size of the isolated pair-0 variation
  have hcrude : ∀ t ∈ Icc (-h) h,
      ‖fderiv ℝ (fun w' : Pos d => (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t 0).1) z.2.1‖ ≤
        Ccr * X ^ 2 * ‖(I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1) t 0).1‖ := by
    intro t ht
    have := hN₆ (2 * n) hnN₆ σ hσ1 (capRef d σ) he1 pr.1 pr.2.1 pr.2.2 hz.2.2.2.1 z.2.1 hcap hκ t
      (abs_le.2 ⟨by rw [hhdef, stepH] at ht; exact ht.1, by rw [hhdef, stepH] at ht; exact ht.2⟩)
    simpa [hXdef] using this
  have hy1 : ∀ t ∈ Icc (-h) h, ∀ a' : Fin 2,
      ‖(I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1) t a').1‖ ≤ 1 := by
    intro t ht a'
    have := hdisp ⟨0, hn0⟩ 0 (by simp) t ht a'
    rw [smul_zero, zero_add, hW0] at this
    linarith
  have hDa : ∀ t ∈ Icc (-h) h, ∀ a' : Fin 2,
      ‖fderiv ℝ (fun w' : Pos d => (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t a').1)
          z.2.1 ζ.2.1‖ ≤ Ccr * X ^ 2 * ‖ζ‖ := by
    intro t ht a'
    have hD0 : ‖fderiv ℝ (fun w' : Pos d =>
        (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t 0).1) z.2.1 ζ.2.1‖ ≤
          Ccr * X ^ 2 * ‖ζ‖ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have h1 := hcrude t ht
      have h2 := hy1 t ht 0
      have h3 := dirW_norm_le ζ
      calc _ ≤ (Ccr * X ^ 2 * ‖(I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1) t 0).1‖) *
            ‖ζ‖ := by gcongr
        _ ≤ (Ccr * X ^ 2 * 1) * ‖ζ‖ := by gcongr
        _ = _ := by ring
    fin_cases a'
    · exact hD0
    · simp only [Fin.mk_one]
      rw [fderiv_chartPsi_one, neg_apply, norm_neg]
      exact hD0
  have hfm := fun t => (hF lam n k hn0 l σ ρ pr z hb hw hne t).2.1 ζ
  -- the hypotheses of the two-sided E1
  have hv0' : v 0 = (fun t => fderiv ℝ (fun z' : Fiv5In d k =>
      grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ) 0 := by
    rw [hv0]; rfl
  have hζ : ∀ t ∈ Icc (-h) h, HasDerivWithinAt (fun t => fderiv ℝ (fun z' : Fiv5In d k =>
      grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ)
      (fderiv ℝ (Perturb.intField 0 lam) (g t) ((fun t => fderiv ℝ (fun z' : Fiv5In d k =>
      grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ) t)) (Icc (-h) h) t :=
    fun t _ => ((hO hd lam hlam K hKdom R δa n k hn0 hk l σ hσ ρ pr z hz ζ t).2).hasDerivWithinAt
  have hcr : ∀ t ∈ Icc (-h) h, ∀ j j', j' ≠ j → Perturb.grpOf j' = Perturb.grpOf j →
      ‖((fun t => fderiv ℝ (fun z' : Fiv5In d k =>
          grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ) t j).1 -
        ((fun t => fderiv ℝ (fun z' : Fiv5In d k =>
          grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ) t j').1‖ ≤
        (Ccr * ‖ζ‖) * X ^ 2 * ‖(g t j).1 - (g t j').1‖ := by
    intro t ht j j' hjj hg
    obtain ⟨⟨a₁, i⟩, rfl⟩ := finProdFinEquiv.surjective j
    obtain ⟨⟨a₂, i'⟩, rfl⟩ := finProdFinEquiv.surjective j'
    have hii : i = i' := by simpa [Perturb.grpOf] using hg.symm
    subst hii
    have ha12 : a₂ ≠ a₁ := fun h12 => hjj (by rw [h12])
    rw [grpConfig_fst_sub_same _ _ _ _ hg]
    simp only [Perturb.grpOf, Equiv.symm_apply_apply]
    rw [hfm t, hfm t]
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, hn0⟩ := Fin.ext hi
      subst hi0
      simp only [↓reduceIte, add_sub_add_left_eq_sub, hW0]
      fin_cases a₁ <;> fin_cases a₂
      · exact absurd rfl ha12
      · simp only [Fin.zero_eta, Fin.mk_one]
        rw [fderiv_chartPsi_one, chartPsi_one_fst, neg_apply, sub_neg_eq_add, sub_neg_eq_add]
        exact crude_pair_step (hcrude t ht) (dirW_norm_le ζ) hCcr (sq_nonneg X)
      · simp only [Fin.zero_eta, Fin.mk_one]
        rw [fderiv_chartPsi_one, chartPsi_one_fst, neg_apply, neg_sub_left, neg_sub_left, norm_neg, norm_neg]
        exact crude_pair_step (hcrude t ht) (dirW_norm_le ζ) hCcr (sq_nonneg X)
      · exact absurd rfl ha12
    · simp only [hi, ↓reduceIte, add_zero, sub_self, norm_zero]
      positivity
  have hZ₁ : 0 ≤ (2 + Ccr * X ^ 2) * ‖ζ‖ := by positivity
  have hζb : ∀ t ∈ Icc (-h) h, ∀ k', ‖((fun t => fderiv ℝ (fun z' : Fiv5In d k =>
      grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ) t k').1‖ ≤ (2 + Ccr * X ^ 2) * ‖ζ‖ := by
    intro t ht k'
    obtain ⟨⟨a₁, i⟩, rfl⟩ := finProdFinEquiv.surjective k'
    simp only
    rw [hfm t]
    have ht1 : |t| ≤ 1 := (abs_le.2 ⟨ht.1, ht.2⟩).trans hh1
    have h1 := dirC_norm_le l ζ i
    have h2 := dirP_norm_le (n := n) ζ i
    have h3 : ‖(if i.val = 0 then fderiv ℝ (fun w' : Pos d =>
        (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t a₁).1) z.2.1 ζ.2.1 else 0)‖ ≤
          Ccr * X ^ 2 * ‖ζ‖ := by
      split_ifs
      · exact hDa t ht a₁
      · simp only [norm_zero]; positivity
    have h4 : ‖t • (if h : i.val < k - 1 then (ζ.1 ⟨i.val, h⟩).2 else 0)‖ ≤ ‖ζ‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc _ ≤ 1 * ‖ζ‖ := by gcongr
        _ = ‖ζ‖ := one_mul _
    calc _ ≤ ‖(if h : i.val < k - 1 then (ζ.1 ⟨i.val, h⟩).1 else if i = l then ζ.2.2 else 0)‖ +
          ‖t • (if h : i.val < k - 1 then (ζ.1 ⟨i.val, h⟩).2 else 0)‖ +
          ‖(if i.val = 0 then fderiv ℝ (fun w' : Pos d =>
            (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t a₁).1) z.2.1 ζ.2.1 else 0)‖ :=
          norm_add₃_le
      _ ≤ ‖ζ‖ + ‖ζ‖ + Ccr * X ^ 2 * ‖ζ‖ := by gcongr
      _ = _ := by ring
  have hc : 0 ≤ Ccr * ‖ζ‖ := by positivity
  have hEE := hE (n := n) (lam := lam) (h := h) (a := a) (c := Ccr * ‖ζ‖) (Nn := X) (r := B)
    (Z₁ := (2 + Ccr * X ^ 2) * ‖ζ‖) (K := Kb) (ρmin := ρmin) hlam ha hc hB hZ₁ hKb hτ₀ hρmin
    (x := x) (g := g) (v := v) hv0' hx.2.1 hgNC hv hζ hρ hsg hxg hsm' hMt hLT hcr hsep hζb
  intro t ht j
  obtain ⟨h1, h2⟩ := hEE t ht j
  have hζ0 := norm_nonneg ζ
  have hE0 : 0 ≤ E := by positivity
  have hX20 : 0 ≤ X ^ (20 : ℝ) := by positivity
  have hX22 : X ^ 2 * X ^ (20 : ℝ) ≤ X ^ (50 : ℝ) := by
    rw [show X ^ 2 = X ^ (2 : ℝ) by norm_cast, ← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hX2 : 1 ≤ X ^ 2 := one_le_pow₀ hX1
  have hZ : (2 + Ccr * X ^ 2) * ‖ζ‖ ≤ (2 + Ccr) * X ^ 2 * ‖ζ‖ := by
    have h2 : 2 + Ccr * X ^ 2 ≤ (2 + Ccr) * X ^ 2 := by linarith [hX2]
    exact mul_le_mul_of_nonneg_right h2 hζ0
  have key : 2 * (C₀ * (Ccr * ‖ζ‖) * X ^ 2 * a * (1 + Kb) + 6 * lam * (B ^ 2)⁻¹ * ((2 + Ccr * X ^ 2) * ‖ζ‖)) * E ≤
      2 * (C₀ * Ccr * Cst * (1 + Kb) + 6 * lam * (2 + Ccr)) * E * X ^ (50 : ℝ) * ‖ζ‖ := by
    calc _ ≤ 2 * (C₀ * (Ccr * ‖ζ‖) * X ^ 2 * a * (1 + Kb) + 6 * lam * X ^ (20 : ℝ) * ((2 + Ccr) * X ^ 2 * ‖ζ‖)) * E := by
          gcongr
      _ = 2 * (C₀ * Ccr * Cst * (1 + Kb) + 6 * lam * (2 + Ccr)) * E * (X ^ 2 * X ^ (20 : ℝ)) * ‖ζ‖ := by
          rw [hadef]; ring
      _ ≤ _ := by gcongr
  constructor
  · refine h1.trans ?_
    calc _ = 2 * (C₀ * (Ccr * ‖ζ‖) * X ^ 2 * a * (1 + Kb) + 6 * lam * (B ^ 2)⁻¹ * ((2 + Ccr * X ^ 2) * ‖ζ‖)) * E *
          t ^ 2 := rfl
      _ ≤ (2 * (C₀ * Ccr * Cst * (1 + Kb) + 6 * lam * (2 + Ccr)) * E * X ^ (50 : ℝ) * ‖ζ‖) * t ^ 2 := by gcongr
      _ = _ := by ring
  · refine h2.trans ?_
    calc _ = 2 * (C₀ * (Ccr * ‖ζ‖) * X ^ 2 * a * (1 + Kb) + 6 * lam * (B ^ 2)⁻¹ * ((2 + Ccr * X ^ 2) * ‖ζ‖)) * E *
          |t| := rfl
      _ ≤ (2 * (C₀ * Ccr * Cst * (1 + Kb) + 6 * lam * (2 + Ccr)) * E * X ^ (50 : ℝ) * ‖ζ‖) * |t| := by gcongr
      _ = _ := by ring

/-- **L4 with L3a discharged** by lane W's staged `isoVarFormula_holds` (R339); only L3b `IsoVarOdeP` remains a premise. -/
theorem chart_e1_gen_of_ode (d : ℕ) (hO : ChartLowerSplit.IsoVarOdeP d) : ChartLowerSplit.ChartE1GenP d :=
  chart_e1_gen_of_iso d (KineticRiesz.Impl.LaneW.isoVarFormula_holds d) hO

end KineticRiesz.Impl.LaneG.FailEnt
