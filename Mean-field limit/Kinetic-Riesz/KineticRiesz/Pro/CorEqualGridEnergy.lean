module
public import KineticRiesz.Pro.CorEqualAlongResidual
public import KineticRiesz.Pro.ThMainGridTails
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.EqualGrid
open MeasureTheory Set Filter Topology Metric InformationTheory
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Pro.Class
open KineticRiesz.Pro.ThMain KineticRiesz.Impl.LaneG.Failure KineticRiesz.LaneG
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassPathMeas
variable {d q k : ℕ} {hq : 2*q ≤ d} {s T : ℝ} {f : Phase d → ℝ}
variable {Φ : ℝ → Phase d → Phase d} {I : ℕ → ℕ}


open KineticRiesz.Impl.LaneA.LemEstSelf KineticRiesz.Impl.LaneA.ThClassWithinGrid
open KineticRiesz.Impl.LaneA.ThClass KineticRiesz.Impl.LaneA.ThClassSubmult

variable {β θ δ : ℝ}
variable {Ξ : (n : ℕ) → Measure (DataSp d q n (side β n q))}
variable {P : (n : ℕ) → Measure (Config d (count β q n))}
variable {M C : ℝ≥0∞} {ν : Phase d → ℝ} {b : ℕ → ℝ} {w : ℕ → Measure (Phase d)}
variable [∀ n, IsProbabilityMeasure (w n)]

theorem exact_grid_rate (hβ : 0 ≤ β) (hrate : β*max (s-q) 0 < 1)
    (hs : 0 < s) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∃ M : ℕ,
      (∀ i l, 0 < side β n q i l) ∧ (∀ i l, side β n q i l ≤ M) ∧
      C₀ * (count β q n:ℝ)⁻¹ * (1 + Real.log M) * (M:ℝ)^(s+max ((q:ℝ)-s) 0) ≤ e n := by
  let a := s + max ((q : ℝ) - s) 0
  have ha0 : 0 ≤ a := by unfold a; positivity
  have haq : β*(a-q) < 1 := by
    have he : a - (q:ℝ) = max (s-q) 0 := by
      unfold a
      rcases le_total s q with h|h
      · rw [max_eq_left (by linarith),max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith),max_eq_left (by linarith)]; ring
    rwa [he]
  have hnlim : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨fun n => C₀*selfRate β a q n,by
    simpa using ((tendsto_selfRate q haq).comp hnlim).const_mul C₀,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hnr : (0:ℝ) < n := by exact_mod_cast (show 0 < n from zero_lt_one.trans_le hn)
  let m := ⌈(n:ℝ)^β⌉₊
  have hmr : (0:ℝ) < m := by exact_mod_cast (Nat.ceil_pos.2 (Real.rpow_pos_of_pos hnr β))
  have hm1 : (1:ℝ) ≤ m := by
    exact_mod_cast (Nat.ceil_pos.2 (Real.rpow_pos_of_pos hnr β))
  obtain ⟨hmlo,hmhi⟩ := ceil_window hβ hn
  have hm5 : (m:ℝ) ≤ 5*(n:ℝ)^β := hmhi.trans (by linarith [Real.rpow_nonneg hnr.le β])
  have hD : 0 < ((n:ℝ)/2) * ((n:ℝ)^β/2)^q := by positivity
  have hN : ((n:ℝ)/2)*((n:ℝ)^β/2)^q ≤ (count β q n:ℝ) := by
    unfold count
    push_cast
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (by linarith [hmlo]) q)
      (by positivity) hnr.le
  have hlogM : 0 ≤ 1 + Real.log m := by linarith [Real.log_nonneg hm1]
  have hlog : 1 + Real.log m ≤ 1 + Real.log (5*(n:ℝ)^β) := by
    linarith [Real.log_le_log hmr hm5]
  have hpowM : (m:ℝ)^a ≤ (5*(n:ℝ)^β)^a := Real.rpow_le_rpow hmr.le hm5 ha0
  refine ⟨m,(side_pos (zero_lt_one.trans_le hn)),(fun _ _ => le_rfl),?_⟩
  change C₀ * (count β q n:ℝ)⁻¹ * (1 + Real.log m) * (m:ℝ)^a ≤ C₀*selfRate β a q n
  have he1 : C₀*(count β q n:ℝ)⁻¹ ≤ C₀*(((n:ℝ)/2)*((n:ℝ)^β/2)^q)⁻¹ :=
    mul_le_mul_of_nonneg_left (inv_anti₀ hD hN) hC₀
  have he0 : 0 ≤ C₀*(((n:ℝ)/2)*((n:ℝ)^β/2)^q)⁻¹ := by positivity
  have he2 := mul_le_mul he1 hlog hlogM he0
  refine (mul_le_mul he2 hpowM (by positivity) (mul_nonneg he0 (hlogM.trans hlog))).trans_eq ?_
  unfold selfRate
  ring

theorem own_rate_common (hq0 : 0 < q) (hs : 0 < s) (hδ : 0 < δ)
    (hβ : 0 ≤ β) (hrate : β*max (s-q) 0 < 1) (hθ : 0 < θ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ N in atTop, ∀ ξ : DataSp d q N (side β N q), NoiseOK θ ξ.2.1 ξ.2.2 →
      (∀ i j, δ ≤ planeRadius q hq j (ξ.1 i).1) →
      ∀ (i : Fin N) (γ : GridIdx (side β N q i)),
        (count β q N:ℝ)⁻¹ * ∑ α, rieszPotential s
          ((arrayMap hq ξ ⟨i,γ⟩).1 - (arrayMap hq ξ ⟨i,α⟩).1) ≤ e N := by
  obtain ⟨Cd,hCd,hsep⟩ := KineticRiesz.Impl.LaneA.ThClassStab.exists_within_lower hq hq0
  let c := δ / Real.pi
  have hc : 0 < c := by unfold c; positivity
  have hC : 0 ≤ gridCoeff q s c := by unfold gridCoeff; positivity
  obtain ⟨e,he,hbound⟩ := exact_grid_rate hβ hrate hs hC
  have hn : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hex : Tendsto (fun N : ℕ => Cd * Real.exp (-(N:ℝ)^θ)) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_atTop hθ).comp hn
    have hh : Tendsto (fun N : ℕ => -((N:ℝ)^θ)) atTop atBot := by
      refine tendsto_atBot.mpr fun b => ?_
      filter_upwards [ht.eventually (eventually_ge_atTop (-b))] with N hN
      exact neg_le.mpr hN
    simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp hh).const_mul Cd
  refine ⟨e,he,?_⟩
  filter_upwards [hbound,hex.eventually_lt_const hc] with N hN hsmall
  obtain ⟨M,hS,hM,hB⟩ := hN
  intro ξ hξ hrad i γ
  let X := fun α : GridIdx (side β N q i) => (arrayMap hq ξ ⟨i,α⟩).1
  have hlow (α : GridIdx (side β N q i)) : c * oscAngle α ≤ ‖X γ - X (γ + α)‖ := by
    have h := hsep _ (hS i) α γ 1 zero_le_one (ξ.2.1 i) (ξ.1 i).1 δ hδ (hrad i)
    refine le_trans ?_ h
    have ha := mul_le_mul_of_nonneg_left (noise_anorm (ξ:=ξ) hξ i) hCd.le
    have hz := mul_le_mul_of_nonneg_right (ha.trans hsmall.le) (show 0 ≤ oscAngle α from norm_nonneg _)
    change c * oscAngle α ≤ (2*δ/Real.pi)*oscAngle α - Cd*oscAngle α * anorm 1 1 (ξ.2.1 i)
    rw [mul_div_assoc, mul_right_comm Cd]
    change c * oscAngle α ≤ (2*c)*oscAngle α - Cd*anorm 1 1 (ξ.2.1 i)*oscAngle α
    linarith only [hz]
  refine le_trans (mul_le_mul_of_nonneg_left (own_sum (X:=X) hq0 hs hc (hS i) (hM i) γ hlow)
      (by positivity : 0 ≤ (count β q N:ℝ)⁻¹)) ?_
  exact le_trans (le_of_eq (by ring)) hB

theorem grid_small_common (hd : 2 ≤ d) (hs : 0 < s) (hsd : s < (d:ℝ)-1)
    (hq0 : 0 < q) (hf : IsRotationAdmissible s q hq f)
    (hβ : 0 ≤ β) (hrate : β*max (s-q) 0 < 1) (hθ : 0 < θ) (hδ : 0 < δ)
    (hpΞ : ∀ n, IsProbabilityMeasure (Ξ n))
    (hnoise : ∀ᶠ N in atTop, ∀ᵐ ξ ∂Ξ N, NoiseOK θ ξ.2.1 ξ.2.2 ∧
      ∀ i j, δ ≤ planeRadius q hq j (ξ.1 i).1)
    (hν : IsProbDensity ν) (hνc : Continuous ν) (hνs : HasCompactSupport ν)
    (hM : M ≠ ⊤)
    (ho : ∀ᶠ N in atTop, between_cap hq (M • (densMeas ν).prod (densMeas ν)) (Ξ N))
    (hb : ∀ n, 0 < b n) (ht : Tendsto b atTop (𝓝 0))
    (hr : ∀ n, ENNReal.ofReal (b n) • w n ≤ densMeas f)
    (hC : C ≠ ⊤)
    (hdom : ∀ᶠ N in atTop, P N ≤ C • arrayLaw hq (count β q N) (Ξ N) +
      ENNReal.ofReal (b N) • Measure.pi (fun _ : Fin (count β q N) => w N)) :
    tailSmallAlong s P := by
  obtain ⟨e,he,hown⟩ := own_rate_common (hq:=hq) hq0 hs hδ hβ hrate hθ
  have hνt := tailK_limit hs hν hνc.measurable (iid_energy hd hs.le hsd hν hνc hνs).1
  have hMt := ENNReal.Tendsto.const_mul (a:=M) hνt (Or.inr hM)
  have hCt := ENNReal.Tendsto.const_mul (a:=C) hMt (Or.inr hC)
  simp only [mul_zero] at hCt
  intro ε hε
  filter_upwards [hCt.eventually_lt_const hε] with r hr'
  let U := M * ∫⁻ p, tailK s r p ∂((densMeas ν).prod (densMeas ν))
  have hC' := (ENNReal.Tendsto.const_mul (a:=C)
    ((ENNReal.tendsto_ofReal he).add (tendsto_const_nhds (x:=U))) (Or.inr hC)).add
    (residual_tail_along (count_tendsto (β:=β) (q:=q)) hd hs hsd hf hb ht w hr r)
  simp only [ENNReal.ofReal_zero,zero_add,add_zero] at hC'
  filter_upwards [hC'.eventually_lt_const hr',(count_tendsto (β:=β) (q:=q)).eventually (eventually_gt_atTop 0),
    hdom,hown,hnoise,ho] with N hN' hn hdomn hownn hnoisen hon
  have hi : within_cap s hq (count β q N) (e N) (Ξ N) := by
    filter_upwards [hnoisen] with ξ hξ
    exact hownn ξ hξ.1 hξ.2
  letI : IsProbabilityMeasure (Ξ N) := hpΞ N
  have hh := array_tail (r:=r) hs hn hi hon
  rw [lintegral_smul_measure, smul_eq_mul] at hh
  refine le_trans (lintegral_mono' hdomn le_rfl) ?_
  rw [lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,smul_eq_mul,smul_eq_mul]
  exact (add_le_add (mul_le_mul_right hh C) le_rfl).trans hN'.le

end KineticRiesz.Pro.EqualGrid
