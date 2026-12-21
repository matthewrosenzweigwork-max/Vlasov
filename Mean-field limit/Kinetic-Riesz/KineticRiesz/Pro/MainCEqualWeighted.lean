module
public import KineticRiesz.Pro.MainCEqualWindow
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC


open Metric KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow
open KineticRiesz.Impl.LaneC.LemPairAux
variable {d N : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ}
  {R u₀ t h u : ℝ} {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}

open KineticRiesz.Impl.LaneC.LemFieldderAux
variable {r α δ : ℝ} {wt S g : Phase d → ℝ} {C A B W V : ℝ≥0∞}
  {D : Phase d × Phase d → ℝ≥0∞}

open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Exponents
variable {w f₀ a₀ : Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d} {ψ : ℝ → ℝ}

open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneE.Criterion

variable {xs e₂ ε e a c₀ c₁ c₂ κ p ξ γ : ℝ}

open KineticRiesz.Impl.LaneD.PairParams

/- Lines 1471–1553 with force raised to q. Both window smallness conditions
are enforced using the checked kr_window at one common choice of h₀. -/
theorem Equal.weighted_power (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂)
    (hp : AllPowers d s xs e a c₀ c₁ c₂ κ p ξ γ) (hκ : 0 ≤ κ)
    {q : ℝ} (hq : 1 ≤ q) (hgap : SameGap d (alpha d e * q) δ)
    (hqd : alpha d e * q < d) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∃ H > 0, ∀ h₀ ∈ Ioc (0:ℝ) H,
    ∀ {N : ℕ} {r C : ℝ} {Cp : ℝ → ℝ}
      {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d},
    2 ≤ N → (N:ℝ)^(-c₁) ≤ r →
    WindowBounds K χ ψ f (aAt a₀ Zf) T N e c₀ r (r ^ (0.46:ℝ))
      (bb d e κ N r) (lam d e κ N r) (h₀ * r^a) C Cp Q →
    ∀ t ∈ Icc (0:ℝ) T, ∀ z : Phase d,
    let h := h₀ * r^a
    let W := pairBVelDeriv K χ ψ f (aAt a₀ Zf) r (bb d e κ N r)
      (lam d e κ N r) h (max (t-h) 0) t (inRange1 N c₀ r) (Q t)
    ∫⁻ x, pairForceSize K χ (r^(0.46:ℝ)) z.1 x.1 ^ q * ‖W (x,z)‖ₑ
      ∂densMeas (f t) ≤ D * ENNReal.ofReal (r^δ) := by
  have hαq : 1+s ≤ alpha d e * q :=
    hp.hα.trans (le_mul_of_one_le_right (by linarith [hp.hα]) hq)
  have hc2 : d = 2 → c₁ = c₀ := by
    intro hd2
    rcases hrow with ⟨-, -, -, -, h, -⟩ | ⟨h3, -⟩ | ⟨h4, -⟩ | ⟨h5', -⟩ | ⟨h6, -⟩
    · exact h
    all_goals omega
  have hd2f : d = 2 → 0.46 * (alpha 2 e + 1) - 2 * a < 1 / c₀ ∧
      0 < a - 0.46 * alpha 2 e + alpha 2 e - 1 := by
    intro h2
    have h0 := (hp.htwo h2).1 0
    have h1 := (hp.htwo h2).1 1
    change 0.46 * (alpha 2 e + 1) - 2 * a - 1 / c₀ < 0 at h0
    change 0.46 * alpha 2 e - a - (alpha 2 e - 1) < 0 at h1
    constructor <;> linarith
  have hCK := kernelBounds_nonneg hd hKb
  obtain ⟨CKR,hCKR,hLipKR⟩ := lipschitz_KR hd hs hK2 hKb hχ
  obtain ⟨CF,B,hB,hM⟩ := Equal.velocity_majorant hd K s hs hK2 CK hKb hr w f₀ hw hf₀
    a₀ Ca ha₀ T hT χ hχ ψ hψ f Φ hsol Zf hZ
  obtain ⟨C,hC,hK⟩ := force_power_decay hd hs hKb
    (measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn) hχ hp.hα hq hqd
  obtain ⟨CF',D,hD,hw'⟩ := weighted_window hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hgap hC hB
  let Cm : ℝ := (CF : ℝ) + CF' + 4 * CKR + 2 * CK + 1
  have hCm : 0 < Cm := by unfold Cm; positivity
  refine ⟨D,hD,1 / (64 * Cm),by positivity,?_⟩
  intro h₀ hh₀ N r C₀ Cp Q hN hNr hQ t ht z h W
  have hr1 : r ≤ 1 := by linarith [hQ.hr1]
  have hCmh : Cm * h₀ ≤ 1/64 := by
    have := hh₀.2
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨LR,E,hKRl,hsC,hsR,hE,hEh⟩ := kr_window (CF := CF) (CF' := CF') hd hs hKb hχ hCK
    hCKR hLipKR hN hQ.hr hr1 (by linarith [hp.hα]) hκ hp.hc hc2 hNr hd2f hh₀.1 hCmh
    (Real.rpow_le_one hQ.hr.le hr1 hp.ha.le) (Real.rpow_nonneg hQ.hr.le _) hQ.hl
  have hh : 0 < h := hQ.hh
  have hh1 : h ≤ 1 := hQ.hh1.trans (by norm_num)
  have hu₀ : 0 ≤ max (t-h) 0 := le_max_right _ _
  have hut : max (t-h) 0 ≤ t := max_le (by linarith) ht.1
  have hth : t - max (t-h) 0 ≤ h := by linarith [le_max_left (t-h) 0]
  have hm' := hM (cutoff := inRange1 N c₀ r) hαq hN hQ.hr hQ.hr1 hh hh1 hu₀ hut hth
    ht.2 hQ.hl hQ.hlb hQ.hb1 hKRl hsC hE hEh (hQ.path t ht)
  apply hw' (hQ.path t ht) hKRl hN hth hsR hE (hEh.trans hQ.hlb) hQ.hr hr1 hu₀ hut
    ht.2 hh1 (hQ.hl.trans_le hQ.hlb) hQ.hb1 hm' z (hK (r^(0.46:ℝ)) z.1)
  · intro h2 x hx
    rw [support_diff_kr h2 hχ (Real.rpow_pos_of_pos hQ.hr _) z.1 x hx,
      ENNReal.zero_rpow_of_pos (by linarith : 0 < q)]
  · intro x
    exact ENNReal.rpow_ne_top_of_nonneg (by linarith) (by unfold pairForceSize; finiteness)

#print axioms Equal.weighted_power
end KineticRiesz.Pro.MainC
