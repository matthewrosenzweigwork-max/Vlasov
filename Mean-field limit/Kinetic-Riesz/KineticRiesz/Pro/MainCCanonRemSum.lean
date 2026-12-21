module
public import KineticRiesz.Pro.MainCCanonRemEstimate
public import KineticRiesz.Pro.MainCCanonRemDecay
public import KineticRiesz.Pro.MainCDecaySum
public import KineticRiesz.Pro.MainCCommon

/-! Time-integrated summability of the actual second-range projection error. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ a₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r₀ M δ α r b h u₀ t ζ : ℝ}
    {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz.Exponents KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Impl.LaneC.ShiftsAux
variable {R l e c₀ C : ℝ} {Cp : ℝ → ℝ}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}

open KineticRiesz.Impl.LaneD.PairParams
variable {s e₂ xs ε a c₁ c₂ κ p ξ γ : ℝ}
attribute [local irreducible] posAccel scoreAccel midR H pairBScoreDeriv flowAt

theorem projection_sum (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂)
    (hpow : FirstPowers d s e a c₀ c₁ c₂ κ p ξ γ)
    (hg : SameGap d (alpha d e) δ) :
    ∃ hbar > (0:ℝ), ∀ h₀ ∈ Ioc (0:ℝ) hbar, ∀ i N₀ : ℕ, ∀ (C : ℝ) (Cp : ℝ → ℝ)
      (Q' : ℕ → ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d),

    let r := fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ))
    let R := fun n => r n ^ (0.46 : ℝ)
    let b := fun (N : ℕ) n => bb d e κ N (r n)
    let l := fun (N : ℕ) n => lam d e κ N (r n)
    let h := fun n => h₀ * r n ^ a
    let cut := fun N n => inRange1 N c₀ (r n)
    let U := fun N n => B K χ ψ f (aAt a₀ Zf) (r n) (b N n) (l N n) (h n) (cut N n) (Q' N n)
    let μ := fun t => densMeas (f t)
    let P := fun N n => project μ (U N n)
    let G := fun N n t => remainder (μ t) (H K f (P N n) t)
    (∀ N, ∀ n ∈ kept i N₀ N c₁,
      WindowBounds K χ ψ f (aAt a₀ Zf) T N e c₀ (r n) (R n) (b N n) (l N n) (h n) C Cp (Q' N n)) →
    Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ z,
      ∑ n ∈ kept i N₀ N c₁ \ kept i N₀ N c₀,
        ‖tripleStatistic (G N n t) z - midR K χ ψ (r n) (b N n) (h n) f a₀ Zf t z‖ₑ
        ∂prodLaw (f t) N) atTop (𝓝 0) := by
  by_cases hd3 : 3 ≤ d
  case neg =>
    have he : c₁ = c₀ := by
      rcases hrow with ⟨_,_,_,_,h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨_,_,_,_,h,_⟩ <;> first | exact h | omega
    refine ⟨1,one_pos,?_⟩
    intro h₀ hh₀ i N₀ C Cp Q' r R b l h cut U μ P G hQ
    simp [he]
  obtain ⟨L,hbar,hbarp,hest⟩ := projection_estimate hd3 hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ
    hpow.hα hg hpow.hp hpow.hpd
  refine ⟨hbar,hbarp,?_⟩
  intro h₀ hh₀ i N₀ C Cp Q' r R b l h cut U μ P G hQ
  obtain ⟨g,hg',A,hcost⟩ := projection_decay hd3 hrow hpow hg.pos hh₀.1.le C Cp L
  let Y := fun (N n : ℕ) t (z : Config d N) =>
    tripleStatistic (G N n t) z - midR K χ ψ (r n) (b N n) (h n) f a₀ Zf t z
  refine dyadic_decay_tendsto (U:=Y) (C:=A) (hpow.hc.trans_le hpow.hc1) hg' (p:=1)
    le_rfl hf₀ hsol (Eventually.of_forall fun N n hn => ?_)
  obtain ⟨hn₁,hn₀⟩ := Finset.mem_sdiff.mp hn
  obtain ⟨hN,hN₀,hni,h₁⟩ := mem_kept.mp hn₁
  have hr : r n < (N:ℝ)^(-c₀) :=
    lt_of_not_ge fun he => hn₀ (mem_kept.mpr ⟨hN,hN₀,hni,he⟩)
  have hwin := hQ N n hn₁
  have hsmall : h n ≤ hbar :=
    (mul_le_of_le_one_right hh₀.1.le (Real.rpow_le_one hwin.hr.le
      (hwin.hr1.trans (by norm_num)) hpow.ha.le)).trans hh₀.2
  refine ⟨h₁,?_⟩
  filter_upwards [hest hN hwin hr hsmall] with t ht
  rw [ENNReal.ofReal_one]
  exact ht.trans (hcost hN ⟨h₁,hr⟩)

#print axioms projection_sum
end KineticRiesz.Pro.MainC
