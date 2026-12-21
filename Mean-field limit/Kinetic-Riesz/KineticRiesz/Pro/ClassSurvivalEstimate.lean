module

public import KineticRiesz.Pro.ClassSurvivalLaw
public import KineticRiesz.Pro.ClassSurvival
public import KineticRiesz.Pro.ClassDiff

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassStab
open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneA.ThClass

variable {d n q N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}
  {T Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}

variable {β η lam A A' A'' R θ : ℝ}
  {nG m : ℕ → ℕ} {sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ}

def SurvivorEstimate (s : ℝ) (hq : 2*q ≤ d) (f₀ h : Phase d → ℝ) (ζ : Pos d → ℝ)
    (N : ℕ) (side : Fin n → Fin q → ℕ) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d)
    (spec exc : Finset (Fin n)) (T H A A' A'' B c C l K ξ : ℝ) : Prop :=
  ∃ Q W : ℝ → Config d n → ℝ, ContinuousOn (Function.uncurry Q) (Icc 0 T ×ˢ univ) ∧
    SurvivalDerivative s hq f₀ h ζ N side Ψ spec exc T H A A' A'' (A*(s+1)+1) B Q W ∧
    ∀ t ∈ Icc (0 : ℝ) T, ComparisonLaw (repLaw f₀ Ψ t)
      (comparisonRegion hq f₀ h Ψ spec exc H A A' A'' t) (W t) (Q t)
      (l*Real.log n) K c C ((n:ℝ)^(-ξ))

theorem survival_of_estimate (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1) (hq0 : 0 < q)
    (hp : 2 ≤ d-q) (horb : orbitExcess d q s < 1/4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (hP : PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ)
    (hG : IsGridFamily q β η lam nG m sd)
    (hb : BumpWith q hq c₀ h f₀) (hT : 0 ≤ T)
    (hTT : T < Tst) (hTst : ENNReal.ofReal Tst < rieszTMax s f₀)
    (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    {H₀ B ξ : ℝ} (hB : 0 ≤ B) (hpow : A*(s+1)+1+1 ≤ B-2) (hξ : 0 < ξ)
    (hrow : ∀ H : ℝ, H₀ ≤ H → 0 < H → ∀ K : ℝ, 0 < K →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ l : ℝ, ∀ᶠ N in atTop,
        (∃ Ψ, IsCompFlow s q hq f₀ ζ N (sd N) Tst Ψ) ∧
        ∀ Ψ, IsCompFlow s q hq f₀ ζ N (sd N) Tst Ψ →
        ∀ spec exc : Finset (Fin (nG N)), spec ⊆ exc →
        (∀ i, i ∉ exc → ∀ j, sd N i j = m N) →
        1 ≤ l*Real.log (nG N)/2 → l*Real.log (nG N) ≤ Real.log (nG N)^2 →
          SurvivorEstimate s hq f₀ h ζ N (sd N) Ψ spec exc T H A A' A'' B c C l K ξ) :
    ∃ Kx : Set (Pos d), ∃ δ : ℝ, IsCompact Kx ∧ 0 < δ ∧
      ∀ ρ : ℝ, 0 < ρ → ∃ l γ : ℝ, 0 < l ∧ 3*l < ρ ∧ 0 < γ ∧
        SurvivalBound s hq lam A A' A'' Kx δ T Tst f₀ ζ nG m sd l γ := by
  obtain ⟨Kx,δ,Rb,M,hKx,hδ,hR,hM,hdata⟩ := survival_data
      d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG sd
      (fun _ => ⟨hP,m,hG⟩) (fun he => absurd he hq0.ne') f₀ c₀ h hb T
      ((ENNReal.ofReal_le_ofReal hTT.le).trans_lt hTst) Tst hTT hTst ζ hζ hT
  obtain ⟨ξf,hξf,ha,hfam⟩ := famRate hp hP
  obtain ⟨Csp,hsp⟩ := hG.2
  let Cp := 1+2*|Csp|
  have hCp : 0 ≤ Cp := by unfold Cp; positivity
  have hg := tendsto_grid hG hP.1 hP.2.2.2.1
  have hgap := rep_diff_ev hd hs0 hs hq0 hP hG hb hTst hT hTT.le hζ
  refine ⟨Kx,δ,hKx,hδ,?_⟩
  intro ρ hρ
  let l := min ρ (min ξ ξf) / 4
  have hl : 0 < l := by unfold l; positivity
  have hl' : 3*l < min ρ (min ξ ξf) := by unfold l at *; linarith
  obtain ⟨hlρ,hlf⟩ := lt_min_iff.mp hl'
  obtain ⟨H,K,hHH,hH,hK,hbud⟩ := survival_budget (H₀ := H₀) hT hl
    (lt_min_iff.mp hlf).1 (lt_min_iff.mp hlf).2 hB _ ha
  obtain ⟨c,C,hc,hC,hest⟩ := hrow H hHH hH K hK
  let D := max C (c₀ * (volume (Metric.closedBall (0 : Phase d) Rb)).toReal)
  have hD : 0 < D := lt_max_of_lt_left hC
  obtain ⟨γ,hγ,hγξ,hγf,hHr,hKr,hev⟩ := hbud c D hc
  let C' := T * (D+D+D+c*D) + (T+2)*(2*D) +
    (Fintype.card (Fin 3) : ℝ) * (Cp * sbConst d q M Rb Rb * (1 + (T*(2*Rb) + 1) * 2 ^ (d-q)))
  refine ⟨l,γ,hl,hlρ,hγ,Csp, ENNReal.ofReal C',ENNReal.ofReal_ne_top,?_⟩

  filter_upwards [hdata,hsp,hgap,hg.eventually hev,hest l] with N hdata' hsp' hgap' hev' hest'
  obtain ⟨hn,hHn,hlg,hlg',hrad,hr⟩ := hev'
  obtain ⟨_,_,spec,exc,hse,hcard,hcard',hcube,hsp'',hex⟩ := hsp'
  obtain ⟨Ψ,hΨ⟩ := hest'.1
  obtain ⟨Q,W,hQ,hder,hlaw⟩ := hest'.2 Ψ hΨ spec exc hse hcube hlg hlg'
  obtain ⟨Y,S,acc,hS,hSm,hY,hprob,hmap⟩ := survival_row_law (by omega) hs0
    (by linarith) hζ hb hΨ Q W hn hT hTT.le hc hD.le hγ.le hγξ hr
    hl.le hB hH hHn hlg hHr hKr (le_max_right _ _) hR hM hCp
    spec exc hse hcube hsp'' hex (fun j => (ha j).le) hrad
    (famCard hcard hcard') (hfam l γ hγf) hδ (hdata' Ψ hΨ) hQ hpow
    (hgap' Ψ hΨ exc) hder (fun t ht => (hlaw t ht).mono (le_max_left _ _) (by positivity))
  refine ⟨Ψ,Y,S,acc,hΨ,hS,hSm,hY,hprob.trans ?_,hmap⟩
  change ENNReal.ofReal (C' * (nG N:ℝ)^(-γ)) ≤ _
  have hn' : 0 < (nG N:ℝ) := by linarith
  rw [mul_comm, ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_pos hn', ENNReal.ofReal_natCast]

#print axioms survival_of_estimate

end KineticRiesz.Pro.Class
