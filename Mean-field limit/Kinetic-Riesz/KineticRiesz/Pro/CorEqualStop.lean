module
public import KineticRiesz.Pro.CorEqualSurvivalLaw
public import KineticRiesz.Pro.ClassSurvivalEstimate

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Pro.EqualGrid
open MeasureTheory Set Filter Topology
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Pro.Class KineticRiesz.Impl.LaneA.ThClassStab
open scoped ENNReal NNReal

variable {d q : ℕ} {hq : 2*q ≤ d} {s β A T Tst c₀ : ℝ}
variable {f₀ h : Phase d → ℝ} {ζ : Pos d → ℝ}

/-- Common-grid stopping output remembers the actual acceleration field. -/
def OrdinarySurvival (s : ℝ) (hq : 2*q ≤ d) (β A : ℝ) (Kx : Set (Pos d))
    (δ T Tst : ℝ) (f₀ : Phase d → ℝ) (ζ : Pos d → ℝ) (l γ : ℝ) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop,
    ∃ (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d)
      (Y : ℝ → Config d n → Config d n) (S : Set (Config d n))
      (acc : ℝ → Config d n → Fin n → Pos d),
      IsCompFlow s q hq f₀ ζ (count β q n) (side β n q) Tst Ψ ∧
      survivors s hq 0 A A A Kx δ T 0 (count β q n) ⌈(n:ℝ)^β⌉₊ (side β n q) Y S acc ∧
      (∀ x ∈ S, ∀ t ∈ Icc (0:ℝ) T, acc t x = exactAcc s hq β (fun j => (Y t x j).1)) ∧
      MeasurableSet S ∧ Measurable (fun p : Config d n × ℝ => Y p.2 p.1) ∧
      prodLaw f₀ n Sᶜ ≤ (n:ℝ≥0∞)^(-γ)*C ∧
      ∀ t ∈ Icc (0:ℝ) T, ((prodLaw f₀ n).restrict S).map (Y t) ≤
        (n:ℝ≥0∞)^(3*l) • Measure.pi (fun j => densMeas (compDens f₀ Ψ j t))

theorem ordinary_fam_scales {p : ℕ} (hp : 2 ≤ p) {A : ℝ}
    (hA : 2 / ((p:ℝ)-1) < A) :
    ∃ ξf : ℝ, 0 < ξf ∧ (∀ j, 0 < famA A A A j) ∧
      ∀ l γ : ℝ, 3*l+γ ≤ ξf → ∀ j, 3*l+famU 1 j-famA A A A j*((p:ℝ)-1) ≤ -γ := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hden : 0 < (p:ℝ)-1 := by linarith
  have hA0 : 0 < A := (div_pos (by norm_num) hden).trans hA
  have hmul := (div_lt_iff₀ hden).1 hA
  refine ⟨A*((p:ℝ)-1)-2,sub_pos.mpr hmul,?_,?_⟩
  · intro j
    fin_cases j <;> exact hA0
  · intro l γ h j
    fin_cases j <;> simp [famU,famA] <;> linarith

theorem ordinary_fam_count (n : ℕ) :
    ∀ j, ((famPairs (∅ : Finset (Fin n)) ∅ j).card : ℝ) ≤ (1:ℝ)*(n:ℝ)^(famU 1 j) := by
  simpa using famCard (C:=0) (η:=1) (spec:=∅) (exc:=∅) (n:=n) (by simp) (by simp)

theorem solve_ordinary_stop (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ)-1)
    (hp : 2 ≤ d-q) (hA : 2 / (((d-q:ℕ):ℝ)-1)<A)
    (hb : BumpWith q hq c₀ h f₀) (hT : 0 ≤ T) (hTT : T ≤ Tst)
    (hζ : IsCompCutoff s q hq f₀ Tst ζ) {Kx : Set (Pos d)} {δ Rb M : ℝ}
    (hδ : 0 < δ) (hR : 0 < Rb) (hM : 0 ≤ M)
    (hdata : ∀ᶠ n : ℕ in atTop, ∀ Ψ, IsCompFlow s q hq f₀ ζ (count β q n) (side β n q) Tst Ψ →
      SurvivalData hq f₀ h Ψ T Tst Kx δ Rb M)
    (hgap : ∀ᶠ n : ℕ in atTop, ∀ Ψ, IsCompFlow s q hq f₀ ζ (count β q n) (side β n q) Tst Ψ →
      AccGap s hq f₀ ζ (count β q n) (side β n q) Ψ ∅ T A (A*(s+1)+1))
    {H₀ B ξ : ℝ} (hB : 0 ≤ B) (hDpow : A*(s+1)+1+1 ≤ B-2) (hξ : 0 < ξ)
    (hrow : ∀ H : ℝ, H₀ ≤ H → 0 < H → ∀ K : ℝ, 0 < K →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ l : ℝ, ∀ᶠ n : ℕ in atTop,
        (∃ Ψ, IsCompFlow s q hq f₀ ζ (count β q n) (side β n q) Tst Ψ) ∧
        ∀ Ψ, IsCompFlow s q hq f₀ ζ (count β q n) (side β n q) Tst Ψ →
          1 ≤ l*Real.log n/2 → l*Real.log n ≤ Real.log n^2 →
          SurvivorEstimate s hq f₀ h ζ (count β q n) (side β n q) Ψ
            ∅ ∅ T H A A A B c C l K ξ) :
    ∀ ρ : ℝ, 0 < ρ → ∃ l γ : ℝ, 0 < l ∧ 3*l < ρ ∧ 0 < γ ∧
      OrdinarySurvival s hq β A Kx δ T Tst f₀ ζ l γ := by
  obtain ⟨ξf,hξf,hAf,hfam⟩ := ordinary_fam_scales hp hA
  intro ρ hρ
  let l := min ρ (min ξ ξf)/4
  have hl : 0 < l := by unfold l; positivity
  have hl' : 3*l < min ρ (min ξ ξf) := by unfold l at *; linarith
  obtain ⟨hlρ,hmin⟩ := lt_min_iff.mp hl'
  obtain ⟨hlξ,hlf⟩ := lt_min_iff.mp hmin
  obtain ⟨H,K,hHH,hH,hK,hbud⟩ := survival_budget (H₀:=H₀) hT hl hlξ hlf hB _ hAf
  obtain ⟨c,C,hc,hC,hest⟩ := hrow H hHH hH K hK
  let D := max C (c₀ * (volume (Metric.closedBall (0:Phase d) Rb)).toReal)
  let U := T*(D+D+D+c*D)+(T+2)*(2*D) +
    (Fintype.card (Fin 3):ℝ)*(1*KineticRiesz.Impl.LaneA.ThClass.sbConst d q M Rb Rb*(1+(T*(2*Rb)+1)*2^(d-q)))
  have hD : 0 < D := lt_max_of_lt_left hC
  obtain ⟨γ,hγ,hγξ,hγf,hHr,hKr,hbudget⟩ := hbud c D hc
  refine ⟨l,γ,hl,hlρ,hγ,ENNReal.ofReal U,ENNReal.ofReal_ne_top,?_⟩
  filter_upwards [hdata,hgap,hbudget,hest l] with n hnData hnGap hnBudget hnEst
  obtain ⟨hn,hHn,hlg,hlg',hA₁,hr⟩ := hnBudget
  obtain ⟨Ψ,hΨ⟩ := hnEst.1
  obtain ⟨Q,W,hQ,hder,hlaw⟩ := hnEst.2 Ψ hΨ hlg hlg'
  obtain ⟨Y,S,acc,hS,hKeeps,hSm,hYm,hprob,hmap⟩ :=
    survival_row_law_fixed_indices (by omega) hs0 (by linarith) hζ hb hΨ Q W hn hT hTT
      hc hD.le hγ.le hγξ hr hl.le hB hH hHn hlg hHr hKr (le_max_right _ _) hR hM
      (by norm_num : (0:ℝ)≤1) (η:=1) (lam:=0) (Csp:=0)
      ∅ ∅ (by simp) (fun _ _ _ => rfl) (by simp) (by simp) (fun j => (hAf j).le) hA₁
      (ordinary_fam_count n) (hfam l γ hγf) hδ (hnData Ψ hΨ) hQ hDpow
      (hnGap Ψ hΨ) hder (fun t ht => (hlaw t ht).mono (le_max_left _ _) (by positivity))
  refine ⟨Ψ,Y,S,acc,hΨ,hS,hKeeps,hSm,hYm,hprob.trans ?_,hmap⟩
  change ENNReal.ofReal (U*(n:ℝ)^(-γ)) ≤ _
  have hn0 : (0:ℝ) < n := zero_lt_one.trans hn
  rw [mul_comm,ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_rpow_of_pos hn0,
    ENNReal.ofReal_natCast]

end KineticRiesz.Pro.EqualGrid
