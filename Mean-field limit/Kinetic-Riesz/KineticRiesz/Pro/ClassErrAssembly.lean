module
public import KineticRiesz.Pro.ClassErrAt
/-! The order of choices in the four error estimates, before specializing the three other inputs. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst
open KineticRiesz.Impl.LaneA.LemEstPicClass
variable {d n q : ℕ} {hq : 2*q ≤ d} {T Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
  {χ φ : ℝ → ℝ} {H b : ℝ}
open KineticRiesz.Impl.LaneA.ThClassStab KineticRiesz.Impl.LaneA.ThClass
variable {β η lam A A' A'' R θ : ℝ}
  {nG m : ℕ → ℕ} {sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ}

theorem uniform_of_estimates (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hp : 2 ≤ d-q) (horb : orbitExcess d q s < 1/4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m sd)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (hb : BumpWith q hq c₀ h f₀) (hT : 0 ≤ T)
    (hTT : T < Tst) (hTst : ENNReal.ofReal Tst < rieszTMax s f₀)
    (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχ0 : ∀ r : ℝ, r ≤ 1/2 → χ r = 0) (hχ1 : ∀ r : ℝ, 1 ≤ r → χ r = 1) {B₀ : ℝ} 
    (hO :
    ∃ ξ H₀ b₀ : ℝ, 0 < ξ ∧ 0 < b₀ ∧
    ∀ H : ℝ, H₀ ≤ H → 0 < H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
    ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
    ∀ r₀ : ℝ, 0 < r₀ →
    ∃ D L : ℝ, 0 < D ∧ 0 < L ∧
    ∀ᶠ N in atTop, ∀ Ψ, IsCompFlow s q hq f₀ ζ N (sd N) Tst Ψ →
    ∀ spec exc : Finset (Fin (nG N)), (∀ i, i ∉ exc → ∀ j, sd N i j = m N) →
    ∃ (S : Finset ℕ) (ψ : ℝ → ℝ), (∀ k ∈ S, (nG N:ℝ)^(-B₀) ≤ bst/2^k ∧ bst/2^k ≤ r₀) ∧
    ∀ t ∈ Icc (0:ℝ) T,
    let μ := fun i => densMeas (compDens f₀ Ψ i t)
    let W := fun i j => pairKernel s hq f₀ h χ H ψ N (sd N) Ψ 1 i j t
    PairData μ W D (L * (1+Real.log (nG N))^L) ((nG N:ℝ)^((1:ℝ)/2)) ∧
    ∃ E : Config d (nG N) → ℝ, Measurable E ∧ (∀ x, 0 ≤ E x) ∧
      (∫⁻ x, ENNReal.ofReal (E x) ∂Measure.pi μ) ≤ ENNReal.ofReal ((nG N:ℝ)^(-ξ)) ∧
      ∀ x ∈ comparisonRegion hq f₀ h Ψ spec exc H A A' A'' t,
      let As := fun i => scoreCLM f₀ h χ H Ψ i t (x i)
      let Ls := fun i j => ∑ k ∈ S, gradL s hq f₀ h χ H φ N (sd N) Ψ (bst/2^k) i j t (x i) (x j)
      let Dv := fun i => accR s hq N (sd N) exc (fun j => (x j).1) i -
        refAcc s hq f₀ ζ N (sd N) Ψ i t (x i).1
      let b := fun i => bias s f₀ N (sd N) Ψ t i (x i).1
      let K := fun i j => centeredKernel f₀ N (sd N) Ψ (angAvgForce s q hq) j t (x i) (x j)
      |ordered (fun i j => As i (omittedK s hq f₀ N (sd N) Ψ t bst φ ψ S j (x i) (x j)))| ≤ E x ∧
      |∑ i, As i (quadErr Dv b K i)| ≤ 1 ∧
      |ordered (fun i j => Ls i j (quadErr Dv b K i))| ≤ 1)
    (hS :
    ∃ ξ H₀ b₀ : ℝ, 0 < ξ ∧ 0 < b₀ ∧
    ∀ H : ℝ, H₀ ≤ H → 0 < H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
    ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N in atTop, ∀ Ψ, IsCompFlow s q hq f₀ ζ N (sd N) Tst Ψ →
    ∀ S : Finset ℕ, ∀ t ∈ Icc (0 : ℝ) T,
    ∃ E : Config d (nG N) → ℝ, Measurable E ∧ (∀ x, 0 ≤ E x) ∧
      (∫⁻ x, ENNReal.ofReal (E x) ∂Measure.pi (fun i => densMeas (compDens f₀ Ψ i t))) ≤
        ENNReal.ofReal (D * (nG N:ℝ)^(-ξ)) ∧
      ∀ x, |diagonal (fun i j =>
        (∑ k ∈ S, Triple.mask (compDens f₀ Ψ i t) (compDens f₀ Ψ j t)
          (gradL s hq f₀ h χ H φ N (sd N) Ψ (bst/2^k) i j t) (x i) (x j))
          (centeredKernel f₀ N (sd N) Ψ (angAvgForce s q hq) j t (x i) (x j)))| ≤ D + E x)
    (hD :
    ∃ ξ H₀ b₀ : ℝ, 0 < ξ ∧ 0 < b₀ ∧
    ∀ H : ℝ, H₀ ≤ H → 0 < H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
    ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
    ∃ D L ε : ℝ, 0 < D ∧ 0 < L ∧ 0 < ε ∧ ∀ᶠ N in atTop, ∀ Ψ, IsCompFlow s q hq f₀ ζ N (sd N) Tst Ψ →
    ∀ S : Finset ℕ, ∀ t ∈ Icc (0 : ℝ) T,
    let μ := fun i => densMeas (compDens f₀ Ψ i t)
    ∃ W : Fin (nG N) → Fin (nG N) → Phase d → Phase d → ℝ,
    PairData μ W D (L * (1+Real.log (nG N))^L) ((nG N:ℝ)^(1-ε)) ∧
    ∃ E : Config d (nG N) → ℝ, Measurable E ∧ (∀ x, 0 ≤ E x) ∧
      (∫⁻ x, ENNReal.ofReal (E x) ∂Measure.pi (fun i => densMeas (compDens f₀ Ψ i t))) ≤
        ENNReal.ofReal (D * (nG N:ℝ)^(-ξ)) ∧
      ∀ x, |triple (fun i j l =>
        (∑ k ∈ S, Triple.mask (compDens f₀ Ψ i t) (compDens f₀ Ψ l t)
          (gradL s hq f₀ h χ H φ N (sd N) Ψ (bst/2^k) i l t) (x i) (x l))
          (centeredKernel f₀ N (sd N) Ψ (angAvgForce s q hq) j t (x i) (x j))) - ustatNonident W (fun i x => x i) x| ≤ E x) :
    UniformComparisonError s hq f₀ h ζ nG m sd T Tst A A' A'' B₀ χ := by
  have hTm := (ENNReal.ofReal_le_ofReal hTT.le).trans_lt hTst
  obtain ⟨ξo,Ho,bo,hξo,hbo,hO'⟩ := hO
  obtain ⟨ξs,Hs,bs,hξs,hbs,hS'⟩ := hS
  obtain ⟨ξd,Hd,bd,hξd,hbd,hD'⟩ := hD
  obtain ⟨Hb,bb,hbb,hB'⟩ := comparison_bias d q s hd hs0 hs hq hp horb hextra
    β η lam A A' A'' R θ nG sd hgrid hgrid0 f₀ c₀ h hb T hTm Tst hTT hTst ζ hζ
    (hT.trans hTT.le) χ hχ hχ0 hχ1
  have hn : Tendsto nG atTop atTop := by
    rcases Nat.eq_zero_or_pos q with hq0 | hq0
    · rw [show nG = id from funext (hgrid0 hq0)]; exact tendsto_id
    · obtain ⟨hP,m,hG⟩ := hgrid hq0
      exact tendsto_grid hG hP.1 hP.2.2.2.1
  refine ⟨min ξo (min ξd (min ξs (1/4))), max (max Ho Hd) (max Hs Hb),
    min (min bo bd) (min bs bb),by positivity, by positivity, ?_⟩
  intro H hH hHp bst hbst hb₀ φ φfar hφ r₀ hr₀
  simp only [max_le_iff] at hH
  simp only [le_min_iff] at hb₀
  obtain ⟨Do,Lo,ho,hlo,hOe⟩ := hO' H hH.1.1 hHp bst hbst hb₀.1.1 φ φfar hφ r₀ hr₀
  obtain ⟨Dd,Ld,ε,hd',hld,hε,hDe⟩ := hD' H hH.1.2 hHp bst hbst hb₀.1.2 φ φfar hφ
  obtain ⟨Ds,hs',hSe⟩ := hS' H hH.2.1 hHp bst hbst hb₀.2.1 φ φfar hφ
  have hBe := hB' H hH.2.2 bst hbst hb₀.2.2 φ φfar hφ
  refine ⟨Do + ((1+Dd)+(Ds+1)),Lo+Ld,min (1/2) ε / 2,by positivity,by positivity,?_⟩
  filter_upwards [hOe,hDe,hSe,hBe,hn.eventually (eventually_ge_atTop 1),
    hn.eventually (pair_budget hε)] with N hO₁ hD₁ hS₁ hB₁ hn' hbudget
  intro Ψ hΨ spec exc _ hcube
  obtain ⟨S,ψ,hsc,hOt⟩ := hO₁ Ψ hΨ spec exc hcube
  refine ⟨S,hsc,fun t ht => ?_⟩
  have ht' : t ∈ Icc (0:ℝ) Tst := ⟨ht.1,ht.2.trans hTT.le⟩
  have hprob (i) : IsProbabilityMeasure (densMeas (compDens f₀ Ψ i t)) :=
    (Impl.LaneA.LemEstFlowMP.compFlow_measurePreserving (by omega : 1 ≤ d) hs0
      (by linarith : s+1 < d) hb hζ hΨ i t ht').2.2
  exact comparison_error_at (ψ := ψ) hprob ho hd' hs' hlo hld (by exact_mod_cast hn') hbudget
    (hOt t ht) (hD₁ Ψ hΨ S t ht) (hS₁ Ψ hΨ S t ht) (hB₁ Ψ hΨ t ht S)

#print axioms uniform_of_estimates
