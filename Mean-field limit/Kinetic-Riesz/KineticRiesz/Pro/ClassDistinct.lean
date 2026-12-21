module
public import KineticRiesz.Pro.ClassGradientSum
public import KineticRiesz.Pro.ClassSurvival
/-! Estimate for distinct labels, after removing their two-label projection,
for the full centered angular force, uniformly in the finite set of scales. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneP.LemEst
open KineticRiesz.Impl.LaneB.LemStats KineticRiesz.Pro.Est Triple
theorem comparison_distinct (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (ht0 : 0 ≤ T) (hT : ENNReal.ofReal T < rieszTMax s f₀)
    (Tst : ℝ) (hTT : T < Tst) (hTst : ENNReal.ofReal Tst < rieszTMax s f₀)
    (ζ : Pos d → ℝ) (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (h0 : ∀ r : ℝ, r ≤ 1 / 2 → χ r = 0) (h1 : ∀ r : ℝ, 1 ≤ r → χ r = 1) :
    ∃ H₀ b₀ : ℝ, 0 < b₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
    ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
    ∃ C D : ℝ, 0 ≤ C ∧ 0 < D ∧ ∀ᶠ N in atTop,
    (∃ Ψ, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ) ∧
    ∀ Ψ, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
    ∀ t ∈ Icc (0 : ℝ) T, ∀ S : Finset ℕ,
    let n := nG N
    let m := fun i => densMeas (compDens f₀ Ψ i t)
    let K := fun j => centeredKernel f₀ N (side N) Ψ (angAvgForce s q hq) j t
    let L := fun i j x y => ∑ k ∈ S, mask (compDens f₀ Ψ i t) (compDens f₀ Ψ j t)
      (gradL s hq f₀ h χ H φ N (side N) Ψ (bst/2^k) i j t) x y
    let F := fun i j k => act (K j) (L i k)
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → IsCentered (m j) (m k) (project (m i) (F i j k))) ∧
    eLpNorm (fun Z : Config d n => ((n : ℝ) ^ 2)⁻¹ *
        ∑ r ∈ (Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
          (fun r => r.1 ≠ r.2.1 ∧ r.2.1 ≠ r.2.2 ∧ r.1 ≠ r.2.2),
          rest (m r.1) (F r.1 r.2.1 r.2.2) (Z r.1) (Z r.2.1) (Z r.2.2))
        (ENNReal.ofReal (8/5)) (Measure.pi m) ≤
      ENNReal.ofReal (216 * (n : ℝ) ^ ((-1:ℝ)/8)) * (2 * ((ENNReal.ofReal C) ^ ((5:ℝ)/8) * ENNReal.ofReal D)) := by
  obtain ⟨H₀,b₀,hb₀,hg⟩ := comparison_grad_data d q s hd hs0 hs hq hp horb hextra
    β η lam A A' A'' R θ nG side hgrid hgrid0 f₀ c h hbump T hT Tst hTT hTst ζ hζ χ hχ h0 h1
  obtain ⟨Kx,δ,V,M,N₀,hKx,hδ,hkr,hB⟩ := LemEstCloseEv.compFlow_KRM_ev hd hs0 hs hbump hTst
    (ht0.trans hTT.le) hζ (d-q) (orbitExcess d q s) β η lam A A' A'' R θ nG side hgrid hgrid0
  obtain ⟨W,N₁,hw⟩ := exists_gridW s q β η lam A A' A'' R θ nG side hgrid hgrid0
  obtain ⟨C,hC,hforce⟩ := single_force hs0 hq hp horb Kx hKx δ hδ V |M| W (abs_nonneg _)
  refine ⟨H₀,b₀,hb₀,?_⟩
  intro H hH bst hbst hbb φ φfar hφ
  obtain ⟨D,hD,hdata⟩ := hg H hH bst hbst hbb φ φfar hφ
  obtain ⟨B,hB',hdy⟩ := dyad_mass hbst (sub_pos.mpr horb)
  refine ⟨C,D*B,hC,by positivity,?_⟩
  filter_upwards [hdata,eventually_ge_atTop N₀,eventually_ge_atTop N₁] with N hN hN₀ hN₁
  refine ⟨hN.1,?_⟩
  intro Ψ hΨ t ht S n m K L
  have ht' : t ∈ Icc (0 : ℝ) Tst := ⟨ht.1,ht.2.trans hTT.le⟩
  have hdata' := hN.2 Ψ hΨ t ht
  have hprob (j) : IsProbabilityMeasure (m j) :=
    (LemEstFlowMP.compFlow_measurePreserving (by omega : 1 ≤ d) hs0 (by linarith : s+1 < d)
      hbump hζ hΨ j t ht').2.2
  have hker (j) := centered_data f₀ N (side N) Ψ t j (angAvgForce s q hq)
    (measurable_angAvgForce_joint s q hq)
  refine distinct_rate m K L ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (fun j => (hker j).1) (fun i j hij => ((hdata' i j hij).2 S).1) ?_
    (fun i j hij => ((hdata' i j hij).2 S).2.1) ?_ ?_
  · intro i j hij
    exact (hdata' i j hij).1.mono fun x hx => (hker j).2 x hx
  · intro i j hij
    obtain ⟨_,_,hreg⟩ := hΨ.regular
    have hh (k) := hB N hN₀ Ψ hΨ k t ht'
    filter_upwards [ae_compDens_pos hΨ ht' i] with x hx
    have hk := ((hh i).1 x hx.ne').1
    refine hforce n N (side N) f₀ Ψ t j x (hreg j t ht').1.continuous.measurable (hprob j)
      (fun y => ((hh j).2 y).trans (le_abs_self _))
      (fun y hy => (norm_snd_le y).trans ((hh j).1 y hy).2) ?_
      (hw N hN₁ j) hk (hkr _ hk).2
    intro y hy
    exact ⟨((hh j).1 y hy).1,(hkr _ ((hh j).1 y hy).1).2⟩
  · intro i j hij
    refine (((hdata' i j hij).2 S).2.2).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity),← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hdy S) hD.le)

#print axioms comparison_distinct
end KineticRiesz.Pro.Class
