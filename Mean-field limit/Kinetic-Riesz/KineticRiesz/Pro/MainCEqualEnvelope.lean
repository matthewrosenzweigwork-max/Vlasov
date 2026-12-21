module
public import KineticRiesz.Pro.MainCEqualActual
public import KineticRiesz.Pro.MainCEqualMean
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC.Equal
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.PairFlow

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r b l R h t : ℝ}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d} {T : ℝ≥0}
    {U : ℝ × Phase d × Phase d → ℝ}


/- The mean of the projection defect is treated as a signed mean.
Taking the absolute value before velocity integration by parts loses
the gain in dimension two. -/
theorem defect_envelope {s CK xs h₀ e a c₀ c₁ c₂ κ p ξ γ : ℝ}
    (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hp : AllPowers d s xs e a c₀ c₁ c₂ κ p ξ γ) (hh₀ : 0 < h₀)
    (i N₀ : ℕ) (C : ℝ) (Cp : ℝ → ℝ)
    (Q : ℕ → ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d) :
    let r := fun n : ℕ => (2:ℝ)^(-(n:ℝ))
    let R := fun n => r n ^ (0.46:ℝ)
    let b := fun (N : ℕ) n => bb d e κ N (r n)
    let l := fun (N : ℕ) n => lam d e κ N (r n)
    let h := fun n => h₀ * r n ^ a
    let cut := fun N n => inRange1 N c₀ (r n)
    let U := fun N n => B K χ ψ f (aAt a₀ Z) (r n) (b N n) (l N n) (h n) (cut N n) (Q N n)
    let μ := fun t => densMeas (f t)
    let E := fun N n => defect K χ (R n) f (U N n)
    (∀ N, ∀ n ∈ kept i N₀ N c₁,
      WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ (r n) (R n) (b N n) (l N n) (h n) C Cp (Q N n)) →

    ∃ m ≥ (0:ℝ), ∃ u : ℕ → ℕ → ℝ → ℝ,
      (∀ N, ∀ n ∈ kept i N₀ N c₁, ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
        u N n t = scalar N (μ t) (E N n t)) ∧
      (∀ N, ∀ n ∉ kept i N₀ N c₁, u N n = 0) ∧
      (∀ N n t, |u N n t| ≤ m) ∧
      (∀ N t, |∑ n ∈ kept i N₀ N c₂, u N n t| ≤ m) := by
  intro r R b l h cut U μ E hQ
  by_cases hd₂ : d = 2
  · obtain ⟨D,δ,hD,hδ,hb⟩ := defect_mean (C := C) (Cp := Cp) hd₂ hK2 hs hKb hr hw hf₀ ha₀
      hT hsol hZ hχ hψ hp hh₀
    let A := fun n => 2 * (D * r n ^ δ)
    have hA : Summable A := (canon_geometric (D := D) hδ).mul_left 2
    have hA0 (n) : 0 ≤ A n := by unfold A r; positivity
    refine scalar_envelope c₂ (D := E) (f := f) (T := T) hA hA0 ?_
    intro N n hn
    have hN := (mem_kept.mp hn).1
    filter_upwards [hb hN (hQ N n hn)] with t ht
    have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
    have hn' : 0 < (N:ℝ)-1 := by linarith
    rw [scalar,abs_neg,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/(N-1))]
    exact mul_le_mul ((div_le_iff₀ hn').mpr (by linarith)) ht.2 (abs_nonneg _) (by norm_num)
  · refine ⟨0,le_rfl,fun _ _ _ => 0,?_,fun _ _ _ => rfl,fun _ _ _ => by simp,fun _ _ => by simp⟩
    intro N n hn
    exact Eventually.of_forall fun t => by
      simp [E,defect_eq_zero hd₂,scalar,pairMean,Function.uncurry]

#print axioms defect_envelope
end KineticRiesz.Pro.MainC.Equal
