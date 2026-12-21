module
public import KineticRiesz.Pro.MainCDeleteEdges
public import KineticRiesz.Pro.MainCDeleteMark
public import KineticRiesz.Pro.MainCDeleteFine

/-! Contact error for the actual position-shifted primitive. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneM.Grad KineticRiesz.Impl.LaneB.Vacuum

open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.LemPairAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ α r b h t u s CK Ca e : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

lemma hit_at_anchor (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {src : Finset (Fin N)} {H : ℝ} (k : HitKind) (p : Tag N) (Z : Config d N) :
    markedHit K χ r₀ M δ H α r f Zf src k t p t Z =
      (Metric.closedBall (0 : Pos d) (2*r)).indicator (1 : Pos d → ℝ≥0∞)
        ((Z p.1).1 - (Z p.2).1) := by
  rcases k with _|(_|_)
  all_goals simp [markedHit,hitDiff,Xhat,Eshift,Xtilde,
    KineticRiesz.Impl.LaneC.LemFieldderAux.flowAt_self hZ]

theorem fineTerm_bound (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ) :
    ∃ Cσ : ℝ, 0 ≤ Cσ ∧ ∀ r₀ M δ α : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ t ∈ Icc (0:ℝ) T,
    ∀ b : ℝ, 0 < b → ∀ h : ℝ, 0 < h → ∀ r ∈ Ioc (0:ℝ) (1/2),
    ∀ (p : Tag N) (Z : Config d N), ‖fineTerm K χ ψ r₀ M δ α r b h f a₀ Zf t Z p.1 p.2‖ₑ ≤
    ENNReal.ofReal (((N:ℝ)-1)⁻¹ * markScale Cσ CK s r) * ∫⁻ u in Ioc (max (t-h) 0) t,
      ENNReal.ofReal (markedSig b (aAt a₀ Zf t) p Z) *
      markedHit K χ r₀ M δ h α r f Zf Finset.univ (Sum.inr (Sum.inr ())) t p u Z := by
  obtain ⟨Cσ,hCσ,hbnd⟩ := tPair_le_hit hd hs hK2 hKb hr hχ hw hf₀ hsol hZ ha₀ hT hψ
  refine ⟨Cσ,hCσ,?_⟩
  intro r₀ M δ α N hN t ht b hb h hh r hrr p Z
  have hN' : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hm : max (t-h) 0 ≤ t := max_le (by linarith) ht.1
  have h₁ := hbnd r₀ M δ h α r b h (max (t-h) 0) t N Finset.univ (clipTriangle t h) Z p.1 p.2
    hrr.1 hrr.2 hb hh hN' (clipTriangle_le _ _) ht (le_max_right _ _) hm
  rw [fineTerm,enorm_mul,Real.enorm_of_nonneg hh.le,Real.enorm_eq_ofReal_abs]
  refine le_trans (mul_le_mul_right h₁ _) ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul hh.le,show h * (((N:ℝ)-1)⁻¹*h⁻¹*(Cσ *
      (CK * 2 ^ (1 + s) * r ^ (-(1 + s))))) = ((N:ℝ)-1)⁻¹ * markScale Cσ CK s r by
        unfold markScale; field_simp]
  refine mul_le_mul_right (lintegral_mono_ae ?_) _
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have huT : u ∈ Icc (0:ℝ) T := ⟨(le_max_right _ _).trans hu.1.le,hu.2.trans ht.2⟩
  simp only [markedSig,regSigma,aAt_flowAt hd hs hK2 hKb hr hw hsol hZ huT ht,markedHit,le_refl]

#print axioms fineTerm_bound

end KineticRiesz.Pro.MainC
