module
public import KineticRiesz.Ext.KRFinal.Precision
public import KineticRiesz.Impl.LaneH.GibbsUltra.ConcludeGibbsRound
public import KineticRiesz.Ext.KRLaw.Good
set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneH
open MeasureTheory Filter Topology InformationTheory KineticRiesz KineticRiesz.LaneH
open KineticRiesz.LaneG KineticRiesz.LaneG.Scaling KineticRiesz.Impl.LaneG.Failure
open KineticRiesz.Pro.Round
open scoped ENNReal NNReal ContDiff

theorem pr_gibbs_round (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) (hsd : s < d) :
    ∃ f0 : Phase d → ℝ, ∃ f : ℝ → Phase d → ℝ, ∃ φ : Pos d → ℝ,
      ContDiff ℝ ∞ f0 ∧ HasCompactSupport f0 ∧ IsProbDensity f0 ∧ IsUniqueSmoothSol s f0 0 1 f ∧
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      ∫ x, φ x * spatialDensity (f 1) x = 1 ∧
      ∃ a₀ : ℝ, a₀ < 1 / d ∧ ∀ a : ℝ, a₀ < a → a < 1 / d →
        ∀ b : ℝ, 1 / d < b → b < (1 - a) / (d - 1) →
        ∃ Q : (N : ℕ) → Config d N → ℝ,
          (∀ N, ContDiff ℝ ∞ (Q N) ∧ IsProbDens (Q N) ∧ IsSymmetric (densLaw (Q N))) ∧
          InitCond f0 (lawSeq Q) ∧ EnergyCond s f0 (lawSeq Q) ∧
          (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
          (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → ∀ h : 0 < N,
            ∫ Z, φ (phaseAtOne s Z ⟨0, h⟩).1 ∂(lawSeq Q N) ≤ 1 / 2 + ε) ∧
          (∃ C : ℝ, ∀ᶠ N : ℕ in atTop, klDiv (lawSeq Q N) (prodLaw f0 N) ≤
            ENNReal.ofReal (C * N * Real.log N)) ∧
          (∀ Iplus : Finset (Fin d), ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
            observedEntropy (roundX Iplus ((N : ℝ) ^ (-b))) (lawSeq Q N) f0 ≤ ENNReal.ofReal (ε * N) ∧
            observedEntropy (roundV Iplus ((N : ℝ) ^ (a - b))) (lawSeq Q N) f0 ≤ ENNReal.ofReal (ε * N)) ∧
          (∀ B : ℝ, EqGibbs s f0 (lawSeq Q) B) ∧
          ∀ B : ℝ, ∀ Iplus : Finset (Fin d), ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
            ∀ β ∈ Set.Icc (0 : ℝ) B,
            observedGibbsEntropy s (roundX Iplus ((N : ℝ)^(-b))) (lawSeq Q N) f0 β ≤ ENNReal.ofReal (ε*N) ∧
            observedGibbsEntropy s (roundV Iplus ((N : ℝ)^(a-b))) (lawSeq Q N) f0 β ≤ ENNReal.ofReal (ε*N) := by
  have hδ := isFailData_pairBundle hd (Or.inl ⟨hs,hsd⟩)
  obtain ⟨φ,lam,u,f,hl,hu,hr,h₀,hc,hp,hf,hφ,hφc,hφb,hφS,hint⟩ :=
    initial hd ⟨hs,hsd⟩ hδ
  obtain ⟨a₀,ha₀,hpow⟩ := powers_exist hd hs hsd
  refine ⟨pushDens (phaseScale d hu.ne' hu.ne') (failF (pairBundle d hd s) s),
    f,fun x => φ (u⁻¹ • x),h₀,hc,hp,hf,hφ.comp (contDiff_const_smul _),
    hφc.comp_smul (inv_ne_zero hu.ne'),fun x => hφb _,hint,a₀,ha₀,?_⟩
  intro a ha ha' b hb hb'
  obtain ⟨c,η,H⟩ := hpow a ha ha' b hb hb'
  obtain ⟨E,V,R,r,K,U,X,M,σ,P⟩ := build_population H hl hu
  have hx := P.precision
  exact GibbsUltra.conclude_gibbs_round P hφ hφc hφb hφS hu hr hx (good_of_precise P.toSetup P.zero hx)
end KineticRiesz.Impl.LaneH
