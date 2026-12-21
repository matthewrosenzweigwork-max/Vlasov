module
public import KineticRiesz.Ext.KRTagMoment.Compare
public import KineticRiesz.Ext.KRTagMoment.Select
public import KineticRiesz.Ext.SMean.Diagonal
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct

theorem tail_of_pairs {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf : IsLengthAdmissible w f₀) {T : ℝ≥0} (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ)
    {Kl : ℕ → Pos d → Pos d} (hKl : IsSmoothTruncation K χ Kl)
    (k : ℕ) {M : ℕ} (tν : Fin M → ℝ)
    (hpair : ∀ (β : ℝ) (N : ℕ), 2 ≤ N → ∀ (i : Fin N) (Z : Config d N),
      SurvivesOn (newtonField K) T Z → ∀ l : ℕ, labelLaw K χ f Zf β
        (fun u => particlePath (newtonField K) T Z (clampT T u)) i l) :
    Tail (fun n => prodLaw f₀ (k+n))
      (fun n Z (i : Fin k) => JN K K f T tν Z (Fin.castAdd n i))
      (fun l n Z (i : Fin k) => JN K (Kl l) f T tν Z (Fin.castAdd n i)) := by
  obtain ⟨α,β,ε,p,γ,hp⟩ := choose_tagged_powers hd hr
  refine tail_of_convergence _ _ _ (fun a ha i => ?_)
  obtain ⟨m,hm,hcut,r,hr0,hprod⟩ := select_shells hd hK2 hs hKb hr hw hf hT hsol hZ hχ hp k a ha
  obtain ⟨htotal,hobs,hint⟩ :=
    observe_transfer hd hK2 hs hKb hr hw hf hT0 hT hsol hZ hχ hp hKl a m i ha hcut hr0 hprod
  refine transfer_JN i tν (fun n => retainedObservation K χ f Zf β (a n) (m n) (Fin.castAdd n i))
    (totalCost K χ Kl f Zf β a m i) ?_ htotal (fun ν => hobs _) hint
  filter_upwards [eventually_ge_atTop 2] with n hn Z t
  exact compare_J hd hK2 hs hKb hr hw hf hsol hχ hKl a m i n (by omega) (hm n) Z
    (fun hz => hpair β (k+n) (by omega) _ Z ⟨hz.choose,hz.choose_spec.1⟩) t

#print axioms tail_of_pairs
end KineticRiesz.Pro.Tagged
