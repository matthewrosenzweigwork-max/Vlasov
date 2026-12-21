module
public import KineticRiesz.Ext.KRTagged.PairLaw
public import KineticRiesz.Ext.KRTagged.T2
public import KineticRiesz.Ext.KRField.FullField
public import KineticRiesz.Ext.KRFluct.Uniqueness

/-! Joint limit of the first k labels and the entire path in T1. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set SchwartzMap BesselPotentialSpace
open scoped NNReal ENNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Pro.Fluct

variable {d k : ℕ} {K : Pos d → Pos d} {s CK : ℝ}
  {w f₀ : Phase d → ℝ} {q : ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem iid_init (hf : IsProbDensity f₀) (m : ℕ) (g : Fin m → Phase d → ℝ)
    (hg : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g k))
    (hgc : ∀ k, HasCompactSupport (g k)) :
    letI := fun N => LaneE.prodLaw_isProbabilityMeasure hf N
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (_ : IsProbabilityMeasure P₀)
      (Y : Ω₀ → (Fin m → ℝ)),
      TendstoInDistribution (fun N Z k => initFluct f₀ N (g k) Z) atTop Y
        (fun N => prodLaw f₀ N) P₀ := by
  haveI := fun N => LaneE.prodLaw_isProbabilityMeasure hf N
  have hCLT := (initFluct_prodLaw_clt hf g (fun i => (hg i).continuous)
    (fun i => (hgc i).exists_bound_of_continuous (hg i).continuous)).continuous_comp
    (PiLp.continuous_ofLp 2 (fun _ : Fin m => ℝ))
  exact ⟨_,_,_,_,_,hCLT⟩

theorem joint_of_field (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (hq : (d:ℝ) < q)
    {X : (N : ℕ) → Config d N → C(Icc (0:ℝ) T, Hq d q)}
    (hX : ∀ N Z t φ, ((X N Z t : Hq d q) : 𝓢'(PhaseE d, ℂ)) φ = empFluct K f T N Z t φ)
    {ζ : Ω → C(Icc (0:ℝ) T, Hq d q)}
    (h : letI := fun N => LaneE.prodLaw_isProbabilityMeasure hf.1 N
      TendstoInDistribution X atTop ζ (fun N => prodLaw f₀ N) P)
    (k : ℕ) :
    letI := fun N => LaneE.prodLaw_isProbabilityMeasure hf.1 N
    letI := h.aemeasurable_limit
    TendstoInDistribution (fun n x => ((fun i => x (Fin.castAdd n i)),X (k+n) x)) atTop id
      (fun n => prodLaw f₀ (k+n)) ((prodLaw f₀ k).prod (P.map ζ)) := by
  haveI := fun N => LaneE.prodLaw_isProbabilityMeasure hf.1 N
  have he := zeta_unique hq hf hsol hX
  subst X
  refine joint_pair hf.1 (Y := fun n => zeta hq hf hsol (k+n)) (W := ζ) (P := P)
    (fun n => zeta_measurable hq hf hsol hK2 hKb hs (k+n))
    (fun n => zeta_perm_of_pairing (zeta_distr hq hf hsol) (k+n)) ?_
  exact ⟨fun n => h.forall_aemeasurable (k+n),h.aemeasurable_limit,
    h.tendsto.comp (tendsto_atTop_mono (fun n => Nat.le_add_left n k) tendsto_id)⟩

theorem field_labels {d : ℕ} (hd : 2 ≤ d) (K : Pos d → Pos d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (s CK : ℝ) (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    (k : ℕ)
    (q : ℝ) (hq : (d : ℝ) < q) :
    letI := fun N => LaneE.prodLaw_isProbabilityMeasure hf.1 N
    ∃ (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d), IsWeightedCharSol K w f₀ T f Φ ∧
      (∀ f' Φ', IsWeightedCharSol K w f₀ T f' Φ' → ∀ t ∈ Icc (0 : ℝ) T, f' t = f t ∧ Φ' t = Φ t) ∧
    ∃ Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d,
      IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf ∧
      (∀ Z', IsVlasovTwoTimeFlowOn K T (fun t => f t) Z' → Z' = Zf) ∧
    ∃ ζN : (n : ℕ) → Config d (k + n) → C(Icc (0 : ℝ) T, Hq d q),
      (∀ n Z t φ, ((ζN n Z t : Hq d q) : 𝓢'(PhaseE d, ℂ)) φ = empFluct K f T (k + n) Z t φ) ∧
    ∃ (μ : Measure C(Icc (0 : ℝ) T, Hq d q)) (_ : IsProbabilityMeasure μ),
      TendstoInDistribution (fun n Z => ((fun i => Z (Fin.castAdd n i)), ζN n Z)) atTop id
        (fun n => prodLaw f₀ (k+n)) ((prodLaw f₀ k).prod μ) := by
  haveI := fun N => LaneE.prodLaw_isProbabilityMeasure hf.1 N
  obtain ⟨f,Φ,hsol,hu,Z,hZ,hZu,X,hX,η,_,_,Ω,mΩ,P,hP,ζ,h,_,_⟩ :=
    field_through_c3 hd K hK2 s CK hs hKb hr w f₀ hw hf T hT0 hT (fun N => prodLaw f₀ N)
      (fun _ _ h => h) (iid_init hf.1) q hq
  have := h.aemeasurable_limit
  exact ⟨f,Φ,hsol,hu,Z,hZ,hZu,fun n => X (k+n),fun n => hX (k+n),P.map ζ,inferInstance,
    joint_of_field hK2 hs hKb hf hsol hq hX h k⟩

#print axioms iid_init
#print axioms joint_of_field
#print axioms field_labels
#check field_labels
end KineticRiesz.Pro.Tagged
