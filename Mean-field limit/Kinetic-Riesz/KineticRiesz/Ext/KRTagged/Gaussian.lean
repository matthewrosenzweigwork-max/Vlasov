module
public import KineticRiesz.Ext.KRTagged.Vector
public import KineticRiesz.Ext.KRTagged.Scalar

/-! Gaussianity of the full path. C3 determines every finite
vector of Schwartz evaluations. The stability identity for two iid
copies is an equality of path laws, checked on the separating family.
Its scalar characteristic equation yields every real projection. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set SchwartzMap BesselPotentialSpace
open scoped NNReal ENNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Pro.Fluct

variable {d : ℕ} {q : ℝ} {T : ℝ≥0}
  {μ : Measure C(Icc (0:ℝ) T,Hq d q)} [IsProbabilityMeasure μ]

theorem field_gaussian_of_eucl
    (hg : ∀ m (t : Fin m → Icc (0:ℝ) T) (φ : Fin m → 𝓢(PhaseE d,ℂ)),
      IsGaussian (μ.map (eucl t φ)) ∧ ∀ L : StrongDual ℝ (EuclideanSpace ℝ (Fin m)),
        ∫ x, L x ∂μ.map (eucl t φ) = 0) :
    IsGaussian μ ∧ ∀ L : StrongDual ℝ C(Icc (0:ℝ) T,Hq d q), ∫ x, L x ∂μ = 0 := by
  refine stable_gaussian μ (fun a b c he => ?_)
  obtain ⟨t,φ,_,hsep⟩ := measure_eq_of_fidi_rational_tests d q T
  refine hsep _ _ inferInstance inferInstance ?_
  intro m j k
  let u := fun i => t (j i)
  let ψ := fun i => φ (k i)
  let F := eucl (q := q) u ψ
  obtain ⟨hG,hL⟩ := hg m u ψ
  have hF : Measurable F := (eucl_cont u ψ).measurable
  have hh := gaussian_stable (μ.map F) hL a b c he
  rw [Measure.map_prod_map _ _ hF hF,Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) hF] at hh
  have h₁ : (fun p => a • p.1 + b • p.2) ∘ Prod.map F F =
      F ∘ (fun p => a • p.1 + b • p.2) := by
    funext p
    simp only [Function.comp_apply,Prod.map_fst,Prod.map_snd,F,eucl_add,eucl_smul]
  have h₂ : (fun x => c • x) ∘ F = F ∘ (fun x => c • x) := by
    funext x; exact (eucl_smul u ψ c x).symm
  rw [h₁,h₂,← Measure.map_map hF (by fun_prop),← Measure.map_map hF (by fun_prop)] at hh
  have hπ := (PiLp.continuous_ofLp 2 (fun _ : Fin m => ℝ)).measurable
  have hf := congrArg (fun ν => ν.map (WithLp.ofLp : EuclideanSpace ℝ (Fin m) → Fin m → ℝ)) hh
  rw [Measure.map_map hπ hF,Measure.map_map hπ hF] at hf
  exact hf

theorem field_labels_gaussian {d : ℕ} (hd : 2 ≤ d) (K : Pos d → Pos d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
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
        (fun n => prodLaw f₀ (k+n)) ((prodLaw f₀ k).prod μ) ∧
      IsGaussian μ ∧ ∀ L : StrongDual ℝ C(Icc (0:ℝ) T,Hq d q), ∫ x, L x ∂μ = 0 := by
  haveI := fun N => LaneE.prodLaw_isProbabilityMeasure hf.1 N
  obtain ⟨f,Φ,hsol,hu,Z,hZ,hZu,X,hX,η,_,_,Ω,mΩ,P,hP,ζ,h,_,h3⟩ :=
    field_through_c3 hd K hK2 s CK hs hKb hr w f₀ hw hf T hT0 hT (fun N => prodLaw f₀ N)
      (fun _ _ h => h) (iid_init hf.1) q hq
  have := h.aemeasurable_limit
  refine ⟨f,Φ,hsol,hu,Z,hZ,hZu,fun n => X (k+n),fun n => hX (k+n),P.map ζ,inferInstance,
    joint_of_field hK2 hs hKb hf hsol hq hX h k,?_⟩

  have hT' : ENNReal.ofReal T < vlasovTStar K w f₀ := by simpa using hT
  obtain ⟨f',Φ',hsol',_,hmain⟩ := KineticRiesz.thm_main hd K s hs hK2 CK hKb hr w f₀ hw hf T
    hT0 hT' (fun N => prodLaw f₀ N) (fun _ => inferInstance) (fun _ _ h => h)
  obtain ⟨_,_,⟨hat,hct⟩,_⟩ := hmain (fun N => ((N:ℝ)-1)⁻¹) (Or.inl rfl)
  have hct' (t : Icc (0:ℝ) T) : ContiguousTo
      (fun N => lawAt (newtonField K) T (prodLaw f₀ N) t) (fun N => prodLaw (f t) N) := by
    rw [← (hu _ _ hsol' _ t.2).1]
    exact hct (fun _ => t)
  have hft (t : Icc (0:ℝ) T) : IsProbDensity (f t) :=
    Impl.LaneE.Criterion.isProbDensity_of_continuous (hsol.regular _ t.2).1.continuous
      (hsol.nonneg _ t.2) (Impl.LaneE.Criterion.densMeas_isProbabilityMeasure_of_sol hf hsol t.2)
  have hμ : TendstoInDistribution X atTop id (fun N => prodLaw f₀ N) (P.map ζ) := by
    refine ⟨h.forall_aemeasurable,aemeasurable_id,?_⟩
    simpa using! h.tendsto
  apply field_gaussian_of_eucl
  intro m t φ
  refine eucl_gaussian hft hX hat hct' hμ t φ (fun g hg hgc => ?_)
  obtain ⟨G,_,_,he⟩ := h3 (fun _ => rfl) m t g hg hgc
  rw [AEMeasurable.map_map_of_aemeasurable (eucl_cont _ _).aemeasurable h.aemeasurable_limit]
  exact ⟨_,he⟩

#print axioms field_gaussian_of_eucl
#print axioms field_labels_gaussian
#check field_labels_gaussian
end KineticRiesz.Pro.Tagged
