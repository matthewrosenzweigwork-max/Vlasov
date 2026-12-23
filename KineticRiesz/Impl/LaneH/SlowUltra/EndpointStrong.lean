module
public import KineticRiesz.Impl.LaneH.SlowUltra.CompactStrong
public import KineticRiesz.Impl.LaneH.SlowUltra.EndpointIdentification
public import KineticRiesz.Impl.LaneH.SlowUltra.EndpointCondition
public import KineticRiesz.Impl.LaneH.G4b.Comp

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG
open KineticRiesz.LaneA.LocalUniq KineticRiesz.Impl.LaneD KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal ContDiff
variable {d N : ℕ}

theorem etvDist_map_contract {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {F : X → Y} (hF : Measurable F) :
    etvDist (μ.map F) (ν.map F) ≤ etvDist μ ν := by
  have hμ : IsFiniteMeasure (μ.map F) := Measure.isFiniteMeasure_map _ _
  have hν : IsFiniteMeasure (ν.map F) := Measure.isFiniteMeasure_map _ _
  have hE (P : Measure X) [IsFiniteMeasure P] :
      (P.map F).toSignedMeasure = P.toSignedMeasure.map F := by
    ext A hA
    rw [Measure.toSignedMeasure_apply_measurable hA,VectorMeasure.map_apply _ hF hA,
      Measure.toSignedMeasure_apply_measurable (hF hA),measureReal_def,measureReal_def,Measure.map_apply hF hA]
  rw [etvDist_eq_etvDist_toSignedMeasure,etvDist_eq_etvDist_toSignedMeasure,hE μ,hE ν,
    VectorMeasure.etvDist,VectorMeasure.etvDist]
  have hsub : μ.toSignedMeasure.map F - ν.toSignedMeasure.map F =
      (μ.toSignedMeasure - ν.toSignedMeasure).map F := by
    exact ((VectorMeasure.mapGm F : SignedMeasure X →+ SignedMeasure Y).map_sub _ _).symm
  rw [hsub]
  exact (VectorMeasure.variation_map_le univ).trans_eq (by rw [Measure.map_apply hF MeasurableSet.univ,preimage_univ])

theorem contiguous_map {P Q : (N : ℕ) → Measure (Config d N)} (h : ContiguousTo P Q)
    {Y : (N : ℕ) → Config d N → Config d N} (hY : ∀ N, Measurable (Y N)) :
    ContiguousTo (fun N => (P N).map (Y N)) (fun N => (Q N).map (Y N)) := by
  intro A hA hlim
  simp_rw [Measure.map_apply (hY _) (hA _)] at hlim ⊢
  exact h (fun N => Y N ⁻¹' A N) (fun N => hY N (hA N)) hlim

theorem margLE_map_velRev {k : ℕ} (hk : k ≤ N) (P : Measure (Config d N)) :
    margLE k hk (P.map velRev) = (margLE k hk P).map velRev := by
  have hR : Measurable (fun (Z : Config d N) (i : Fin k) => Z (Fin.castLE hk i)) := by fun_prop
  unfold margLE
  rw [Measure.map_map hR continuous_velRev.measurable,Measure.map_map continuous_velRev.measurable hR]
  rfl

theorem prob_vflip {g : Phase d → ℝ} (hg : IsProbDensity g) :
    IsProbDensity (fun z => g (vflip z)) :=
  KineticRiesz.Impl.LaneH.G4b.isProbDensity_comp_inv hg vflip.continuous vflip.continuous
    vflip_vflip vflip_vflip
    ((MeasurePreserving.id (volume : Measure (Pos d))).prod
      (Measure.measurePreserving_neg (volume : Measure (Pos d))))

/-- Identification in both directions on the original two-sided continuum
window, with pointwise exact velocity reversal and no change of center law. -/
theorem endpoints_strong_of_l233 (hd : 2 ≤ d) (hMain : ThmMainAt d)
    {s h : ℝ} (hs : 0 < s) (hr : EqRange d s) (hh : 0 < h)
    {g : Phase d → ℝ} (hg : IsProbDensity g) (hgs : ContDiff ℝ ∞ g) (hK : HasCompactSupport g)
    {F : ℝ → Phase d → ℝ} (hF : IsSmoothRieszSol s 1 g (-h) h F) :
    ∀ t ∈ ({-h,h} : Set ℝ),
      ContiguousTo (fun N => (prodLaw g N).map (endFlow d N s t)) (fun N => prodLaw (F t) N) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ N in atTop, ∀ hk : k ≤ N,
        etvDist (margLE k hk ((prodLaw g N).map (endFlow d N s t))) (prodLaw (F t) k) ≤ ε := by
  have hsd : s < d := by linarith [eqRange_subcritical hr]
  let u : Icc (0:ℝ) h := ⟨h,hh.le,le_rfl⟩
  have hNC (N : ℕ) : ∀ᵐ Z ∂prodLaw g N, NoCollision Z := by
    rw [← densLaw_prodDens hg.1 hgs.continuous.measurable]
    exact ae_noCollision_densLaw (by omega) (prodDens g N)
  have hFF := LocalCont.sol_mono hF (neg_nonpos.mpr hh.le) le_rfl
  have hBack := isSmoothRieszSol_rev hF
  let gR := fun z => g (vflip z)
  let FR := fun t z => F (-t) (vflip z)
  have hFR : IsSmoothRieszSol s 1 gR 0 h FR := by
    have he := LocalCont.sol_mono hBack (neg_nonpos.mpr hh.le) (show h ≤ -(-h) by simp)
    exact he
  have hFRh : FR h = fun z => F (-h) (vflip z) := rfl
  have hGR : IsProbDensity gR := prob_vflip hg
  have hFneg : IsProbDensity (F (-h)) :=
    smooth_slice_probability (Or.inl ⟨hs,hsd⟩) hg (by linarith) (neg_nonpos.mpr hh.le) hh.le hF (-h)
      ⟨le_rfl,by linarith⟩
  have hFnegM := (SpatialDecay.contDiff_slice (show -h ∈ Icc (-h) h from ⟨le_rfl,by linarith⟩)
    hF.smooth).continuous.measurable
  intro t ht
  simp only [mem_insert_iff,mem_singleton_iff] at ht
  rcases ht with ht | ht
  · rw [ht]
    obtain ⟨hcont,hTV⟩ := compact_strong_product_of_l233 hd hMain hs hr hh hGR
      (hgs.comp vflip.contDiff) (hK.comp_homeomorph vflip.toHomeomorph) hFR
    have hprod (k : ℕ) : (prodLaw (FR h) k).map velRev = prodLaw (F (-h)) k := by
      rw [hFRh,← prodLaw_velRev hFneg hFnegM,Measure.map_map continuous_velRev.measurable continuous_velRev.measurable]
      have he : (velRev : Config d k → Config d k) ∘ velRev = id := funext velRev_velRev
      rw [he,Measure.map_id]
    have hq (N : ℕ) : (prodLaw g N).map (endFlow d N s (-h)) =
        (lawAt (pairField ((N:ℝ)⁻¹) (rieszForce s)) h (prodLaw gR N) u).map velRev := by
      simpa only [show (odeField s 1 : Config d N → Config d N) = pairField (1/(N:ℝ)) (rieszForce s) from rfl,
        one_div] using endpoint_product_signed_law hs hsd hh.le hg hgs.continuous.measurable (by omega : 1 ≤ d) (N := N)
    refine ⟨?_,fun k hk ε hε => ?_⟩
    · have hc := contiguous_map (hcont (fun _ => u)) (fun _ => continuous_velRev.measurable)
      change ContiguousTo (fun N => (lawAt (pairField ((N:ℝ)⁻¹) (rieszForce s)) h (prodLaw gR N) u).map velRev)
        (fun N => (prodLaw (FR h) N).map velRev) at hc
      simpa only [hq,hprod] using hc
    · filter_upwards [hTV k hk ε hε] with n hn hkn
      rw [hq,margLE_map_velRev,← hprod k]
      have h₁ : IsProbabilityMeasure (prodLaw (FR h) k) := LaneE.prodLaw_isProbabilityMeasure (prob_vflip hFneg) k
      have h₂ : IsProbabilityMeasure (prodLaw gR n) := LaneE.prodLaw_isProbabilityMeasure hGR n
      have hNC' : ∀ᵐ Z ∂prodLaw gR n, NoCollision Z := by
        rw [← densLaw_prodDens hGR.1 (hgs.comp vflip.contDiff).continuous.measurable]
        exact ae_noCollision_densLaw (by omega) (prodDens gR n)
      have he := endFlow_lawAt hs.le u hNC'
      rw [show (odeField s 1 : Config d n → Config d n) = pairField ((n:ℝ)⁻¹) (rieszForce s) from by rw [← one_div]; rfl] at he
      have hfin : IsFiniteMeasure (margLE k hkn (lawAt (pairField ((n:ℝ)⁻¹) (rieszForce s)) h
          (prodLaw gR n) u)) := by rw [← he]; unfold margLE; infer_instance
      exact (etvDist_map_contract continuous_velRev.measurable).trans (hn hkn u)
  · rw [ht]
    obtain ⟨hcont,hTV⟩ := compact_strong_product_of_l233 hd hMain hs hr hh hg hgs hK hFF
    have hq (N : ℕ) : (prodLaw g N).map (endFlow d N s h) =
        lawAt (pairField ((N:ℝ)⁻¹) (rieszForce s)) h (prodLaw g N) u := by
      simpa only [show (odeField s 1 : Config d N → Config d N) = pairField (1/(N:ℝ)) (rieszForce s) from rfl,
        one_div] using endFlow_lawAt hs.le u (hNC N)
    refine ⟨?_,fun k hk ε hε => ?_⟩
    · simp_rw [hq]
      exact hcont (fun _ => u)
    · filter_upwards [hTV k hk ε hε] with n hn hkn
      rw [hq]
      exact hn hkn u

end KineticRiesz.Impl.LaneH.SlowUltra
