module
public import KineticRiesz.Pro.ClassClamp
public import KineticRiesz.Pro.ClassFamilies
public import KineticRiesz.Pro.ClassEvents
public import KineticRiesz.Pro.ClassExit
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassStab
variable {d n q N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}

open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneA.ThClass
variable {T Tst s c₀ b r L : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} {Q : ℝ → Config d n → ℝ}

/-- The stopping proof from ClassSurvivalRow, with the actual input exception
set retained in its output, so empty exceptional input cannot be replaced by a
new witness in the existential survivors predicate. -/
theorem survival_row_fixed_indices (hd : 1 ≤ d) (hs : 0 ≤ s) (hsd : s+1 < d)
    (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hb : BumpWith q hq c₀ h f₀) (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    (Q P E : ℝ → Config d n → ℝ)
    {T c C ξ l γ : ℝ} (hn : 1 < (n : ℝ)) (hT : 0 ≤ T) (hTT : T ≤ Tst)
    (hc : 0 < c) (hC : 0 ≤ C) (hg : 0 ≤ γ) (hgξ : 3*l + γ ≤ ξ)
    (hr : ((C + 3*(γ * Real.log n)/c)*T + 1/c) * Real.exp ((2/c)*T) < l * Real.log n)
    (hprob : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, IsProbabilityMeasure (densMeas (compDens f₀ Ψ i t)))
    (hQ : ContinuousOn (Function.uncurry Q) (Icc 0 T ×ˢ univ))
    (hP : ∀ t ∈ Icc (0 : ℝ) T, Measurable (P t))
    (hE : ∀ t ∈ Icc (0 : ℝ) T, Measurable (E t))
    (hscore : ∀ t ∈ Icc (0 : ℝ) T,
      ∫⁻ z, scoreCost (l * Real.log n) (Q t) z ∂repLaw f₀ Ψ t ≤ ENNReal.ofReal C)
    (hpe : ∀ t ∈ Icc (0 : ℝ) T,
      ∫⁻ z, ENNReal.ofReal (Real.exp (c * P t z)) ∂repLaw f₀ Ψ t ≤ ENNReal.ofReal C)
    (hee : ∀ t ∈ Icc (0 : ℝ) T,
      ∫⁻ z, ENNReal.ofReal (E t z) ∂repLaw f₀ Ψ t ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-ξ)))
    {R M Rr H B K Cp : ℝ} (hl : 0 ≤ l) (hB : 0 ≤ B) (hH : 0 < H) (hHn : H ≤ n)
    (hlg : 1 ≤ l*Real.log n/2) (hHr : 1 + 3*l + B + γ ≤ H/2) (hKr : 3*l + B + γ ≤ K*l/2)
    (hV : c₀ * (volume (Metric.closedBall (0 : Phase d) R)).toReal ≤ C)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ i z, compDens f₀ Ψ i t z ≠ 0 → ‖z‖ ≤ R)
    (htail : ∀ t ∈ Icc (0 : ℝ) T, repLaw f₀ Ψ t {x | l*Real.log n/2 < |Q t x|} ≤
      ENNReal.ofReal (C * Real.exp (-K*(l*Real.log n/2))))
    (hL : 0 < R) (hM : 0 ≤ M) (hRr : 0 ≤ Rr) (hCp : 0 ≤ Cp)
    (hfM : ∀ t ∈ Icc (0 : ℝ) T, ∀ i z, compDens f₀ Ψ i t z ≤ M)
    (hrad : ∀ t ∈ Icc (0 : ℝ) T, ∀ i z, compDens f₀ Ψ i t z ≠ 0 → ∀ k, planeRadius q hq k z.1 ≤ Rr)
    {η lam A A' A'' Csp δ : ℝ} {Kx : Set (Pos d)} {m : ℕ}
    (spec exc : Finset (Fin n)) (hse : spec ⊆ exc)
    (hcube : ∀ i, i ∉ exc → ∀ j, side i j = m)
    (hsp : ∀ i ∈ spec, ∀ j, |(side i j : ℝ) - m| ≤ Csp * Real.sqrt m)
    (hex : ∀ i ∈ exc \ spec, ∀ j, |(side i j : ℝ) - m| ≤ Csp * (n : ℝ) ^ lam)
    (ha : ∀ j, 0 ≤ famA A A' A'' j)
    (hrad1 : ∀ j, 2*(n : ℝ) ^ (-famA A A' A'' j) ≤ 1)
    (hcard : ∀ j, ((famPairs spec exc j).card : ℝ) ≤ Cp * (n : ℝ)^(famU η j))
    (hγ : ∀ j, 3*l + famU η j - famA A A' A'' j * (((d-q : ℕ) : ℝ)-1) ≤ -γ)
    (hδ : 0 < δ)
    (hKx : ∀ t ∈ Icc (0 : ℝ) T, ∀ i z, compDens f₀ Ψ i t z ≠ 0 →
      z.1 ∈ Kx ∧ ∀ j, δ ≤ planeRadius q hq j z.1)
    (hHess : ∀ t ∈ Icc (0 : ℝ) T, ∀ i z, 0 < h (Ψ i t 0 z) →
      ‖fderiv ℝ (fun y => h (Ψ i t 0 y)) z‖ ≤ (n:ℝ))
    {Dpow : ℝ} (hDpow : Dpow + 1 ≤ B - 2)
    (hdiff : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Config d n,
      (∀ i, 0 < compDens f₀ Ψ i t (x i)) →
      (∀ i j, i ≠ j → (n:ℝ)^(-A) < gridDist q hq (x i).1 (x j).1) →
      ∀ i, ‖accR s hq N side exc (fun j => (x j).1) i -
        refAcc s hq f₀ ζ N side Ψ i t (x i).1‖ ≤ (n:ℝ)^Dpow)
    (hpos : ∀ t ∈ Icc (0:ℝ) T, ∀ x, 0 ≤ P t x ∧ 0 ≤ E t x)
    (hder : ∀ t ∈ Ioo (0:ℝ) T, ∀ X : ℝ → Config d n,
      (∀ i, 1/(H*Real.log n) < h (Ψ i t 0 (X t i))) →
      (∀ i, 0 < compDens f₀ Ψ i t (X t i)) →
      (∀ i j, i ≠ j → (n:ℝ)^(-A) < gridDist q hq (X t i).1 (X t j).1) →
      (∀ i j, i ≠ j → (i ∈ exc ∨ j ∈ exc) →
        (n:ℝ)^(-A') < gridDist q hq (X t i).1 (X t j).1) →
      (∀ i j, i ≠ j → (i ∈ spec ∨ j ∈ spec) →
        (n:ℝ)^(-A'') < gridDist q hq (X t i).1 (X t j).1) →
      |Q t (X t)| < l*Real.log n →
      (∀ i, HasDerivWithinAt (fun u => X u i)
         ((X t i).2,accR s hq N side exc (fun j => (X t j).1) i) (Icc (0:ℝ) T) t) →
      (∀ i, ‖accR s hq N side exc (fun j => (X t j).1) i -
        refAcc s hq f₀ ζ N side Ψ i t (X t i).1‖ ≤ (n:ℝ)^Dpow) →
      (∃ v, HasDerivAt (fun u => Q u (X u)) v t ∧ |v| ≤ (n:ℝ)^(B-2)) ∧
      ∃ v, HasDerivAt (fun u => Real.log (repDensity f₀ Ψ u (X u)) + Q u (X u)) v t ∧
        |v| ≤ C + P t (X t) + E t (X t)) :
    ∃ (Y : ℝ → Config d n → Config d n) (S : Set (Config d n))
        (acc : ℝ → Config d n → Fin n → Pos d),
    survivors s hq lam A A' A'' Kx δ T Csp N m side Y S acc ∧
    (∀ x ∈ S, ∀ t ∈ Icc (0:ℝ) T, acc t x = accR s hq N side exc (fun j => (Y t x j).1)) ∧
    MeasurableSet S ∧
    Measurable (fun p : Config d n × ℝ => Y p.2 p.1) ∧
    prodLaw f₀ n Sᶜ ≤ ENNReal.ofReal
      ((T * (C+C+C+c*C) + (T+2)*(2*C) +
        (Fintype.card (Fin 3) : ℝ) * (Cp * sbConst d q M Rr R * (1 + (T*(2*R) + 1) * 2 ^ (d-q)))) *
        (n : ℝ) ^ (-γ)) ∧
    ∀ t ∈ Icc (0 : ℝ) T,
      ((prodLaw f₀ n).restrict S).map (Y t) ≤
        (n : ℝ≥0∞) ^ (3*l) • Measure.pi (fun i => densMeas (compDens f₀ Ψ i t)) := by
  have hn0 := zero_lt_one.trans hn
  have hlog := Real.log_pos hn
  let b := 1/(H * Real.log n)
  let r := l * Real.log n
  have hb0 : 0 < b := by unfold b; positivity
  have hr0 : 0 < r := by unfold r; linarith
  have hc₀ := bump_c_pos hb
  let G := repDensity f₀ Ψ
  let J := fun t i (x : Config d n) => h (Ψ i t 0 (x i))
  let U := fun t x => C + P t x + E t x
  let ρ := fun j => (n:ℝ)^(-famA A A' A'' j)
  let Reg := pathRegion hq (famPairs spec exc) ρ J Q b r
  have hJ (i) : ContinuousOn (fun p : ℝ × Config d n => J p.1 i p.2) (Icc 0 T ×ˢ univ) := by
    have hj : ContinuousOn (fun p : ℝ × Phase d => h (Ψ i p.1 0 p.2)) (Icc 0 Tst ×ˢ univ) :=
      fun p hp => (Impl.LaneA.LemEstTransport.compFlow_transport hd hs hsd hb hζ hΨ i hp.1 p.2).continuousWithinAt
    have hf : Continuous (fun p : ℝ × Config d n => (p.1,p.2 i)) :=
      continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)
    have hf' : MapsTo (fun p : ℝ × Config d n => (p.1,p.2 i))
        (Icc 0 T ×ˢ univ) (Icc 0 Tst ×ˢ univ) :=
      fun p hp => ⟨⟨hp.1.1,hp.1.2.trans hTT⟩,mem_univ _⟩
    exact hj.comp hf.continuousOn hf'
  have hG (t x) (hz : ∀ i, b < J t i x) : G t x = ∏ i, c₀ * Real.exp (-1 / J t i x) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (hb.2.2.1 _).trans (ite_eq_left (hb0.trans (hz i)))
  have hpos' (t x) (hz : Reg t x) (i) : 0 < compDens f₀ Ψ i t (x i) := by
    unfold compDens
    rw [hb.2.2.1,ite_eq_left (hb0.trans (hz.2.1 i))]
    exact mul_pos hc₀ (Real.exp_pos _)
  have hmem (t) (ht : t ∈ Icc 0 T) (x) (hz : Reg t x) (i) :
      (x i).1 ∈ Kx ∧ ∀ j, δ ≤ planeRadius q hq j (x i).1 :=
    hKx t ht i _ (hpos' t x hz i).ne'
  obtain ⟨Y,F,hY0,hY,hYd,hvol,_,hF⟩ :=
    exists_rep_flow hδ (by positivity : 0 < (n:ℝ)^(-A)) hs hq N side exc hT
  let acc := fun t z => F (fun j => (Y t z j).1)
  have hacc (t) (ht : t ∈ Icc 0 T) (z) (hz : Reg t (Y t z)) :
      acc t z = accR s hq N side exc (fun j => (Y t z j).1) :=
    hF _ (fun i => (hmem t ht _ hz i).2) fun i j hij => ((famGrid.mp hz.1).1 i j hij).le
  have hdY (z t) (ht : t ∈ Icc 0 T) (i) : HasDerivWithinAt (fun u => Y u z i)
      ((Y t z i).2,acc t z i) (Icc 0 T) t := hasDerivWithinAt_pi.1 (hYd z t ht) i
  have hd' (t) (ht : t ∈ Ioo 0 T) (z) (hz : Reg t (Y t z)) :
      LocalBounds Y J Q ((n:ℝ)^(B-2)) R t z ∧
      ∃ v, HasDerivAt (fun u => Real.log (G u (Y u z)) + Q u (Y u z)) v t ∧ |v| ≤ U t (Y t z) := by
    have ht' := Ioo_subset_Icc_self ht
    have hdY' := hdY z t ht'
    rw [hacc t ht' z hz] at hdY'
    obtain ⟨ha₀,ha₁,ha₂⟩ := famGrid.mp hz.1
    have hp := hpos' t _ hz
    have hdf := hdiff t ht' _ hp ha₀
    obtain ⟨hq',hd''⟩ := hder t ht (fun u => Y u z) hz.2.1 hp ha₀ ha₁ ha₂ hz.2.2 hdY' hdf
    refine ⟨⟨fun i => ?_,fun i => ?_,hq'⟩,hd''⟩
    · exact ⟨(Y t z i).2,((hdY' i).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).fst,
        (norm_snd_le _).trans (hR t ht' i _ (hp i).ne')⟩
    · obtain ⟨v,hv,hv'⟩ := height_deriv hd hs hsd hb hζ hΨ hTT ht (Y := fun u => Y u z i)
        (hdY' i) hn0 (hHess t ht' i _ (hb0.trans (hz.2.1 i))) (hdf i)
      exact ⟨v,hv,hv'.trans (Real.rpow_le_rpow_of_exponent_le hn.le hDpow)⟩
  have hu (t) (ht : t ∈ Icc 0 T) (x) (_ : Reg t x) : 0 ≤ U t x :=
    add_nonneg (add_nonneg hC (hpos t ht x).1) (hpos t ht x).2
  obtain ⟨σ,D,hσ,hm,hi,hzero,hpre,hstop⟩ :=
    region_stop_on (Pairs := famPairs spec exc) (ρ := ρ) (hq := hq) (Q := Q) (H := J) (G := G)
      (U := U) (V := R) hT hc₀ hb0 hr0 (by positivity : 0 ≤ (n:ℝ)^(B-2))
      hY0 hY hJ hQ hG hu hd'
  let S := {z | T < σ z}
  have hSurv : survivors s hq lam A A' A'' Kx δ T Csp N m side Y S acc := by
    refine ⟨spec,exc,hse,hcube,hsp,hex,fun z hz => ?_⟩
    have hz' (t) (ht : t ∈ Icc 0 T) : Reg t (Y t z) :=
      (hpre z t ht (ht.2.trans_lt hz)).1
    refine ⟨hY0 z,fun i t ht => hdY z t ht i,fun i t ht => congrFun (hacc t ht z (hz' t ht)) i,
      fun t ht => hmem t ht _ (hz' t ht),fun t ht => (famGrid.mp (hz' t ht).1).1,
      fun t ht => (famGrid.mp (hz' t ht).1).2.1,fun t ht => (famGrid.mp (hz' t ht).1).2.2⟩
  have hQm (t) (ht : t ∈ Icc 0 T) : Measurable (Q t) :=
    (hQ.comp_continuous (continuous_const.prodMk continuous_id') fun x => ⟨ht,mem_univ _⟩).measurable
  have hvm (t) (ht : t ∈ Icc 0 T) :
      (volume.restrict {z | t < σ z}).map (Y t) ≤ volume :=
    (Measure.map_mono Measure.restrict_le_self (hvol t ht).measurable).trans_eq (hvol t ht).map_eq
  have hs' := representative_stop hb hΨ Y σ Q P E (accum D) D hn hT hTT hc hC hg hgξ hr
    hprob hi (fun z t ht => accum_eq ht.1 D z) hm (accum_meas hm) hσ hQm hP hE
    (fun t ht => (hvol t ht).measurable.aemeasurable) hvm
    (fun t ht z => hzero z t ht)
    (fun t ht z hz => by
      obtain ⟨hz',hD,hI,hg0,hgt,hQ0,hlg'⟩ := hpre z t ht hz
      exact ⟨hg0,hgt,(hpos t ht _).2,hD,hQ0,hz'.2.2.le,hI.le,hlg'⟩)
    hscore hpe hee hl hB hH hHn hlg hHr hKr hV hR htail (by positivity : 0 < 2*R)
    hM hRr hCp hfM hrad (famPairs spec exc) (famA A A' A'') (famU η)
    (famPair_ne spec exc) ha hrad1 hcard hγ hstop
  have he : Sᶜ = {z | σ z ≤ T} := by ext z; simp [S]
  have hKeepsIndices : ∀ x ∈ S, ∀ t ∈ Icc (0:ℝ) T,
      acc t x = accR s hq N side exc (fun j => (Y t x j).1) := by
    intro x hx t ht
    apply hacc t ht x
    exact (hpre x t ht (ht.2.trans_lt hx)).1
  refine ⟨Y,S,acc,hSurv,hKeepsIndices,measurableSet_lt measurable_const hσ,
    (hY.comp continuous_swap).measurable,?_,hs'.2⟩
  rw [he]
  exact hs'.1

#print axioms survival_row_fixed_indices
end KineticRiesz.Pro.Class
