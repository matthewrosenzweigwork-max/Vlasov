module

public import KineticRiesz.Impl.LaneL.TR6c2Matching

/-!
# th:round, node TR6c2 (Lane L): pairInt_merge (merge of two alternating paths through the exposed edge)
Imports the staged KineticRiesz.Impl.LaneL.TR6c2Matching (no copy of its MatchComb, MargConst, MatchStep or MatchMerge sections).
Section MergeState of probe L04_pairint_merge.lean (lines 399-516), moved here unchanged.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneL.Round

open MeasureTheory Function Finset
open KineticRiesz.Impl.LaneG.Round
open scoped ENNReal

section MergeState

variable {α : Type*} [MeasurableSpace α] (P : Measure α) [SigmaFinite P]
variable {ι : Type*} [LinearOrder ι]

/-- `lmarginal_merge` with the integrand given pointwise (helper, Lane L). -/
theorem lmarginal_merge' {a c p q : ι} (hac : a ≠ c) (hpa : p ≠ a) (hpc : p ≠ c) (hqa : q ≠ a)
    (hqc : q ≠ c) {G : (ι → α) → ℝ≥0∞} (hG : Measurable G) (hGa : ∀ y x, G (update y a x) = G y)
    (hGc : ∀ y x, G (update y c x) = G y) {A k B : α → α → ℝ≥0∞} (hA : Measurable (uncurry A))
    (hk : Measurable (uncurry k)) (hB : Measurable (uncurry B)) {F : (ι → α) → ℝ≥0∞}
    (hF : ∀ z, F z = G z * (A (z p) (z a) * (k (z a) (z c) * B (z c) (z q)))) (y : ι → α) :
    (∫⋯∫⁻_{a, c}, F ∂fun _ => P) y = G y * kcomp P (kcomp P A k) B (y p) (y q) := by
  have hFe : F = fun z => G z * (A (z p) (z a) * (k (z a) (z c) * B (z c) (z q))) := funext hF
  subst hFe
  exact lmarginal_merge P hac hpa hpc hqa hqc hG hGa hGc hA hk hB y

/-- Merging the two alternating paths through the edge `{a, c}` (Lane L, statement for H review):
the pair integral over `U` equals the pair integral over `U ∖ {a, c}` for the merged state
`(mergeσ, mergeO)` and the restricted second matching `update (update τ a a) c c`. -/
theorem pairInt_merge {k : α → α → ℝ≥0∞} (hk : Measurable (uncurry k)) {U : Finset ι} {σ τ : ι → ι}
    {O : ι → α → α → ℝ≥0∞} (hO : ∀ i, Measurable (uncurry (O i)))
    (hσ : ∀ i ∈ U, σ i ∈ U ∧ σ i ≠ i ∧ σ (σ i) = i) (hτ : ∀ i ∈ U, τ i ∈ U ∧ τ i ≠ i ∧ τ (τ i) = i)
    (hcons : ∀ i ∈ U, ∀ x z, O (σ i) x z = O i z x)
    {a c : ι} (ha : a ∈ U) (hc : c ∈ U) (hac : a < c) (hτa : τ a = c) (hcσ : c ≠ σ a) (y : ι → α) :
    pairInt P k U σ O τ y =
      pairInt P k ((U.erase a).erase c) (mergeσ σ a c) (mergeO P k O σ a c) (update (update τ a a) c c) y := by
  have hca : c ≠ a := hac.ne'
  obtain ⟨hpa, hpc, hqa, hqc, hpq⟩ := merge_facts hσ ha hc hca hcσ
  have hkk : ∀ _ : ι, Measurable (uncurry k) := fun _ => hk
  have hσ1 := isMatchOn_erase hσ ha
  have hc1 : c ∈ (U.erase a).erase (σ a) := Finset.mem_erase.2 ⟨hcσ, Finset.mem_erase.2 ⟨hca, hc⟩⟩
  have hσ2 := isMatchOn_erase hσ1 hc1
  have hcons1 : ∀ i ∈ (U.erase a).erase (σ a), ∀ x z, O (σ i) x z = O i z x :=
    fun i hi => hcons i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
  have hτU' : ∀ i ∈ (U.erase a).erase c, τ i ∈ (U.erase a).erase c := by
    have h := isMatchOn_erase hτ ha
    rw [hτa] at h
    exact fun i hi => (h i hi).1
  have hτU'' : ∀ i ∈ (U.erase a).erase c, update (update τ a a) c c i = τ i := fun i hi => by
    simp only [Finset.mem_erase] at hi
    rw [update_of_ne hi.1, update_of_ne hi.2.1]
  have haU' : a ∉ (U.erase a).erase c := by simp
  have hcU' : c ∉ (U.erase a).erase c := by simp
  have haU2 : a ∉ (((U.erase a).erase (σ a)).erase c).erase (σ c) := by simp
  have hcU2 : c ∉ (((U.erase a).erase (σ a)).erase c).erase (σ c) := by simp
  have hU2ne : ∀ i ∈ (((U.erase a).erase (σ a)).erase c).erase (σ c), i ≠ σ a ∧ i ≠ σ c :=
    fun i hi => by
      simp only [Finset.mem_erase] at hi
      exact ⟨hi.2.2.1, hi.1⟩
  have hσU2 : ∀ i ∈ (((U.erase a).erase (σ a)).erase c).erase (σ c),
      σ i ∈ (((U.erase a).erase (σ a)).erase c).erase (σ c) := fun i hi => (hσ2 i hi).1
  have hset : ((((U.erase a).erase c).erase (σ a)).erase (σ c)) =
      (((U.erase a).erase (σ a)).erase c).erase (σ c) := by
    ext i; simp only [Finset.mem_erase]; tauto
  have hsa' : σ a ∈ (U.erase a).erase c := Finset.mem_erase.2 ⟨hpc, Finset.mem_erase.2 ⟨hpa, (hσ a ha).1⟩⟩
  have hFm : Measurable (fun y => edgeProd U σ O y * edgeProd U τ (fun _ => k) y) :=
    (measurable_edgeProd U σ hO).mul (measurable_edgeProd U τ hkk)
  have hGm : Measurable (fun z => edgeProd ((((U.erase a).erase (σ a)).erase c).erase (σ c)) σ O z *
      edgeProd ((U.erase a).erase c) τ (fun _ => k) z) :=
    (measurable_edgeProd _ σ hO).mul (measurable_edgeProd _ τ hkk)
  have hGa : ∀ y x, edgeProd ((((U.erase a).erase (σ a)).erase c).erase (σ c)) σ O (update y a x) *
      edgeProd ((U.erase a).erase c) τ (fun _ => k) (update y a x) =
      edgeProd ((((U.erase a).erase (σ a)).erase c).erase (σ c)) σ O y *
      edgeProd ((U.erase a).erase c) τ (fun _ => k) y := fun y x => by
    rw [edgeProd_update hσU2 haU2, edgeProd_update hτU' haU']
  have hGc : ∀ y x, edgeProd ((((U.erase a).erase (σ a)).erase c).erase (σ c)) σ O (update y c x) *
      edgeProd ((U.erase a).erase c) τ (fun _ => k) (update y c x) =
      edgeProd ((((U.erase a).erase (σ a)).erase c).erase (σ c)) σ O y *
      edgeProd ((U.erase a).erase c) τ (fun _ => k) y := fun y x => by
    rw [edgeProd_update hσU2 hcU2, edgeProd_update hτU' hcU']
  have hpt : ∀ z : ι → α,
      (fun y => edgeProd U σ O y * edgeProd U τ (fun _ => k) y) z =
      (fun z => edgeProd ((((U.erase a).erase (σ a)).erase c).erase (σ c)) σ O z *
        edgeProd ((U.erase a).erase c) τ (fun _ => k) z) z *
        (O (σ a) (z (σ a)) (z a) * (k (z a) (z c) * O c (z c) (z (σ c)))) := by
    intro z
    dsimp only
    have hz1 : edgeProd U σ O z = O a (z a) (z (σ a)) *
        (O c (z c) (z (σ c)) * edgeProd ((((U.erase a).erase (σ a)).erase c).erase (σ c)) σ O z) := by
      rw [edgeProd_split_any hσ hcons ha z, edgeProd_split_any hσ1 hcons1 hc1 z]
    have hz2 : edgeProd U τ (fun _ => k) z = k (z a) (z c) * edgeProd ((U.erase a).erase c) τ (fun _ => k) z := by
      rw [edgeProd_split hτ ha (by rw [hτa]; exact hac) (fun _ => k) z, hτa]
    have hO' : O a (z a) (z (σ a)) = O (σ a) (z (σ a)) (z a) := (hcons a ha _ _).symm
    rw [hz1, hz2, hO']
    ring
  have hin : (∫⋯∫⁻_{a, c}, (fun y => edgeProd U σ O y * edgeProd U τ (fun _ => k) y) ∂fun _ => P) =
      fun z => (edgeProd ((((U.erase a).erase (σ a)).erase c).erase (σ c)) σ O z *
        edgeProd ((U.erase a).erase c) τ (fun _ => k) z) * mergeK P k O σ a c (z (σ a)) (z (σ c)) := by
    funext z
    exact lmarginal_merge' P hac.ne hpa hpc hqa hqc hGm hGa hGc (hO (σ a)) hk (hO c) hpt z
  have hR2 : ∀ z : ι → α, edgeProd ((U.erase a).erase c) (update (update τ a a) c c) (fun _ => k) z =
      edgeProd ((U.erase a).erase c) τ (fun _ => k) z :=
    fun z => edgeProd_congr (fun i hi => hτU'' i hi) (fun _ _ => rfl) z
  have hR1 : ∀ z : ι → α, edgeProd ((U.erase a).erase c) (mergeσ σ a c) (mergeO P k O σ a c) z =
      mergeK P k O σ a c (z (σ a)) (z (σ c)) *
        edgeProd ((((U.erase a).erase (σ a)).erase c).erase (σ c)) σ O z := by
    intro z
    have hcong : edgeProd ((((U.erase a).erase (σ a)).erase c).erase (σ c)) (mergeσ σ a c)
        (mergeO P k O σ a c) z = edgeProd ((((U.erase a).erase (σ a)).erase c).erase (σ c)) σ O z :=
      edgeProd_congr (fun i hi => mergeσ_ne (hU2ne i hi).1 (hU2ne i hi).2)
        (fun i hi => mergeO_ne P k O σ (hU2ne i hi).1 (hU2ne i hi).2) z
    rw [edgeProd_split_any (mergeσ_match hσ ha hc hca hcσ) (mergeO_cons P (k := k) hσ hcons ha hc hca hcσ)
      hsa' z, mergeσ_σa hpq, mergeO_σa P k O σ a c hpq]
    have hset2 : ((((U.erase a).erase c).erase (σ a)).erase (σ c)) =
        (((U.erase a).erase (σ a)).erase c).erase (σ c) := hset
    rw [hset2, hcong]
  unfold pairInt
  rw [lmarginal_split_pair P ha hc hac.ne _ hFm, hin]
  have hfun : (fun z => (edgeProd ((((U.erase a).erase (σ a)).erase c).erase (σ c)) σ O z *
        edgeProd ((U.erase a).erase c) τ (fun _ => k) z) * mergeK P k O σ a c (z (σ a)) (z (σ c))) =
      (fun y => edgeProd ((U.erase a).erase c) (mergeσ σ a c) (mergeO P k O σ a c) y *
        edgeProd ((U.erase a).erase c) (update (update τ a a) c c) (fun _ => k) y) := by
    funext z
    rw [hR1 z, hR2 z]
    ring
  rw [hfun]

end MergeState

end KineticRiesz.Impl.LaneL.Round
end
end
