module
public import KineticRiesz.Impl.LaneA.WeakRestart
public import KineticRiesz.Impl.LaneA.WeakLengthDeriv
public import KineticRiesz.Impl.LaneA.WeakTimeRoll
public import KineticRiesz.Impl.LaneA.WeakControl
public import KineticRiesz.Impl.LaneA.LemEstPicFlow
public import KineticRiesz.LaneE.FlowC1
public import KineticRiesz.Impl.LaneA.LemEstPicClass
public import KineticRiesz.Impl.LaneA.LemEstPicFix
public import KineticRiesz.Impl.LaneA.CharFlow
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import KineticRiesz.Impl.LaneA.KernelGradBound
public import KineticRiesz.Impl.LaneA.WeightedConsequencesTypes
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ENNReal ContDiff
namespace KineticRiesz.Impl.LaneA.WeakEnvelope
open KineticRiesz.Impl.LaneA.Attractive
variable {d : ℕ} {T : ℝ}

variable {μ ν : ℝ → ProbabilityMeasure (Z d)} {G F : ℝ → E d → E d}
variable {t L : ℝ}

open KineticRiesz.LaneA
open scoped NNReal

variable {s CK : ℝ} {K : E d → E d} {w f₀ : Z d → ℝ}
variable {f : ℝ → Z d → ℝ} {Φ : ℝ → Z d → Z d}

variable {R : ℝ} {e : Z d → Z d}

variable {S : ℝ} {b a₁ : ℝ → ℝ}


open LemEstPicClass
variable {B M : ℝ}


open KineticRiesz.LaneE
variable {Y Y' : ℝ → ℝ → Z d → Z d}

variable {C D J : ℝ} {g : Z d → ℝ}
open KineticRiesz.Impl.LaneA.ForceC1

variable {H : ℝ}

variable {N : ℝ}

theorem glue_deriv {a b c : ℝ → Z d} (hs : 0 ≤ S) (ht : 0 ≤ T)
    (ha : ∀ u ∈ Icc 0 S,HasDerivWithinAt a (c u) (Icc 0 S) u)
    (hb : ∀ u ∈ Icc S (S+T),HasDerivWithinAt b (c u) (Icc S (S+T)) u)
    (hab : a S = b S) (hu : t ∈ Icc 0 (S+T)) :
    HasDerivWithinAt (fun u => if u ≤ S then a u else b u) (c t) (Icc 0 (S+T)) t := by
  have hl : ∀ u ∈ Icc 0 S,HasDerivWithinAt (fun r => if r ≤ S then a r else b r) (c u)
      (Icc 0 S) u := by
    intro u hur
    exact (ha u hur).congr_of_mem (fun r h => ite_eq_left h.2) hur
  have hr : ∀ u ∈ Icc S (S+T),HasDerivWithinAt (fun r => if r ≤ S then a r else b r) (c u)
      (Icc S (S+T)) u := by
    intro u hur
    apply (hb u hur).congr_of_mem _ hur
    intro r h
    split_ifs with hh
    · rwa [le_antisymm hh h.1]
    · rfl
  rcases lt_trichotomy t S with h|rfl|h
  · apply (hl t ⟨hu.1,h.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with u hu hu'
    exact ⟨hu.1,le_of_lt hu'⟩
  · have h := (hl t ⟨hs,le_rfl⟩).union (hr t ⟨le_rfl,by linarith⟩)
    rwa [Icc_union_Icc_eq_Icc hs (by linarith : t ≤ t+T)] at h
  · apply (hr t ⟨h.le,hu.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with u hu hu'
    exact ⟨le_of_lt hu',hu.2⟩

theorem glue (hw : IsAdmissibleWeight w) (hs : 0 ≤ S) (ht : 0 ≤ T)
    (hf : IsWeightedCharSol K w f₀ S f Φ)
    {u : ℝ → Z d → ℝ} {Ψ : ℝ → Z d → Z d}
    (hu : IsWeightedCharSol K (shearWeight w S) (f S) T u Ψ) (hu0 : u 0 = f S) :
    ∃ f' Φ', IsWeightedCharSol K w f₀ (S+T) f' Φ' := by
  let f' := fun t => if t ≤ S then f t else u (t-S)
  let Φ' := fun t => if t ≤ S then Φ t else Ψ (t-S) ∘ Φ S
  have hS := right_mem_Icc.mpr hs
  have hleft : ∀ t, t ≤ S → f' t = f t ∧ Φ' t = Φ t := fun t h =>
    ⟨ite_eq_left h,ite_eq_left h⟩
  have hright : ∀ t,S ≤ t → f' t = u (t-S) ∧ Φ' t = Ψ (t-S) ∘ Φ S := by
    intro t h
    rcases h.eq_or_lt with rfl|h
    · simp only [f',Φ', ite_eq_left le_rfl, sub_self,hu0,true_and]
      exact funext fun z => (hu.flow_zero (Φ S z)).symm
    · exact ⟨ite_eq_right (not_le.mpr h),ite_eq_right (not_le.mpr h)⟩
  have hsub : MapsTo (fun t => t-S) (Icc S (S+T)) (Icc 0 T) := fun t h =>
    ⟨sub_nonneg.mpr h.1, by dsimp; linarith [h.2]⟩
  have hcases : ∀ (P : ℝ → (Z d → ℝ) → (Z d → Z d) → Prop),
      (∀ t ∈ Icc 0 S,P t (f t) (Φ t)) →
      (∀ t ∈ Icc S (S+T),P t (u (t-S)) (Ψ (t-S) ∘ Φ S)) →
      ∀ t ∈ Icc 0 (S+T), P t (f' t) (Φ' t) := by
    intro P ha hb t h
    rcases le_total t S with hl|hr
    · rw [(hleft t hl).1,(hleft t hl).2]; exact ha t ⟨h.1,hl⟩
    · rw [(hright t hr).1,(hright t hr).2]; exact hb t ⟨hr,h.2⟩
  refine ⟨f',Φ',⟨?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact hcases (fun _ F _ => ∀ x, Integrable (fun p : Phase d => F p • K (x - p.1)))
      hf.force_integrable (fun t h => hu.force_integrable _ (hsub h))
  · intro z; rw [(hleft 0 hs).2]; exact hf.flow_zero z
  · exact hcases (fun _ _ P => Continuous P) hf.flow_continuous (fun t h =>
      (hu.flow_continuous _ (hsub h)).comp (hf.flow_continuous _ hS))
  · intro z t h
    let c := fun t => ((Φ' t z).2,vlasovForce K (f' t) (Φ' t z).1)
    change HasDerivWithinAt (fun t => Φ' t z) (c t) (Icc 0 (S+T)) t
    have hh := glue_deriv (t:=t) (a:=fun t => Φ t z) (b:=fun t => Ψ (t-S) (Φ S z)) (c:=c) hs ht
    have H := hh (by
      intro r hr
      simp only [c,(hleft r hr.2).1,(hleft r hr.2).2]
      exact hf.flow_ode z r hr) (by
      intro r hr
      have hq := (hu.flow_ode (Φ S z) _ (hsub hr)).scomp r
        (((hasDerivAt_id' r).sub_const S).hasDerivWithinAt) hsub
      simp only [c,(hright r hr.1).1,(hright r hr.1).2,Function.comp_apply]
      simpa only [Function.comp_def,one_smul] using hq) (by simp only [sub_self,hu.flow_zero]) h
    apply H.congr_of_mem _ h
    intro r _
    simp only [Φ',ite_apply,Function.comp_apply]
  · exact hcases (fun _ F _ => ∀ z,0 ≤ F z) hf.nonneg (fun t h => hu.nonneg _ (hsub h))
  · apply hcases (fun _ F P => (density f₀).map P = density F) hf.pushforward
    intro t h
    rw [← Measure.map_map (hu.flow_continuous _ (hsub h)).measurable
      (hf.flow_continuous _ hS).measurable]
    have hp : (density f₀).map (Φ S) = density (f S) := hf.pushforward _ hS
    rw [hp];exact hu.pushforward _ (hsub h)
  · exact hcases (fun _ F _ => ContDiff ℝ 1 F ∧ LocallyLipschitz (fderiv ℝ F)) hf.regular
      (fun t h => hu.regular _ (hsub h))
  · obtain ⟨C,hc⟩ := hf.weighted
    obtain ⟨D,hd⟩ := hu.weighted
    refine ⟨max C D,?_⟩
    intro r hr
    rcases le_total r S with h|h
    · rw [(hleft r h).1]
      obtain ⟨h1,h2,h3⟩ := hc r ⟨hr.1,h⟩
      have hp := fun z => mul_le_mul_of_nonneg_right (le_max_left C D)
        (show 0 ≤ shearWeight w r z from (hw.1 _).le)
      exact ⟨fun z => (h1 z).trans (hp z),fun z => (h2 z).trans (hp z),
        h3.mono fun z h => h.trans (hp z)⟩
    rw [(hright r h).1]
    have hd' := hd _ (hsub (show r ∈ Icc S (S+T) from ⟨h,hr.2⟩))
    have eq : shearWeight (shearWeight w S) (r-S) = shearWeight w r := by
      funext z
      have h := shear_free S (r-S) w z
      rw [show S+(r-S) = r by ring] at h
      exact h
    dsimp only at hd'
    rw [eq] at hd'
    have hp := fun z => mul_le_mul_of_nonneg_right (le_max_right C D)
      (show 0 ≤ shearWeight w r z from (hw.1 _).le)
    exact ⟨fun z => (hd'.1 z).trans (hp z),fun z => (hd'.2.1 z).trans (hp z),
      hd'.2.2.mono fun z h => h.trans (hp z)⟩

end KineticRiesz.Impl.LaneA.WeakEnvelope
