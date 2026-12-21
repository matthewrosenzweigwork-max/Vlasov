module
public import KineticRiesz.Impl.LaneA.WeakLow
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

theorem controlled_continuation : Continuation := by
  intro d hd s _hs0 he K hr CK hk w f₀ hw hl T hc
  obtain ⟨C,hC,⟨D,hD,hseed⟩,hcap⟩ := controlled_seed hd hr hk he hw hl T.2 hc
  obtain ⟨τ,hτ,_,hstep⟩ := uniform_step hd hr hk he hw hC T
  have hf₀ : IsFiniteMeasure (density f₀) := isFiniteMeasure_withDensity_ofReal hl.1.2.1.2
  obtain ⟨f,Φ,hfirst,_⟩ := hstep 0 (left_mem_Icc.mpr T.2) D hD f₀ hseed hf₀
  have hw0 : shearWeight w 0 = w := by
    funext z
    simp only [shearWeight,zero_smul,sub_zero,Prod.mk.eta]
  rw [hw0] at hfirst
  by_contra hn
  have leT (b : ℝ) (hb : 0 ≤ b) (u Ψ) (hu : IsWeightedCharSol K w f₀ b u Ψ) :
      b ≤ T := le_of_not_gt fun h => hn ⟨⟨b,hb⟩,h,u,Ψ,hu⟩
  have step (n : ℕ) : ∃ g Y, IsWeightedCharSol K w f₀ (((n:ℝ)+1)*τ) g Y := by
    induction n with
    | zero => simpa only [Nat.cast_zero,zero_add,one_mul] using
        (show ∃ g Y,IsWeightedCharSol K w f₀ τ g Y from ⟨f,Φ,hfirst⟩)
    | succ n ih =>
      obtain ⟨u,Ψ,hu⟩ := ih
      have hs : 0 ≤ ((n:ℝ)+1)*τ := by positivity
      obtain ⟨hfin,R,hR,h₀⟩ := hcap _ ⟨hs,leT _ hs u Ψ hu⟩ _ _ hu
      obtain ⟨v,V,hv,hv₀⟩ := hstep _ ⟨hs,leT _ hs u Ψ hu⟩ R hR _ h₀ hfin
      rw [Nat.cast_succ,add_mul ((n:ℝ)+1) 1 τ,one_mul]
      exact glue hw hs hτ.le hu hv hv₀
  obtain ⟨n,hn'⟩ := exists_nat_gt ((T:ℝ)/τ)
  obtain ⟨g,Y,hg⟩ := step n
  have hb := leT _ (by positivity) g Y hg
  linarith [(div_lt_iff₀ hτ).mp hn']

theorem cor_weak : Consequences.cor_weak_type :=
  weak_of_continuation controlled_continuation

theorem cor_weak_L2 : Consequences.cor_weak_L2_type :=
  Consequences.weak_L2_of_weak cor_weak

theorem consequences_of_main (hm : Consequences.Main233) : Consequences.cor_weak_conclusions_type :=
  Consequences.weak_conclusions_of_weak hm cor_weak

end KineticRiesz.Impl.LaneA.WeakEnvelope
