module
public import KineticRiesz.Impl.LaneA.GlobalStep
public import KineticRiesz.Impl.LaneA.GlobalFlow
public import KineticRiesz.Impl.LaneI.X7gGP6u
public import KineticRiesz.Impl.LaneD.X7gCut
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

variable {c r : ℝ}

variable {μ₀ : Measure (Z d)} {A P : ℝ}

open KineticRiesz.Impl.LaneE.SingIBP
open KineticRiesz.Impl.LaneD.X7g

variable {q : ℝ}

variable {u Δ W : ℝ}
open KineticRiesz.Impl.LaneK.X7gGP4c
open KineticRiesz.Impl.LaneI.X7gGP5b
open KineticRiesz.Impl.LaneI.X7gGP5d


variable {G₀ : Set (Z d)} {v : E d} {z₀ : Z d}
/- Stopping iteration, following the X7gGP5/6u scalar proof but using
   the unrestricted weighted proof of the per-step estimate above. -/
theorem weighted_stop (s c : ℝ) (μ₀ : Measure (Z d)) (M C : ℝ)
    (hs : 0 < s) (hd : s+1 < (d:ℝ)) (hneg : c < 0 → s < 2)
    (hr : s ≤ 3 * ((d:ℝ)-1) / ((d:ℝ)+2)) :
    ∃ L₀ K : ℝ, 0 < L₀ ∧ 1 ≤ K ∧ ∀ b Φ, FlowData s c b μ₀ Φ M C →
    ∀ (a b' : ℝ), 0 ≤ a → a ≤ b' → b' ≤ b → b' - a ≤ L₀ →
    ∀ (p : ℝ), (∀ z, ∀ u ∈ Icc (0 : ℝ) a, ‖(Φ u z).2 - z.2‖ ≤ p) →
    ∀ z, ∀ u ∈ Icc (0 : ℝ) b', ‖(Φ u z).2 - z.2‖ ≤ K * (1 + p) - 1 := by
  have hd1 : 0 < (d:ℝ)-1 := by linarith
  have hσ0 : 0 < s / ((d : ℝ) - 1) := div_pos hs hd1
  have hσ1 : s / ((d : ℝ) - 1) < 1 := by rw [div_lt_one hd1]; linarith
  obtain ⟨C₁,hC₁,hstep⟩ := step_constant s c μ₀ M C hs hd hneg hr
  set σ : ℝ := s / ((d : ℝ) - 1) with hσ
  set y : ℝ := 1 / (2 * (C₁ + 1)) with hy
  have hy0 : 0 < y := by positivity
  set L₀ : ℝ := min 1 (y ^ (1 / σ)) with hL₀
  have hL₀pos : 0 < L₀ := lt_min one_pos (Real.rpow_pos_of_pos hy0 _)
  have hL₀1 : L₀ ≤ 1 := min_le_left _ _
  have hCL : C₁ * L₀ ^ σ ≤ 1 / 2 := by
    have h1 : L₀ ^ σ ≤ (y ^ (1 / σ)) ^ σ :=
      Real.rpow_le_rpow hL₀pos.le (min_le_right _ _) hσ0.le
    have h2 : (y ^ (1 / σ)) ^ σ = y := by
      rw [← Real.rpow_mul hy0.le, one_div_mul_cancel hσ0.ne', Real.rpow_one]
    rw [h2] at h1
    have h3 : C₁ * L₀ ^ σ ≤ C₁ * y := mul_le_mul_of_nonneg_left h1 hC₁
    have h4 : C₁ * y ≤ 1 / 2 := by
      rw [hy, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  refine ⟨L₀, 4 + 2 * C₁, hL₀pos, by linarith, ?_⟩
  intro b Φ hΦ a b' ha hab hb'b hL p hp z u hu
  have hp0 : 0 ≤ p := (norm_nonneg _).trans (hp z a ⟨ha, le_rfl⟩)
  have hKp : p ≤ (4 + 2 * C₁) * (1 + p) - 1 := by nlinarith
  by_cases hua : u ≤ a
  · exact (hp z u ⟨hu.1, hua⟩).trans hKp
  · have hua' : a ≤ u := (not_le.1 hua).le
    obtain ⟨G, _, hG⟩ := hΦ.vlip
    have hsub : Icc a b' ⊆ Icc (0 : ℝ) b := Icc_subset_Icc ha hb'b
    have hmain := stopping_envelope (fun u z => (Φ u z).2) (fun z : Phase d => z.2)
      (a := a) (b' := b') (G := G) (σ := σ) (C₁ := C₁) (L := L₀) (p := p) hab
      (fun z u hu u' hu' => hG z u (hsub hu) u' (hsub hu')) hσ0 hσ1 hC₁ hL hCL
      (fun a₁ Δ A ha₁ hΔ hend hA2 hstop henv w => hstep b Φ hΦ a₁ Δ A
        hΔ hA2 (Icc_subset_Icc (ha.trans ha₁) (hend.trans hb'b)) hstop henv w)
      (fun z => hp z a ⟨ha, le_rfl⟩)
    have h := hmain u ⟨hua', hu.2⟩ z
    refine h.trans ?_
    nlinarith [mul_nonneg hC₁ (sub_nonneg.2 hL₀1)]

theorem positive_velocity [NeZero d] (hd : 2 ≤ d) (hs : 0 < s) (he : EqRange d s)
    (c : ℝ) (hneg : c < 0 → s < 2) (hr : s ≤ 3 * ((d:ℝ)-1) / ((d:ℝ)+2))
    (hw : IsAdmissibleWeight w) (hl : IsLengthAdmissible w f₀) (T : ℝ) :
    VelocityIncrement T (kScale s c) w f₀ := by
  obtain ⟨M,C,hflow⟩ := weighted_flow hd hs.le he c hw hl
  have hsd : s + 1 < (d:ℝ) := by linarith [ForceC1.one_add_lt_of_eqRange he]
  obtain ⟨L₀,K,hL0,hK,hG⟩ := weighted_stop s c (density f₀) M C hs hsd hneg hr
  set n : ℕ := ⌈T / L₀⌉₊ with hn
  refine ⟨K ^ n,one_le_pow₀ hK,?_⟩
  intro b hbT f Φ hsol t ht z
  have hb := ht.1.trans ht.2
  have hΦ := hflow b f Φ hsol
  have key : ∀ m : ℕ, ∀ z, ∀ u ∈ Icc (0 : ℝ) (min ((m : ℝ) * L₀) b), ‖(Φ u z).2 - z.2‖ ≤ K ^ m - 1 := by
    intro m
    induction m with
    | zero =>
      intro z u hu
      have hu0 : u = 0 := by
        have h1 : min (((0 : ℕ) : ℝ) * L₀) b ≤ 0 := by simp
        exact le_antisymm (hu.2.trans h1) hu.1
      rw [hu0, hΦ.init z]
      simp
    | succ m ih =>
      intro z u hu
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have ha : 0 ≤ min ((m : ℝ) * L₀) b := le_min (mul_nonneg hm0 hL0.le) hb
      have hab : min ((m : ℝ) * L₀) b ≤ min (((m + 1 : ℕ) : ℝ) * L₀) b :=
        min_le_min (by push_cast; nlinarith) le_rfl
      have hbb : min (((m + 1 : ℕ) : ℝ) * L₀) b ≤ b := min_le_right _ _
      have hL : min (((m + 1 : ℕ) : ℝ) * L₀) b - min ((m : ℝ) * L₀) b ≤ L₀ := by
        have : min (((m + 1 : ℕ) : ℝ) * L₀) b ≤ min ((m : ℝ) * L₀) b + L₀ := by
          rcases le_total ((m : ℝ) * L₀) b with h | h
          · rw [min_eq_left h]
            exact (min_le_left _ _).trans (by push_cast; linarith)
          · rw [min_eq_right h]
            exact (min_le_right _ _).trans (by linarith)
        linarith
      have h := hG b Φ hΦ _ _ ha hab hbb hL (K ^ m - 1) ih z u hu
      calc ‖(Φ u z).2 - z.2‖ ≤ K * (1 + (K ^ m - 1)) - 1 := h
        _ = K ^ (m + 1) - 1 := by ring
  have hnL : T ≤ (n : ℝ) * L₀ := by
    have := Nat.le_ceil (T / L₀)
    rwa [div_le_iff₀ hL0] at this
  have hmin : min ((n : ℝ) * L₀) b = b := min_eq_right (hbT.trans hnL)
  exact key n z t (by rw [hmin]; exact ht)

end KineticRiesz.Impl.LaneA.WeakEnvelope
