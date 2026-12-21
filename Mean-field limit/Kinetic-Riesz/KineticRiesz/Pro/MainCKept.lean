module
public import KineticRiesz.Pro.MainCDecaySum
public import KineticRiesz.Pro.MainCScale

set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}


open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz.Impl.LaneC.ShiftsAux

theorem radius_exists (i : ℕ) {N : ℕ} (hN : 2 ≤ N) (c : ℝ) :
    ∃ j : ℕ, i ≤ j ∧ (2:ℝ)^(-(j:ℝ)) < (N:ℝ)^(-c) := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨j,hj⟩ := exists_dyadic_lt (Real.rpow_pos_of_pos hN0 (-c))
  exact ⟨max i j,le_max_left _ _,hj _ (le_max_right _ _)⟩

noncomputable def endpoint (i N₀ N : ℕ) (c : ℝ) : ℕ :=
  if h : max 2 N₀ ≤ N then Nat.find (radius_exists i ((le_max_left _ _).trans h) c) else i

noncomputable def kept (i N₀ N : ℕ) (c : ℝ) : Finset ℕ := Finset.Ico i (endpoint i N₀ N c)

theorem endpoint_ge (i N₀ N : ℕ) (c : ℝ) : i ≤ endpoint i N₀ N c := by
  unfold endpoint
  split
  next h => exact (Nat.find_spec (radius_exists i ((le_max_left _ _).trans h) c)).1
  · exact le_rfl

theorem endpoint_tail (i N₀ : ℕ) (c : ℝ) :
    ∀ᶠ N in atTop, (2:ℝ)^(-((endpoint i N₀ N c):ℝ)) ≤ (N:ℝ)^(-c) := by
  filter_upwards [eventually_ge_atTop (max 2 N₀)] with N hN
  rw [endpoint,dite_eq_left hN]
  exact (Nat.find_spec (radius_exists i ((le_max_left _ _).trans hN) c)).2.le

theorem mem_kept {i N₀ n : ℕ} {c : ℝ} : n ∈ kept i N₀ N c ↔
    2 ≤ N ∧ N₀ ≤ N ∧ i ≤ n ∧ (N:ℝ)^(-c) ≤ (2:ℝ)^(-(n:ℝ)) := by
  rw [kept,Finset.mem_Ico,endpoint]
  split
  next h =>
    obtain ⟨hN,hN₀⟩ := max_le_iff.mp h
    constructor
    · rintro ⟨hi,hlt⟩
      refine ⟨hN,hN₀,hi,le_of_not_gt fun he => ?_⟩
      exact Nat.find_min _ hlt ⟨hi,he⟩
    · rintro ⟨_,_,hi,hc⟩
      refine ⟨hi,lt_of_not_ge fun hle => ?_⟩
      exact not_lt_of_ge hc (((dyadic_le_iff _ _).2 hle).trans_lt (Nat.find_spec (radius_exists i hN c)).2)
  next h =>
    constructor
    · rintro ⟨hi,hlt⟩
      exact (not_lt_of_ge hi hlt).elim
    · rintro ⟨hN,hN₀,_⟩
      exact (h (max_le hN hN₀)).elim

theorem kept_mono {i N₀ : ℕ} {c₀ c₁ : ℝ} (hc : c₀ ≤ c₁) :
    kept i N₀ N c₀ ⊆ kept i N₀ N c₁ := by
  intro n hn
  obtain ⟨hN,hN₀,hi,h⟩ := mem_kept.mp hn
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  exact mem_kept.mpr ⟨hN,hN₀,hi,(Real.rpow_le_rpow_of_exponent_le hN1 (neg_le_neg hc)).trans h⟩

#print axioms mem_kept
end KineticRiesz.Pro.MainC
