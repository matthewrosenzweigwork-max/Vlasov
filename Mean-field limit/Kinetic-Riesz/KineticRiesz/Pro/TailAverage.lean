module

public import KineticRiesz.Impl.LaneN.Packet.FieldComponentIdentity
public import KineticRiesz.Impl.LaneP.AveragingEstimate
public import Mathlib.Data.List.OfFn

/-!
# Averaging one component of either top derivative (packet, lines 7528–7577)

The extra field direction and the derivative directions together have
length m+k. We put the first m on the density and the remaining k on the
potential. The support and both norms of the differentiated density are
controlled by the original radius and the order m bound. In particular,
the final constant precedes both the density bound and the scale.
-/

set_option autoImplicit false
public section
namespace KineticRiesz.Pro.Packet

open Set MeasureTheory Filter Metric KineticRiesz
open KineticRiesz.Impl.LaneN.Packet KineticRiesz.Impl.LaneN.Packet.FieldComponentIdentity
open KineticRiesz.Impl.LaneP.ConvDeriv KineticRiesz.Impl.LaneP.AveragingEstimate
open KineticRiesz.Impl.LaneD.SpatialDecay
open scoped ContDiff

variable {d m k j : ℕ} {s σ R : ℝ}

theorem packet_list_of_length {n : ℕ} (L : List (Fin d)) (h : L.length = n) :
    ∃ u : Fin n → Fin d, List.ofFn u = L := by
  subst n
  exact ⟨L.get, List.ofFn_get L⟩

theorem packet_component_split (h : j + 1 = m + k) (c : Fin d) (cs : Fin j → Fin d) :
    ∃ β : Fin m → Fin d, ∃ i : Fin k → Fin d,
      (List.ofFn β ++ List.ofFn i).Perm (c :: List.ofFn cs) := by
  let L := c :: List.ofFn cs
  have hlen : L.length = m + k := by simpa [L] using h
  obtain ⟨β, hβ⟩ := packet_list_of_length (n := m) (L.take m)
    (by rw [List.length_take, hlen, min_eq_left (by omega)])
  obtain ⟨i, hi⟩ := packet_list_of_length (n := k) (L.drop m)
    (by rw [List.length_drop, hlen]; omega)
  refine ⟨β, i, ?_⟩
  rw [hβ, hi, List.take_append_drop]

theorem packet_component_bounds {ρ : Pos d → ℝ} {N : ℝ} (hρ : CkB m N ρ)
    (hR : tsupport ρ ⊆ closedBall 0 R) (β : Fin m → Fin d) :
    (∀ x, |pdList (List.ofFn β) ρ x| ≤ N) ∧
    (∫ y, |pdList (List.ofFn β) ρ y|) ≤ N * volume.real (closedBall (0 : Pos d) R) ∧
    Function.support (pdList (List.ofFn β) ρ) ⊆ closedBall 0 R := by
  have hb (x : Pos d) : |pdList (List.ofFn β) ρ x| ≤ N := by
    rw [pdList_ofFn_eq m β ρ hρ.1, ← Real.norm_eq_abs]
    refine ((iteratedFDeriv ℝ m ρ x).le_opNorm _).trans ?_
    simpa [eV] using hρ.2 m le_rfl x
  have hs : Function.support (pdList (List.ofFn β) ρ) ⊆ closedBall 0 R := by
    intro x hx
    apply hR
    apply support_iteratedFDeriv_subset (𝕜 := ℝ) m
    rw [Function.mem_support, pdList_ofFn_eq m β ρ hρ.1] at hx
    rw [Function.mem_support]
    intro he
    simp [he] at hx
  refine ⟨hb, ?_, hs⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := closedBall (0 : Pos d) R) (fun y hy => by
      rw [Function.notMem_support.mp (fun h => hy (hs h)), abs_zero])]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top
    (fun y _ => by simpa only [Real.norm_eq_abs, abs_abs] using hb y)

theorem packet_field_average (hs : 0 < s) (hsd : s < d) (hσ : 0 < σ)
    (hσs : s + 2 - d ≤ σ) (R : ℝ) (hk : k = 1 ∨ k = 2)
    (R₀ : ℝ) (hR₀ : 0 ≤ R₀) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ (N : ℝ) (m j : ℕ), j + 1 = m + k →
    ∀ q : Phase d → ℝ, ContDiff ℝ ∞ q →
    (∀ a b : ℕ, ∃ D : ℝ, ∀ z : Phase d, ‖z‖ ^ b * ‖iteratedFDeriv ℝ a q z‖ ≤ D) →
    CkB m N (spatialDensity q) → tsupport (spatialDensity q) ⊆ closedBall 0 R →
    ∀ (Z : Pos d → Pos d) (B : Pos d → Pos d →L[ℝ] Pos d),
      ContDiff ℝ ((k : WithTop ℕ∞) + 1) Z →
      (∀ x, (fderiv ℝ Z x).comp (B x) = 1) → (∀ x, (B x).comp (fderiv ℝ Z x) = 1) →
      ∀ A : Pos d → ℝ, CkB k K A → (∀ ξ : Pos d, R₀ < ‖ξ‖ → A ξ = 0) →
      (∀ l i : Fin d, CkB k (K / r) (Bent B l i)) →
      ∀ (c : Fin d) (cs : Fin j → Fin d), Integrable (fun ξ => A ξ *
        inner ℝ (eV c) (iteratedFDeriv ℝ j (rieszFieldSmooth s q) (Z ξ) (fun p => eV (cs p)))) ∧
        |∫ ξ, A ξ * inner ℝ (eV c)
          (iteratedFDeriv ℝ j (rieszFieldSmooth s q) (Z ξ) (fun p => eV (cs p)))| ≤
          C * N * r ^ (-σ) := by
  obtain ⟨D,hD,havg⟩ := averaging_estimate hs hsd hσ hσs R hk R₀ hR₀
  let V := volume.real (closedBall (0 : Pos d) R)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨D * (1 + K) ^ (k + 1) * (V + 1), by positivity, ?_⟩
  intro r hr hr1 N m j hj q hq hdec hρ hR Z B hZ hB1 hB2 A hA hAs hBk c cs
  obtain ⟨β,i,hsplit⟩ := packet_component_split hj c cs
  obtain ⟨hb,hb1,hbs⟩ := packet_component_bounds hρ hR β
  have hρs : ContDiff ℝ ∞ (spatialDensity q) := by
    have hU := decayAll_spatialDensity (ι := Unit) (φ := fun _ => q) (fun _ => hq)
      (fun a b => by
        obtain ⟨L, hL⟩ := hdec a b
        exact ⟨L, fun _ z => hL z⟩) (d + 2)
    exact (hU.single ()).1
  have hbk : ContDiff ℝ k (pdList (List.ofFn β) (spatialDensity q)) :=
    (fci_contDiff_pdList hρs _).of_le (by exact_mod_cast le_top)
  obtain ⟨hint,hbd⟩ := havg r hr hr1 K N (N * V) _ hbk hb hb1 hbs
    Z B hZ hB1 hB2 A hA hAs hBk i
  have e := fun x => field_component_identity (Or.inl ⟨hs, hsd⟩) hq hdec j x c cs β i hsplit
  simp only [e, mul_neg, integral_neg, abs_neg]
  refine ⟨hint.neg, hbd.trans ?_⟩
  exact le_of_eq (by ring)

#print axioms packet_field_average
end KineticRiesz.Pro.Packet
end
