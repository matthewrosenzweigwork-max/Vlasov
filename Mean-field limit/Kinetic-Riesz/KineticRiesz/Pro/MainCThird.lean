module
public import KineticRiesz.Pro.MainCLift

/-! Exact separation of partner and third-particle forces. The inner
sum runs over the labels distinct from both members of the ordered pair. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneE.Criterion

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {T : ℝ≥0}
    {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

open KineticRiesz.Impl.LaneB.LemStats
variable {N : ℕ}

noncomputable def kick (K : Pos d → Pos d) (g : Phase d → ℝ) (x y : Phase d) : Phase d :=
  (0,K (x.1-y.1) - vlasovForce K g x.1)

theorem kick_sum (K : Pos d → Pos d) (f : Phase d → ℝ) (hN : 2 ≤ N)
    (Z : Config d N) (i : Fin N) :
    (newtonField K Z - meanField K f Z) i =
      ((N:ℝ)-1)⁻¹ • ∑ j ∈ Finset.univ.erase i, kick K f (Z i) (Z j) := by
  have h1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have h0 : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr h1.ne'
  have e : (newtonField K Z - meanField K f Z) i = ((N : ℝ) - 1)⁻¹ •
      ∑ j ∈ Finset.univ.erase i, ((0 : Pos d), K ((Z i).1 - (Z j).1) -
        vlasovForce K f (Z i).1) := by
    ext1
    · simp [newtonField, pairField, meanField, Prod.fst_sum]
    change _ = ((N : ℝ) - 1)⁻¹ •
      (∑ j ∈ Finset.univ.erase i, ((0 : Pos d), K ((Z i).1 - (Z j).1) -
        vlasovForce K f (Z i).1)).2
    simp only [Pi.sub_apply, Prod.snd_sub, newtonField, pairField, meanField,
      Finset.filter_ne', Prod.snd_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, smul_sub]
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_sub (by omega : 1 ≤ N),
      Nat.cast_one, inv_smul_smul₀ h0]
  exact e

theorem kicks_pair (K : Pos d → Pos d) (f : Phase d → ℝ) (hN : 2 ≤ N)
    (Z : Config d N) (i j : Fin N) (hij : i ≠ j) :
    ((0:ℝ),(newtonField K Z - meanField K f Z) i, (newtonField K Z - meanField K f Z) j) =
      ((N:ℝ)-1)⁻¹ • (((0:ℝ),kick K f (Z i) (Z j),kick K f (Z j) (Z i)) +
      ∑ k ∈ (Finset.univ.erase i).erase j,
        ((0:ℝ),kick K f (Z i) (Z k),kick K f (Z j) (Z k))) := by
  rw [kick_sum K f hN, kick_sum K f hN]
  have hji' := Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ j⟩
  have hij' := Finset.mem_erase.mpr ⟨hij,Finset.mem_univ i⟩
  have e : (∑ k ∈ (Finset.univ.erase i).erase j,
        ((0:ℝ),kick K f (Z i) (Z k),kick K f (Z j) (Z k))) =
      ((0:ℝ),∑ k ∈ (Finset.univ.erase i).erase j, kick K f (Z i) (Z k),
        ∑ k ∈ (Finset.univ.erase i).erase j, kick K f (Z j) (Z k)) := by
    ext1
    · simp [Prod.fst_sum]
    · rw [Prod.snd_sum]
      ext1
      · rw [Prod.fst_sum]
      · rw [Prod.snd_sum]
  rw [e,Prod.mk_add_mk,Prod.mk_add_mk, Finset.add_sum_erase _ (fun k => kick K f (Z i) (Z k)) hji',
    Finset.erase_right_comm, Finset.add_sum_erase _ (fun k => kick K f (Z j) (Z k)) hij']
  simp [Prod.smul_mk]

noncomputable def samePair (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ)
    (U : ℝ × Phase d × Phase d → ℝ) (t : ℝ) (x y : Phase d) : ℝ :=
  fderiv ℝ U (t,x,y) (0,kick K (f t) x y,kick K (f t) y x)

noncomputable def third (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ)
    (U : ℝ × Phase d × Phase d → ℝ) (t : ℝ) (x y z : Phase d) : ℝ :=
  fderiv ℝ U (t,x,y) (0,kick K (f t) x z,kick K (f t) y z)

noncomputable def tripleStatistic (V : Phase d → Phase d → Phase d → ℝ)
    (Z : Config d N) : ℝ :=
  ((N:ℝ)-1)⁻¹ ^ 2 *
    ∑ q ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2),
      ∑ k ∈ (Finset.univ.erase q.1).erase q.2, V (Z q.1) (Z q.2) (Z k)

theorem force_split (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ)
    (U : ℝ × Phase d × Phase d → ℝ) (hN : 2 ≤ N) (t : ℝ) (Z : Config d N) :
    pairForceError K f U t Z = ((N:ℝ)-1)⁻¹ * ustat (samePair K f U t) Z +
      tripleStatistic (third K f U t) Z := by
  unfold pairForceError tripleStatistic ustat samePair third
  rw [sq, ← mul_assoc, ← mul_add, ← Finset.sum_add_distrib, mul_assoc]
  apply congrArg (((N:ℝ)-1)⁻¹ * ·)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [kicks_pair K (f t) hN Z q.1 q.2 (Finset.mem_filter.mp hq).2,
    map_smul, smul_eq_mul, map_add, map_sum]

#print axioms force_split
end KineticRiesz.Pro.MainC
