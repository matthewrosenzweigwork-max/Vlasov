module

public import KineticRiesz.Impl.LaneC.StaticTilt
public import KineticRiesz.Impl.LaneC.SmallRemainder

/-! An abstract bounded-temperature partition estimate with no campaign
imports. The low-frequency kernel is tested only against two empirical laws
of equal mass. Singular values themselves need not be defined at collisions. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneC.Elimination
open MeasureTheory Set Filter

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {L T : X → X → ℝ} {D r B : ℝ}

def rowCut (B : ℝ) : ℝ := 1 / (128 * (1+B))

theorem rowCut_pos (hb : 0 ≤ B) : 0 < rowCut B := by
  unfold rowCut
  positivity

theorem rowCut_mul {b : ℝ} (hb : 0 ≤ b) (hB : b ≤ B) :
    2 * b * (4 * rowCut B) ≤ 1 / 16 := by
  have hB' := hb.trans hB
  unfold rowCut
  field_simp
  linarith

def splitRaw (μ : Measure X) (L T : X → X → ℝ) {N : ℕ} (z : Fin N → X) :=
  raw (fun x y => L x y + T x y) (fun x => pot μ L x + pot μ T x)
    (avg μ L + avg μ T) z

theorem partition_split (hL : Rows μ L D) (hpos : pairTest L)
    (hd : ∀ x, L x x ≤ D) (hT : Rows μ T (rowCut B)) (hT0 : ∀ x y, 0 ≤ T x y)
    (β : ℕ → ℝ) (hb : ∀ N, 0 ≤ β N ∧ β N ≤ B)
    {f : (N : ℕ) → (Fin N → X) → ℝ}
    (he : ∀ N, ∀ᵐ z ∂iid μ N, f N z = -β N * splitRaw μ L T z) :
    ∃ C K : ℝ, ∀ N, Tilt.Control (iid μ N) (f N) C K := by
  let p (x : X) := pot μ L x + pot μ T x
  let I := avg μ L + avg μ T
  have hdiag (x : X) : centered μ L x x ≤ 4 * D := by
    unfold centered center
    linarith [hd x,(abs_le.mp (hL.potAbs x)).1,le_of_abs_le hL.avgAbs]
  have hpi : Integrable p μ := hL.potInt.add hT.potInt
  have hI : (∫ x, p x ∂μ) = I := integral_add hL.potInt hT.potInt
  have hp (x : X) : p x ≤ D + rowCut B :=
    add_le_add (le_of_abs_le (hL.potAbs x)) (le_of_abs_le (hT.potAbs x))
  refine ⟨Real.exp (2*B*offset (4*D) (D + rowCut B) I) * Real.exp 1, B * |I|, fun N => ?_⟩
  obtain ⟨hb₀,hbB⟩ := hb N
  have hs := hT.tilt_small hT0 (show 0 ≤ 2 * β N by positivity) (rowCut_mul hb₀ hbB)
  refine static_tilt hL.centered (pairTest_center hpos _ _) hdiag hT.centered hs
    hpi hI hp hb₀ hbB ?_ ?_
  · intro h0
    subst N
    filter_upwards [he 0] with z hz
    simp [hz,splitRaw,raw,pairs]
  · intro hN
    filter_upwards [he N] with z hz
    rw [hz]
    congr 1
    refine raw_eq_normD ?_ ?_ hN z
    · intro x y
      rw [hL.symm x y,hT.symm x y]
    · intro x y
      unfold centered center
      ring

end KineticRiesz.Impl.LaneC.Elimination
