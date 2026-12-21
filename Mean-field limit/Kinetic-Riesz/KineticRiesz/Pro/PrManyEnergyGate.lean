module
public import KineticRiesz.Pro.PrManyArray
public import KineticRiesz.Impl.LaneA.ThClassSelf
public import KineticRiesz.Frozen.Shared.particleEnergy

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Pro.PrMany
open MeasureTheory Set Filter Topology Metric
open KineticRiesz.Impl.LaneA.ThClass
open scoped ENNReal NNReal
variable {d N : ℕ}

/-- Squared-distance regularization used only to define the smooth retention weight. It
agrees exactly with the Riesz potential on every retained configuration. -/
def tamePotential (s r : ℝ) (x : Pos d) : ℝ :=
  let a := floorFn r (‖x‖ ^ 2)
  if s = 0 then -(1 / 2 : ℝ) * Real.log a else a ^ (-s / 2) / s

theorem tamePotential_smooth (s : ℝ) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (tamePotential (d := d) s r) := by
  have hF := (contDiff_floorFn r).comp (contDiff_norm_sq ℝ (E := Pos d))
  have hF0 (x : Pos d) : floorFn r (‖x‖ ^ 2) ≠ 0 := (floorFn_pos hr _).ne'
  change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Pos d =>
    if s = 0 then -(1/2 : ℝ) * Real.log (floorFn r (‖x‖ ^ 2))
    else (floorFn r (‖x‖ ^ 2)) ^ (-s/2) / s)
  by_cases hs : s = 0
  · rw [show (fun x : Pos d => if s = 0 then -(1/2 : ℝ) * Real.log (floorFn r (‖x‖ ^ 2))
      else (floorFn r (‖x‖ ^ 2)) ^ (-s/2) / s) =
        (fun x : Pos d => -(1/2 : ℝ) * Real.log (floorFn r (‖x‖ ^ 2))) from
      funext fun _ => if_pos hs]
    exact contDiff_const.mul (hF.log hF0)
  · rw [show (fun x : Pos d => if s = 0 then -(1/2 : ℝ) * Real.log (floorFn r (‖x‖ ^ 2))
      else (floorFn r (‖x‖ ^ 2)) ^ (-s/2) / s) =
        (fun x : Pos d => (floorFn r (‖x‖ ^ 2)) ^ (-s/2) / s) from
      funext fun _ => if_neg hs]
    exact (hF.rpow_const_of_ne (p := -s / 2) hF0).div_const s

theorem tamePotential_eq (s : ℝ) {r : ℝ} (hr : 0 < r) (x : Pos d) (hx : r ≤ ‖x‖ ^ 2) :
    tamePotential s r x = rieszPotential s x := by
  unfold tamePotential rieszPotential
  dsimp only
  rw [floorFn_eq hr hx]
  by_cases hs : s = 0
  · simp only [hs, if_true, Real.log_pow]
    push_cast
    ring
  · rw [if_neg hs, if_neg hs, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg x)]
    have he : (2:ℝ) * (-s/2) = -s := by ring
    rw [he]

@[expose] def unorderedPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p => p.1 < p.2

@[expose] def gapSquare (Z : Config d N) (p : Fin N × Fin N) : ℝ :=
  ‖(Z p.1).1 - (Z p.2).1‖ ^ 2

/-- The public equation for the opaque finite-pair enumerator. -/
theorem unorderedPairs_eq (N : ℕ) :
    unorderedPairs N = Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2) := rfl

/-- The public equation for the opaque squared positional separation. -/
theorem gapSquare_eq (Z : Config d N) (p : Fin N × Fin N) :
    gapSquare Z p = ‖(Z p.1).1 - (Z p.2).1‖ ^ 2 := rfl

def tameEnergy (s r : ℝ) (Z : Config d N) : ℝ :=
  (2 * (N : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 +
    ((N : ℝ)^2)⁻¹ * ∑ p ∈ unorderedPairs N, tamePotential s r ((Z p.1).1 - (Z p.2).1)

theorem tameEnergy_smooth (s : ℝ) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (tameEnergy (d := d) (N := N) s r) := by
  unfold tameEnergy
  refine (contDiff_const.mul (ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp
    (contDiff_snd.comp (contDiff_apply ℝ (fun _ : Fin N => Phase d) i)))).add ?_
  refine contDiff_const.mul (ContDiff.sum fun p _ => (tamePotential_smooth s hr).comp ?_)
  exact (contDiff_fst.comp (contDiff_apply ℝ (fun _ : Fin N => Phase d) p.1)).sub
    (contDiff_fst.comp (contDiff_apply ℝ (fun _ : Fin N => Phase d) p.2))

theorem tameEnergy_eq (s : ℝ) {r : ℝ} (hr : 0 < r) (Z : Config d N)
    (hZ : ∀ p ∈ unorderedPairs N, r ≤ gapSquare Z p) :
    tameEnergy s r Z = particleEnergy s Z := by
  unfold tameEnergy particleEnergy
  congr 2
  exact Finset.sum_congr rfl fun p hp => tamePotential_eq s hr _ (hZ p hp)

def sepCut (r : ℝ) (Z : Config d N) : ℝ :=
  ∏ p ∈ unorderedPairs N, Real.smoothTransition ((gapSquare Z p - r) / r)

theorem sepCut_smooth (r : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (sepCut (d := d) (N := N) r) := by
  have hfac (p : Fin N × Fin N) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Z : Config d N => Real.smoothTransition ((gapSquare Z p - r) / r)) := by
    have hx : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Z : Config d N => gapSquare Z p) := by
      unfold gapSquare
      exact (contDiff_norm_sq ℝ).comp
        ((contDiff_fst.comp (contDiff_apply ℝ (fun _ : Fin N => Phase d) p.1)).sub
          (contDiff_fst.comp (contDiff_apply ℝ (fun _ : Fin N => Phase d) p.2)))
    exact Real.smoothTransition.contDiff.comp ((hx.sub contDiff_const).div_const r)
  classical
  unfold sepCut
  generalize unorderedPairs N = S
  induction S using Finset.induction_on with
  | empty =>
      simpa only [Finset.prod_empty] using
        (contDiff_const : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun _ : Config d N => (1 : ℝ)))
  | @insert a S ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hfac a).mul ih

theorem sepCut_bounds (r : ℝ) (Z : Config d N) :
    0 ≤ sepCut r Z ∧ sepCut r Z ≤ 1 :=
  ⟨Finset.prod_nonneg (fun _ _ => Real.smoothTransition.nonneg _),
    Finset.prod_le_one₀ (fun _ _ => Real.smoothTransition.nonneg _) (fun _ _ => Real.smoothTransition.le_one _)⟩

theorem sepCut_one {r : ℝ} (hr : 0 < r) (Z : Config d N)
    (hz : ∀ p ∈ unorderedPairs N, 2 * r ≤ gapSquare Z p) :
    sepCut r Z = 1 := by
  exact Finset.prod_eq_one fun p hp =>
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hr).2 (by linarith [hz p hp]))

theorem sepCut_nonzero_gaps {r : ℝ} (hr : 0 < r) (Z : Config d N)
    (hz : sepCut r Z ≠ 0) :
    ∀ p ∈ unorderedPairs N, r < gapSquare Z p := by
  classical
  intro p hp
  by_contra hn
  have he : Real.smoothTransition ((gapSquare Z p - r)/r) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp hn)) hr.le)
  apply hz
  rw [sepCut, ← Finset.mul_prod_erase _ _ hp, he, zero_mul]

def window (x : ℝ) : ℝ := Real.smoothTransition (2+x) * Real.smoothTransition (2-x)

theorem window_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) window :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem window_bounds (x : ℝ) : 0 ≤ window x ∧ window x ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_right (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
      (Real.smoothTransition.le_one _)⟩

theorem window_one {x : ℝ} (h : |x| ≤ 1) : window x = 1 := by
  obtain ⟨hl, hh⟩ := abs_le.mp h
  unfold window
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2+x),
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2-x), one_mul]

theorem window_support {x : ℝ} (h : window x ≠ 0) : |x| < 2 := by
  apply abs_lt.mpr
  constructor
  · by_contra hn
    apply h
    unfold window
    rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2+x ≤ 0), zero_mul]
  · by_contra hn
    apply h
    unfold window
    rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2-x ≤ 0), mul_zero]

def energyWeight (s r E L : ℝ) (Z : Config d N) : ℝ :=
  sepCut r Z * window ((tameEnergy s r Z - E) * L)

theorem energyWeight_smooth (s E L : ℝ) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (energyWeight (d := d) (N := N) s r E L) :=
  (sepCut_smooth r).mul (window_smooth.comp (((tameEnergy_smooth s hr).sub contDiff_const).mul contDiff_const))

theorem energyWeight_bounds (s r E L : ℝ) (Z : Config d N) :
    0 ≤ energyWeight s r E L Z ∧ energyWeight s r E L Z ≤ 1 :=
  ⟨mul_nonneg (sepCut_bounds r Z).1 (window_bounds _).1,
    (mul_le_of_le_one_right (sepCut_bounds r Z).1 (window_bounds _).2).trans (sepCut_bounds r Z).2⟩

theorem energyWeight_one {s r E L : ℝ} (hr : 0 < r) (Z : Config d N)
    (hZ : ∀ p ∈ unorderedPairs N, 2*r ≤ gapSquare Z p)
    (he : |(particleEnergy s Z - E) * L| ≤ 1) :
    energyWeight s r E L Z = 1 := by
  rw [energyWeight, sepCut_one hr Z hZ, tameEnergy_eq _ hr _ (fun p hp => by linarith [hZ p hp]),
    window_one he, one_mul]

theorem energyWeight_physical {s r E L : ℝ} (hr : 0 < r) (hL : 0 < L) (Z : Config d N)
    (h : energyWeight s r E L Z ≠ 0) :
    NoCollision Z ∧ |particleEnergy s Z - E| < 2/L := by
  have hsep := sepCut_nonzero_gaps hr Z (fun hz => h (by rw [energyWeight, hz, zero_mul]))
  have he := window_support (fun hz => h (by rw [energyWeight, hz, mul_zero]))
  rw [tameEnergy_eq _ hr _ (fun p hp => (hsep p hp).le), abs_mul, abs_of_pos hL] at he
  refine ⟨?_, (lt_div_iff₀ hL).2 he⟩
  intro a b hab hab'
  have ht (p : Fin N × Fin N) (hp : p.1 < p.2)
      (he : (Z p.1).1 = (Z p.2).1) : False := by
    have h' := hsep p (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩)
    change r < ‖(Z p.1).1 - (Z p.2).1‖^2 at h'
    rw [he, sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at h'
    exact (not_lt_of_ge hr.le) h'
  rcases lt_or_gt_of_ne hab with h₁ | h₂
  · exact ht (a,b) h₁ hab'
  · exact ht (b,a) h₂ hab'.symm

end KineticRiesz.Pro.PrMany
