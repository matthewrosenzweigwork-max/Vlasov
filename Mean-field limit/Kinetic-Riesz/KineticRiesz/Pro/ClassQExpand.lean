module
public import KineticRiesz.Pro.ClassQRateEv
public import KineticRiesz.Pro.ClassGradMask

/-! The pointwise expansion on the comparison region with the actual bias and measurable gradients. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst
open KineticRiesz.Impl.LaneA.LemEstPicClass
variable {d n q : ℕ} {hq : 2*q ≤ d} {T Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
  {χ φ : ℝ → ℝ} {H b : ℝ}

def bias (s : ℝ) (f₀ : Phase d → ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (t : ℝ) (i : Fin n) (x : Pos d) : Pos d :=
  -(gridWeight N side i • ∫ y, rieszForce s (x - y.1) ∂densMeas (compDens f₀ Ψ i t))

def expanded (V : Fin n → Fin n → ℝ) (A : Fin n → Pos d →L[ℝ] ℝ)
    (L : Fin n → Fin n → Pos d →L[ℝ] ℝ) (D b : Fin n → Pos d)
    (k kfar kb : Fin n → Fin n → Pos d) : ℝ :=
  unordered (pairAct A kfar) + unordered V +
  (∑ i, A i (b i)) + ordered (fun i j => L i j (b i)) +
  triple (fun i j l => L i l (k i j)) + diagonal (fun i j => L i j (k i j)) +
  (ordered (fun i j => A i (k i j - kfar i j - kb i j)) +
    (∑ i, A i (quadErr D b k i)) + ordered (fun i j => L i j (quadErr D b k i)))

def repRate (s : ℝ) (hq : 2*q ≤ d) (f₀ h : Phase d → ℝ) (χ : ℝ → ℝ)
    (H : ℝ) (φ : ℝ → ℝ) (ζ : Pos d → ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (bst : ℝ) (S : Finset ℕ)
    (J : Pos d → Pos d → Pos d) (t : ℝ) (a : Fin n → Pos d) (Z : Config d n) : ℝ :=
  expanded
    (fun i j => ∑ l ∈ S, avgV s hq f₀ h χ H φ N side Ψ (bst/2^l) i j t (Z i) (Z j))
    (fun i => scoreCLM f₀ h χ H Ψ i t (Z i))
    (fun i j => ∑ l ∈ S, Triple.mask (compDens f₀ Ψ i t) (compDens f₀ Ψ j t)
      (gradL s hq f₀ h χ H φ N side Ψ (bst/2^l) i j t) (Z i) (Z j))
    (fun i => a i - refAcc s hq f₀ ζ N side Ψ i t (Z i).1)
    (fun i => bias s f₀ N side Ψ t i (Z i).1)
    (fun i j => centeredKernel f₀ N side Ψ (angAvgForce s q hq) j t (Z i) (Z j))
    (fun i j => centeredKernel f₀ N side Ψ J j t (Z i) (Z j))
    (fun i j => ∑ l ∈ S, centeredKernel f₀ N side Ψ (dyadicPiece s q hq φ (bst/2^l)) j t (Z i) (Z j))

theorem repRate_deriv (hd : 1 ≤ d) (hs : 0 ≤ s) (hsd : s+1 < d)
    (hb : BumpWith q hq c₀ h f₀) (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    (hJ : JointData s hq f₀ h χ N side Ψ Tst)
    (hχ : Continuous χ) (hχ0 : ∀ u : ℝ, u ≤ 1/2 → χ u = 0)
    (hχ1 : ∀ u : ℝ, 1 ≤ u → χ u = 1) (hH : 0 < H) (hn : 1 < (n:ℝ))
    {bst : ℝ} (hbst : 0 < bst) (hbst2 : bst ≤ 1/2) (hwin : T + Real.sqrt bst ≤ Tst)
    {φfar : ℝ → ℝ} (hφ : IsDyadicPartition bst φ φfar)
    (S : Finset ℕ) (J : Pos d → Pos d → Pos d) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) T)
    {Y : ℝ → Config d n} {a : Fin n → Pos d}
    (hY : ∀ i, HasDerivWithinAt (fun u => Y u i) ((Y t i).2, a i) (Icc (0:ℝ) T) t)
    (hpos : ∀ i, 0 < compDens f₀ Ψ i t (Y t i))
    (hh : ∀ i, 1/(H * Real.log n) < h (Ψ i t 0 (Y t i))) :
    HasDerivAt (fun r => Real.log (repDensity f₀ Ψ r (Y r)) +
      statSum S (fun k i j => avgU s hq f₀ h χ H φ N side Ψ (bst/2^k) i j r) (Y r))
      (repRate s hq f₀ h χ H φ ζ N side Ψ bst S J t a (Y t)) t := by
  have hcut (i) : χ (H * Real.log n * h (Ψ i t 0 (Y t i))) = 1 := by
    apply hχ1
    rw [mul_comm]
    exact ((div_lt_iff₀ (mul_pos hH (Real.log_pos hn))).mp (hh i)).le
  have hS (k : ℕ) (_ : k ∈ S) : 0 < bst/2^k ∧ bst/2^k ≤ 1/2 ∧ T + Real.sqrt (bst/2^k) ≤ Tst := by
    have hk : bst/2^k ≤ bst := div_le_self hbst.le (one_le_pow₀ (by norm_num))
    exact ⟨by positivity,hk.trans hbst2,(add_le_add le_rfl (Real.sqrt_le_sqrt hk)).trans hwin⟩
  have hT := (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hwin
  have hD := log_q_deriv hd hs hsd hb hζ hΨ hJ hχ hχ0 hH.le (hφ.1.of_le (by norm_num))
    hφ.2.1 S (fun k => bst/2^k) hS ⟨ht.1.le,ht.2.le⟩ hY hpos hT hcut
  have he (i j : Fin n) (l : ℕ) :
      Triple.mask (compDens f₀ Ψ i t) (compDens f₀ Ψ j t)
        (gradL s hq f₀ h χ H φ N side Ψ (bst/2^l) i j t) (Y t i) (Y t j) =
      gradL s hq f₀ h χ H φ N side Ψ (bst/2^l) i j t (Y t i) (Y t j) :=
    Triple.mask_eq (hpos i) (hpos j)
  unfold repRate expanded
  rw [← eq_expand]
  simp only [he]
  exact hD.hasDerivAt (Icc_mem_nhds ht.1 ht.2)

#print axioms repRate_deriv
