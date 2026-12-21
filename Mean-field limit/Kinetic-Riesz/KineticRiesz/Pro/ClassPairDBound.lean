module
public import KineticRiesz.Pro.ClassDBound
/-! Differentiate both phase variables in one step. -/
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
open KineticRiesz.Impl.LaneT.LemEst KineticRiesz.Impl.LaneA.LemEst

def scoreCLM (f₀ h : Phase d → ℝ) (χ : ℝ → ℝ) (H : ℝ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (i : Fin n) (τ : ℝ) (z : Phase d) :
    Pos d →L[ℝ] ℝ :=
  χ (H * Real.log n * h (Ψ i τ 0 z)) •
    (if 0 < compDens f₀ Ψ i τ z then
      fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i τ (z.1,v))) z.2 else 0)

theorem pair_dbound (hs : 0 ≤ s) (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    (hp : 2 ≤ d - q) {K : Set (Pos d)} (hK : IsCompact K) {δ R M W G G' : ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M) (hW : ∀ i, (n : ℝ) * gridWeight N side i ≤ W)
    (hS : ∀ τ ∈ Icc (0:ℝ) Tst, ∀ i z, compDens f₀ Ψ i τ z ≠ 0 →
      z.1 ∈ K ∧ (∀ l, δ ≤ planeRadius q hq l z.1) ∧ ‖z.2‖ ≤ R)
    (hB : ∀ τ ∈ Icc (0:ℝ) Tst, ∀ i z, compDens f₀ Ψ i τ z ≤ M)
    (hA : ∀ τ ∈ Icc (0:ℝ) Tst, ∀ i z, 0 < compDens f₀ Ψ i τ z →
      ‖scoreCLM f₀ h χ H Ψ i τ z‖ ≤ G ∧ DBound (scoreCLM f₀ h χ H Ψ i τ) z G')
    (hb' : 0 < b) (hb2 : b ≤ 1/2)
    (hφ : ContDiff ℝ 1 φ) (hsupp : ∀ r, φ r ≠ 0 → r ∈ Icc (1/2 : ℝ) 2) :
    ∃ C, ∀ τ ∈ Icc (0:ℝ) Tst, ∀ i j z y,
      0 < compDens f₀ Ψ i τ z → 0 < compDens f₀ Ψ j τ y →
      DBound (fun p : Phase d × Phase d =>
        pairKernel s hq f₀ h χ H φ N side Ψ b i j τ p.1 p.2) (z,y) C := by
  obtain ⟨C0,hC0,hk⟩ := centeredKernel_pos_bound d q s hs hq hp K hK δ hδ hφ hsupp R
  obtain ⟨C1,hC1,hJd⟩ := dyadicPiece_fderiv_bound q s hs hq hp K hK δ hδ hφ hsupp
  obtain ⟨Cm,hCm,hmean⟩ := dyadicMean_hasFDerivAt q s hs hq hp K hK δ hδ hφ hsupp R
  let p : ℝ := (d - q : ℕ)
  let a := p/2 + orbitExcess d q s
  let J := dyadicPiece s q hq φ b
  let k := fun j τ (u : Phase d × Phase d) => centeredKernel f₀ N side Ψ J j τ u.1 u.2
  let B0 := C0 * W * b ^ (-a) * (1 + M * b ^ p)
  let B1 := C1 * b ^ (-a - 1)
  let Bm := Cm * M * b ^ (p - a - 1)
  let D := fun i j τ (u : Phase d × Phase d) => scoreCLM f₀ h χ H Ψ i τ u.1 (k j τ u)
  let L := G * (W * (B1 * max (1*1) (1*1) + Bm * (1*1))) + G' * 1 * B0
  have hD (τ) (hτ : τ ∈ Icc (0:ℝ) Tst) (i j) (z y)
      (hz : 0 < compDens f₀ Ψ i τ z) (hy : 0 < compDens f₀ Ψ j τ y) : DBound (D i j τ) (z,y) L := by
    obtain ⟨_,_,hr⟩ := hΨ.regular
    have hm := (hr j τ hτ).1.continuous.measurable
    obtain ⟨hzK,hzr,-⟩ := hS τ hτ i z hz.ne'
    obtain ⟨hyK,hyr,-⟩ := hS τ hτ j y hy.ne'
    have ht := hk b hb' hb2 f₀ N side Ψ j τ z y M W hM (hW j) hm (hB τ hτ j) (hS τ hτ j) hzK hzr hy
    have hW0 := mul_nonneg (Nat.cast_nonneg n) (gridWeight_nonneg N side j)
    have hW' := hW0.trans (hW j)
    have hk0 : ‖k j τ (z,y)‖ ≤ B0 := by
      refine ht.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by positivity))
      split_ifs <;> norm_num
    obtain ⟨hd,hbd⟩ := hJd b hb' _ hzK _ hyK hzr hyr
    have hJ : DBound (fun u : Pos d × Pos d => J u.1 u.2) (z.1,y.1) B1 := by
      refine ⟨hd, hbd.trans ?_⟩
      change B1 * _ ≤ B1
      have : 0 ≤ B1 := by unfold B1; positivity
      split_ifs <;> simp [this]
    obtain ⟨l,hl,hlb⟩ := hmean b hb' hb2 _ M hm hM (hB τ hτ j) (hS τ hτ j) _ hzK hzr
    have hL : DBound (fun x => ∫ w, J x w.1 ∂(densMeas (compDens f₀ Ψ j τ))) z.1 Bm :=
      ⟨hl.differentiableAt, by unfold J; rw [hl.fderiv]; exact hlb⟩
    have h1 := (dbfst z).comp (dbfst (z,y))
    have h2 := (dbfst y).comp (dbsnd (z,y))
    have hdk : DBound (k j τ) (z,y) (W * (B1 * max (1*1) (1*1) + Bm * (1*1))) :=
      ((hJ.comp (f := fun u : Phase d × Phase d => (u.1.1,u.2.1)) (h1.pair h2)).sub (hL.comp (f := fun u : Phase d × Phase d => u.1.1) h1)).smul hW0 (hW j)
    have ha := hA τ hτ i z hz
    exact (ha.2.comp (dbfst (z,y))).eval hdk ha.1 hk0
  refine ⟨L+L*max 1 1, fun τ hτ i j z y hz hy => ?_⟩
  have hh := (hD τ hτ i j z y hz hy).add
    ((hD τ hτ j i y z hy hz).comp (f := fun u : Phase d × Phase d => (u.2,u.1)) ((dbsnd (z,y)).pair (dbfst (z,y))))
  simpa only [D, k, J, pairKernel, cutScore_apply,scoreCLM] using hh

#print axioms pair_dbound
