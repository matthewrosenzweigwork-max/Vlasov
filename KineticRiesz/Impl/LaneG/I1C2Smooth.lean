module

public import KineticRiesz.Impl.LaneG.I1C2Psi

/-!
# I1-C2, node C2-3: conjunct (b), `C²` dependence on `q = (p, A, B)` (lane F)

eq:logorbit (l.5885-5890) is a composition of smooth maps of `p` (`r₀(p) = exp(-p²/(2κ))`,
`u = u₀ + t√κ/r₀(p)`, the `C³`/`C²` profile of C2-1) followed by the planar map, which is
bilinear in `(ζ, (A, B))`. The witness is smooth for every `p`, in particular on `{p > 0}`.

Author F; reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.I1C2

open Set Filter Topology KineticRiesz KineticRiesz.LaneG

theorem contDiff_lr (κ : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (lr κ) := by
  unfold lr
  exact Real.contDiff_exp.comp (((contDiff_id.pow 2).neg).div_const _)

theorem contDiff_lu (κ u₀ t : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (lu κ u₀ t) := by
  show ContDiff ℝ n fun p => u₀ + t * Real.sqrt κ / lr κ p
  exact contDiff_const.add (contDiff_const.div (contDiff_lr κ) fun p => (lr_pos κ p).ne')

theorem contDiff_lpos {Y : ℝ → ℂ} {n : WithTop ℕ∞} (hY : ContDiff ℝ n Y) (κ u₀ t : ℝ) :
    ContDiff ℝ n (lpos Y κ u₀ t) := by
  show ContDiff ℝ n fun p => ((lr κ p : ℝ) : ℂ) * Y (lu κ u₀ t p)
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_lr κ)).mul (hY.comp (contDiff_lu κ u₀ t))

theorem contDiff_lvel {Y' : ℝ → ℂ} {n : WithTop ℕ∞} (hY' : ContDiff ℝ n Y') (κ u₀ t : ℝ) :
    ContDiff ℝ n (lvel Y' κ u₀ t) := by
  show ContDiff ℝ n fun p => ((Real.sqrt κ : ℝ) : ℂ) * Y' (lu κ u₀ t p)
  exact contDiff_const.mul (hY'.comp (contDiff_lu κ u₀ t))

/-- The planar map composed with a scalar profile of `p` is as smooth as the profile. -/
theorem contDiff_planeMap_comp {d : ℕ} {f : ℝ → ℂ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun q : ℝ × Pos d × Pos d => planeMap q.2.1 q.2.2 (f q.1)) := by
  show ContDiff ℝ n fun q : ℝ × Pos d × Pos d => (f q.1).re • q.2.1 + (f q.1).im • q.2.2
  exact ((Complex.reCLM.contDiff.comp (hf.comp contDiff_fst)).smul contDiff_snd.fst).add
    ((Complex.imCLM.contDiff.comp (hf.comp contDiff_fst)).smul contDiff_snd.snd)

/-- Conjunct (b) of I1-C2 for the witness `Psi`. -/
theorem contDiffOn_Psi {d : ℕ} (lam : ℝ) (N : ℕ) {b : ℝ} (hb : 0 < b) (u₀ t : ℝ) :
    ContDiffOn ℝ 2 (fun q : ℝ × Pos d × Pos d => Psi lam N (q.1, b, q.2.1, q.2.2, u₀) t 0)
      {q : ℝ × Pos d × Pos d | 0 < q.1} := by
  obtain ⟨h3, h2⟩ := IsLogPair.contDiff (isLogPair_logPair hb)
  refine ContDiff.contDiffOn ?_
  exact (contDiff_planeMap_comp (contDiff_lpos (h3.of_le (by norm_num)) _ u₀ t)).prodMk
    (contDiff_planeMap_comp (contDiff_lvel h2 _ u₀ t))

end KineticRiesz.Impl.LaneG.I1C2
