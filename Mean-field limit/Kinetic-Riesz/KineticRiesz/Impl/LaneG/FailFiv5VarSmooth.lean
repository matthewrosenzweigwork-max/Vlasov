module

public import KineticRiesz.Impl.LaneG.FailFiv5VarMotion
public import KineticRiesz.Impl.LaneG.I1C2Smooth

/-!
# th:failure (iv), Fiv5 5d: smoothness of the chart's central configuration (lane F)

`chartZ` is `C²` at every chart point with `w ≠ 0`, `n_σ + e ≠ 0` (`n_σ = w/‖w‖`) and `b > 0`: the centres and boosts
are coordinate projections, and the pair-0 phase is `Ψ` composed with the smooth chart parameter (I1C2 `contDiffOn_Psi`).
Used by [CHART-VAR] (4) and by [CHART-PKG].
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure

variable {d : ℕ}

/-- The smooth part `w ↦ (p, A, B)` of the chart parameter. -/
def chartQ (σ : ℝ) (e : Pos d) (b : ℝ) (c w : Pos d) : ℝ × Pos d × Pos d :=
  (‖w‖, σ • (Real.cos (pairTheta 0 b) • (‖w‖⁻¹ • w) - Real.sin (pairTheta 0 b) • hhFrame e (‖w‖⁻¹ • w) c),
    Real.sin (pairTheta 0 b) • (‖w‖⁻¹ • w) + Real.cos (pairTheta 0 b) • hhFrame e (‖w‖⁻¹ • w) c)

theorem chartK_eq (σ : ℝ) (e : Pos d) (b u₀ : ℝ) (c w : Pos d) :
    chartK σ e b u₀ c w = ((chartQ σ e b c w).1, b, (chartQ σ e b c w).2.1, (chartQ σ e b c w).2.2, u₀) := rfl

theorem contDiffAt_chartQ (σ : ℝ) (e : Pos d) (b : ℝ) (c : Pos d) {w : Pos d} (hw : w ≠ 0)
    (hne : ‖w‖⁻¹ • w + e ≠ 0) : ContDiffAt ℝ 2 (chartQ σ e b c) w := by
  have hn : ContDiffAt ℝ 2 (fun w : Pos d => ‖w‖) w := contDiffAt_norm ℝ hw
  have hinv : ContDiffAt ℝ 2 (fun w : Pos d => ‖w‖⁻¹) w := hn.inv (norm_ne_zero_iff.2 hw)
  have hu : ContDiffAt ℝ 2 (fun w : Pos d => ‖w‖⁻¹ • w) w := hinv.smul contDiffAt_id
  have hue : ContDiffAt ℝ 2 (fun w : Pos d => ‖w‖⁻¹ • w + e) w := hu.add contDiffAt_const
  have hsq : ContDiffAt ℝ 2 (fun w : Pos d => ‖‖w‖⁻¹ • w + e‖ ^ 2) w := by
    exact ((contDiffAt_norm ℝ hne).comp w hue).pow 2
  have hsq0 : ‖‖w‖⁻¹ • w + e‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hne)
  have hin : ContDiffAt ℝ 2 (fun w : Pos d => inner ℝ (‖w‖⁻¹ • w + e) c) w :=
    hue.inner ℝ contDiffAt_const
  have hh : ContDiffAt ℝ 2 (fun w : Pos d => hhFrame e (‖w‖⁻¹ • w) c) w := by
    unfold hhFrame
    exact contDiffAt_const.sub (((contDiffAt_const.mul hin).div hsq hsq0).smul hue)
  unfold chartQ
  exact hn.prodMk ((((hu.const_smul (Real.cos (pairTheta 0 b))).sub
    (hh.const_smul (Real.sin (pairTheta 0 b)))).const_smul σ).prodMk
    ((hu.const_smul (Real.sin (pairTheta 0 b))).add (hh.const_smul (Real.cos (pairTheta 0 b)))))

theorem contDiffAt_chartPsi (lam : ℝ) (N : ℕ) (σ : ℝ) (e : Pos d) {b : ℝ} (hb : 0 < b) (u₀ : ℝ) (c : Pos d)
    {w : Pos d} (hw : w ≠ 0) (hne : ‖w‖⁻¹ • w + e ≠ 0) (t : ℝ) :
    ContDiffAt ℝ 2 (fun w : Pos d => I1C2.Psi lam N (chartK σ e b u₀ c w) t) w := by
  have hP := I1C2.contDiffOn_Psi (d := d) lam N hb u₀ t
  have hpos : 0 < (chartQ σ e b c w).1 := norm_pos_iff.2 hw
  have hPa : ContDiffAt ℝ 2 (fun q : ℝ × Pos d × Pos d => I1C2.Psi lam N (q.1, b, q.2.1, q.2.2, u₀) t 0)
      (chartQ σ e b c w) :=
    hP.contDiffAt ((isOpen_lt continuous_const continuous_fst).mem_nhds hpos)
  have h0 : ContDiffAt ℝ 2 (fun w : Pos d => I1C2.Psi lam N (chartK σ e b u₀ c w) t 0) w :=
    hPa.comp w (contDiffAt_chartQ σ e b c hw hne)
  rw [contDiffAt_pi]
  intro a
  fin_cases a
  · exact h0
  · have he : (fun w : Pos d => I1C2.Psi lam N (chartK σ e b u₀ c w) t 1) =
        fun w => -(I1C2.Psi lam N (chartK σ e b u₀ c w) t 0) := by
      funext w; rfl
    simp only [Fin.mk_one]
    rw [he]; exact h0.neg

theorem contDiff_chartC {n k : ℕ} (l : Fin n) (ρ : Fin n → Pos d × Pos d × PairParam d) (i : Fin n) :
    ContDiff ℝ 2 (fun z : Fiv5In d k => chartC l ρ z i) := by
  by_cases h : i.val < k - 1
  · have he : (fun z : Fiv5In d k => chartC l ρ z i) = fun z => (z.1 ⟨i.val, h⟩).1 := by
      funext z; simp only [chartC, h, ↓reduceDIte]
    rw [he]; fun_prop
  · by_cases hl : i = l
    · subst hl
      have he : (fun z : Fiv5In d k => chartC i ρ z i) = fun z => z.2.2 := by
        funext z; simp only [chartC, h, ↓reduceDIte, ↓reduceIte]
      rw [he]; fun_prop
    · have he : (fun z : Fiv5In d k => chartC l ρ z i) = fun _ => (ρ i).1 := by
        funext z; simp only [chartC, h, hl, ↓reduceDIte, ↓reduceIte]
      rw [he]; fun_prop

theorem contDiff_chartP {n k : ℕ} (ρ : Fin n → Pos d × Pos d × PairParam d) (i : Fin n) :
    ContDiff ℝ 2 (fun z : Fiv5In d k => chartP ρ z i) := by
  by_cases h : i.val < k - 1
  · have he : (fun z : Fiv5In d k => chartP ρ z i) = fun z => (z.1 ⟨i.val, h⟩).2 := by
      funext z; simp only [chartP, h, ↓reduceDIte]
    rw [he]; fun_prop
  · have he : (fun z : Fiv5In d k => chartP ρ z i) = fun _ => (ρ i).2.1 := by
      funext z; simp only [chartP, h, ↓reduceDIte]
    rw [he]; fun_prop

theorem contDiffAt_chartX (lam : ℝ) {n k : ℕ} (σ : ℝ) (ρ : Fin n → Pos d × Pos d × PairParam d)
    (pr : ℝ × ℝ × Pos d) {z : Fiv5In d k} (hb : 0 < pr.1) (hw : z.2.1 ≠ 0)
    (hne : ‖z.2.1‖⁻¹ • z.2.1 + capRef d σ ≠ 0) (i : Fin n) :
    ContDiffAt ℝ 2 (fun z' : Fiv5In d k => chartX lam σ ρ pr z' i) z := by
  by_cases h : i.val = 0
  · have he : (fun z' : Fiv5In d k => chartX lam σ ρ pr z' i) =
        (fun w => I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w) 0) ∘ fun z' => z'.2.1 := by
      funext z'; simp only [chartX, h, ↓reduceIte, Function.comp_apply]
    rw [he]
    exact (contDiffAt_chartPsi lam (2 * n) σ (capRef d σ) hb pr.2.1 pr.2.2 hw hne 0).comp z
      (by fun_prop)
  · have he : (fun z' : Fiv5In d k => chartX lam σ ρ pr z' i) = fun _ => I1C2.Psi lam (2 * n) (ρ i).2.2 0 := by
      funext z'; simp only [chartX, h, ↓reduceIte]
    rw [he]; exact contDiffAt_const

/-- `chartZ` is `C²` at chart points with `w ≠ 0`, `n_σ + e ≠ 0`, `b > 0`. -/
theorem contDiffAt_chartZ (lam : ℝ) {n k : ℕ} (l : Fin n) (σ : ℝ) (ρ : Fin n → Pos d × Pos d × PairParam d)
    (pr : ℝ × ℝ × Pos d) {z : Fiv5In d k} (hb : 0 < pr.1) (hw : z.2.1 ≠ 0)
    (hne : ‖z.2.1‖⁻¹ • z.2.1 + capRef d σ ≠ 0) :
    ContDiffAt ℝ 2 (chartZ lam l σ ρ pr) z := by
  unfold chartZ grpConfig
  rw [contDiffAt_pi]
  intro j
  have hX := contDiffAt_chartX lam σ ρ pr hb hw hne (finProdFinEquiv.symm j).2
  have hX1 : ContDiffAt ℝ 2 (fun z' : Fiv5In d k =>
      (chartX lam σ ρ pr z' (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1)) z :=
    (contDiffAt_pi.1 hX) _
  have hC := (contDiff_chartC (k := k) l ρ (finProdFinEquiv.symm j).2).contDiffAt (x := z)
  have hP := (contDiff_chartP (k := k) ρ (finProdFinEquiv.symm j).2).contDiffAt (x := z)
  exact ((hC.add (hP.const_smul (0 : ℝ))).add hX1.fst).prodMk (hP.add hX1.snd)

end KineticRiesz.Impl.LaneG.FailEnt
