module

public import KineticRiesz.Impl.LaneT.LemEst.FlowDer
public import KineticRiesz.Impl.LaneT.LemEst.UnifForce
public import KineticRiesz.Impl.LaneA.LemEstTC2
public import KineticRiesz.Impl.LaneF.TwoTime
public import KineticRiesz.Impl.LaneF.TimeAvg

/-!
# lem:est LE-14c-vel (helper S2, author T; reviewer QB): the velocity step of eq:gridtwo

Source l.4143-4153.  `compFlow_vel_grid` is the statement `Workers/T/notes/LE14cvel_STATEMENT.lean.txt` (sha256
9da82d69..., requested by lane P for LE-20): for `r ≤ r₀`, a fixed earlier phase `(x, v)` with `x` away from the axes
(radii `≥ δ`) and a fixed position `p`, `vol{|v| ≤ Rb : D(X(r;x,v), p) ≤ 2b} ≤ C kerMin_p (r/b)`; `r₀`, `C`, `N₀`
fixed before `N`, `Ψ`.

Proof: `UnifForce.compForce_unif` gives uniform `L`, `Mf`; `r₀` makes `L r e^{max(1,L) r} ≤ 1/2` and `(Rb+Mf) r ≤ δ/4`;
`FlowDer.compFlow_sep_lower` is the expansion `|X(r;x,v) - X(r;x,w)| ≥ (r/2)|v - w|` (source l.4150), 
`FlowDer.compFlow_pos_disp` the displacement bound, and F's `TwoTime.volume_vel_gridDist_le` the change of variables
(`(b/r)^p` for `r ≥ b`; for `r < b` the volume of the velocity ball).
Provenance: F `TwoTime.volume_vel_gridDist_le`, `TimeAvg.kerMin`; T `compForce_unif`, `compFlow_sep_lower`, `compFlow_pos_disp`.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneT.LemEst

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA

variable {d : ℕ}

/-- The pure real arithmetic of the choice of `r₀` in `compFlow_vel_grid`. -/
theorem choose_r0 (L Mf Rb δ : ℝ) (hL : 0 ≤ L) (hMf : 0 ≤ Mf) (hRb : 0 ≤ Rb) (hδ : 0 < δ) (Kp : ℝ)
    (hKp : 0 ≤ Kp) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      r ≤ 1 ∧ L * r * Real.exp (Kp * r) ≤ 1 / 2 ∧ (Rb + Mf) * r ≤ δ / 4 := by
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp Kp := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp hKp
  refine ⟨min 1 (min (1 / (2 * (L * E + 1))) (δ / (4 * (Rb + Mf + 1)))), ?_, fun r hr hr0 => ?_⟩
  · have : 0 < L * E + 1 := by positivity
    have : 0 < Rb + Mf + 1 := by positivity
    positivity
  have h1 : r ≤ 1 := hr0.trans (min_le_left _ _)
  have h2 : r ≤ 1 / (2 * (L * E + 1)) := hr0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : r ≤ δ / (4 * (Rb + Mf + 1)) := hr0.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨h1, ?_, ?_⟩
  · have he : Real.exp (Kp * r) ≤ E := by
      rw [hE]; exact Real.exp_le_exp.2 (by nlinarith)
    have hLE : 0 < L * E + 1 := by positivity
    have h2' : r * (2 * (L * E + 1)) ≤ 1 := by
      rwa [le_div_iff₀ (by positivity)] at h2
    calc L * r * Real.exp (Kp * r) ≤ L * r * E := by gcongr
      _ = (L * E) * r := by ring
      _ ≤ 1 / 2 := by nlinarith [mul_nonneg hL (by linarith : (0 : ℝ) ≤ E), hr]
  · have hR1 : 0 < Rb + Mf + 1 := by positivity
    have h3' : r * (4 * (Rb + Mf + 1)) ≤ δ := by
      rwa [le_div_iff₀ (by positivity)] at h3
    nlinarith [mul_nonneg hRb hr.le, mul_nonneg hMf hr.le]

theorem compFlow_vel_grid (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∀ δ Rb Rp : ℝ, 0 < δ → 0 ≤ Rb → 0 ≤ Rp →
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      ∀ i : Fin (nG N), ∀ t ∈ Icc (0 : ℝ) Tst, ∀ r : ℝ, 0 < r → r ≤ r₀ → t + r ≤ Tst →
      ∀ b : ℝ, 0 < b → b ≤ 1 / 2 →
      ∀ x : Pos d, (∀ l, δ ≤ planeRadius q hq l x) →
      ∀ p : Pos d, (∀ l, planeRadius q hq l p ≤ Rp) →
        volume {v : Pos d | v ∈ Metric.closedBall (0 : Pos d) Rb ∧
            gridDist q hq (Ψ i t (t + r) (x, v)).1 p ≤ 2 * b} ≤
          ENNReal.ofReal (C * kerMin (((d - q : ℕ) : ℝ)) (r / b)) := by

  intro Tst hTT hTst ζ hζ δ Rb Rp hδ hRb hRp
  by_cases hT0 : 0 ≤ Tst
  swap
  · exact ⟨1, one_pos, 0, le_rfl, 0, fun N _ Ψ _ i t ht => absurd (ht.1.trans ht.2) hT0⟩
  obtain ⟨L, Mf, N₀, hUF⟩ := compForce_unif hd hs0 hs hbump hTst hT0 hζ (d - q) (orbitExcess d q s) β η lam A A'
    A'' R θ nG side hgrid hgrid0
  set Mf' : ℝ := max Mf 0 with hMf'
  have hMf0 : 0 ≤ Mf' := le_max_right _ _
  set Kp : ℝ := ((max 1 L : NNReal) : ℝ) with hKp
  have hKp0 : 0 ≤ Kp := NNReal.coe_nonneg _
  have hL0 : (0 : ℝ) ≤ L := L.2
  obtain ⟨r₀, hr₀, hr₀'⟩ := choose_r0 L Mf' Rb δ hL0 hMf0 hRb hδ Kp hKp0
  have hCx0 : 0 ≤ Rb + Mf' := by positivity
  obtain ⟨Cd, hCd⟩ : ∃ Cd : ℝ, Cd = 2 ^ d * ((32 * (Rp + 1) / δ) ^ q * 2 ^ (d - 2 * q) * (Rb + Mf') ^ q) *
      2 ^ (d - q) := ⟨_, rfl⟩
  have hCd0 : 0 ≤ Cd := by rw [hCd]; positivity
  refine ⟨r₀, hr₀, max Cd (volume (Metric.closedBall (0 : Pos d) Rb)).toReal, le_max_of_le_left hCd0, N₀,
    fun N hN Ψ hΨ i t ht r hr hrr₀ htr b hb hb2 x hx p hp => ?_⟩
  obtain ⟨hr1, hsmall, hdispr⟩ := hr₀' r hr hrr₀
  have hL : ∀ i : Fin (nG N), ∀ u ∈ Icc (0 : ℝ) Tst, LipschitzWith L (fun x => ζ x • selfForce s q hq N (side N i) x +
      compField s f₀ (gridWeight N (side N)) Ψ u x) := fun i u hu => (hUF N hN Ψ hΨ i u hu).1
  have hM : ∀ i : Fin (nG N), ∀ u ∈ Icc (0 : ℝ) Tst, ∀ x, ‖ζ x • selfForce s q hq N (side N i) x +
      compField s f₀ (gridWeight N (side N)) Ψ u x‖ ≤ Mf' := fun i u hu x =>
    ((hUF N hN Ψ hΨ i u hu).2 x).trans (le_max_left _ _)
  have hexp : ∀ v ∈ Metric.closedBall (0 : Pos d) Rb, ∀ w ∈ Metric.closedBall (0 : Pos d) Rb,
      r / 2 * ‖v - w‖ ≤ ‖(Ψ i t (t + r) (x, v)).1 - (Ψ i t (t + r) (x, w)).1‖ := fun v _ w _ => by
    have := compFlow_sep_lower hΨ hT0 hL i ht (b := t + r) (by linarith) htr (x, v) (x, w) rfl
      (by simpa only [add_sub_cancel_left] using hsmall)
    simpa only [add_sub_cancel_left] using this
  have hdisp : ∀ v ∈ Metric.closedBall (0 : Pos d) Rb, ‖(Ψ i t (t + r) (x, v)).1 - x‖ ≤ (Rb + Mf') * r :=
    fun v hv => by
    have h := compFlow_pos_disp hΨ hT0 hM i ht (b := t + r) (by linarith) htr (x, v)
    simp only [add_sub_cancel_left] at h
    have hv' : ‖v‖ ≤ Rb := by simpa using hv
    refine h.trans ?_
    have : ‖((x, v) : Phase d).2‖ = ‖v‖ := rfl
    rw [this]
    nlinarith [mul_nonneg hMf0 hr.le, mul_nonneg hMf0 (sub_nonneg.2 hr1), norm_nonneg v]
  have hvol := volume_vel_gridDist_le q hq x p (R := Rp) (δ := δ) (RV := Rb) (Cx := Rb + Mf') (r := r) (ρ := 2 * b)
    hRp hδ hx hp (by positivity) (by linarith) hr hCx0 hdispr (fun v => (Ψ i t (t + r) (x, v)).1) hexp hdisp
  have hb1 : |r / b| = r / b := abs_of_pos (by positivity)
  by_cases hrb : r ≤ b
  · have h1 : |r / b| ≤ 1 := by rw [hb1, div_le_one hb]; exact hrb
    simp only [kerMin, h1, ↓reduceIte, mul_one]
    refine (measure_mono (fun v hv => hv.1)).trans ?_
    calc volume (Metric.closedBall (0 : Pos d) Rb)
        = ENNReal.ofReal (volume (Metric.closedBall (0 : Pos d) Rb)).toReal :=
          (ENNReal.ofReal_toReal (measure_closedBall_lt_top (x := (0 : Pos d)) (r := Rb)).ne).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (le_max_right _ _)
  · have h1 : ¬ |r / b| ≤ 1 := by rw [hb1, not_le, one_lt_div hb]; exact lt_of_not_ge hrb
    simp only [kerMin, h1, ↓reduceIte]
    have hk : (r / b) ^ (-(((d - q : ℕ) : ℝ))) = (b / r) ^ (d - q) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow, inv_div]
    rw [hb1, hk]
    refine hvol.trans (ENNReal.ofReal_le_ofReal ?_)
    have e : (2 * b) ^ (d - q) * r⁻¹ ^ (d - q) = 2 ^ (d - q) * (b / r) ^ (d - q) := by
      rw [mul_pow, div_eq_mul_inv, mul_pow]; ring
    calc 2 ^ d * ((32 * (Rp + 1) / δ) ^ q * 2 ^ (d - 2 * q) * (Rb + Mf') ^ q) * (2 * b) ^ (d - q) *
          r⁻¹ ^ (d - q) = Cd * (b / r) ^ (d - q) := by rw [hCd, mul_assoc _ ((2 * b) ^ (d - q)), e]; ring
      _ ≤ _ := by gcongr; exact le_max_left _ _

end KineticRiesz.Impl.LaneT.LemEst
