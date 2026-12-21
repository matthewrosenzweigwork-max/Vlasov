module

public import KineticRiesz.Impl.LaneH.RemStab.IndExt
public import KineticRiesz.Impl.LaneD.ABound

/-! # Lane H checked helper: rem:stability node RS4, part e1 (phase bounds on a window)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (rem:stability), D (uses D's FlowDeriv/ABound).
Source: rem:stability l.9852-9853 ("On the next, the initial phase derivatives of any order `j` are available from the
preceding estimate at order `j + 1`").
* `win_phase`: on a window `[0, T']`, `T' ≤ T`, of a perturbed member (hypotheses of `l4_ind_ext`), weighted density
  bounds of orders `1..m+1` and a weighted data bound of order `≤ m` give a weighted phase bound of order `≤ m` of
  `fe t` for every `t` in the window. The constant depends only on `(s, d, T, Kκ, CX, C, A₀, m)`.
  Route: `fe t = f₀ ∘ Yi t`; the field bounds of orders `≤ m` (`field_le_ext`) bound the flow derivatives
  (D's `flowDeriv_bound`) and the weight (D's `one_add_norm_le_backward`); then D's `norm_iteratedFDeriv_transport_le`.
Hypotheses on arbitrary functions; no frozen statement. -/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz Real

namespace KineticRiesz.Impl.LaneH.RemStab

open KineticRiesz.Impl.LaneD.JointCont KineticRiesz.Impl.LaneD.L4PtM
  KineticRiesz.Impl.LaneD.L4Member KineticRiesz.Impl.LaneD.L4Mol KineticRiesz.Impl.LaneD.L4Dens
  KineticRiesz.Impl.LaneD.L4Step KineticRiesz.Impl.LaneD.CoordExp KineticRiesz.Impl.LaneD.FieldConv
  KineticRiesz.Impl.LaneD.FieldPackage KineticRiesz.LaneA.LocalFlow KineticRiesz.LaneA.LocalUniq
  KineticRiesz.Impl.LaneD.L4Field KineticRiesz.Impl.LaneD.L4Wt KineticRiesz.Impl.LaneD.L4Flow
  KineticRiesz.Impl.LaneD.FlowDeriv KineticRiesz.Impl.LaneD.L4JC KineticRiesz.Impl.LaneD.L4Ind
  KineticRiesz.Impl.LaneD.ABound

variable {d : ℕ}

/-- **RS4-e1.** Weighted phase bounds of order `≤ m` at every time of a window, from the density bounds of orders
`1..m+1` and the data bound of order `≤ m`. -/
theorem win_phase {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {T Kκ CX A₀ C : ℝ} (hT : 0 ≤ T)
    (hKκ : 0 ≤ Kκ) (hCX : 0 ≤ CX) (hA₀ : 0 ≤ A₀) (m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {T' : ℝ}, 0 ≤ T' → T' ≤ T →
    ∀ {f₀ : Phase d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f₀ z‖ ≤ C) →
      (∀ i, i ≤ m → ∀ y, ‖iteratedFDeriv ℝ i f₀ y‖ ≤
        A₀ * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)))) →
    ∀ {κ : ℝ} {fe : ℝ → Phase d → ℝ} {X : ℝ → Pos d → Pos d},
      (∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fe r)) →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ r z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fe r) z‖ ≤ C) →
      JC (fun r => rieszFieldSmooth s (fe r)) → JC X →
      (∀ j : ℕ, ∃ C : ℝ, ∀ r x, ‖iteratedFDeriv ℝ j (X r) x‖ ≤ C) →
    ∀ {Φ : ℝ → Phase d → Phase d}, Continuous (fun p : ℝ × Phase d => Φ p.1 p.2) →
      (∀ t z, Φ t z = z + ∫ u in (0 : ℝ)..t,
        ((Φ u z).2, κ • rieszFieldSmooth s (fe u) (Φ u z).1 + X u (Φ u z).1)) →
    ∀ {Yi : ℝ → Phase d → Phase d}, (∀ t, LeftInverse (Yi t) (Φ t) ∧ RightInverse (Yi t) (Φ t)) →
      (∀ r ∈ Icc 0 T', ∀ z, fe r (Φ r z) = f₀ z) → |κ| ≤ Kκ →
      (∀ r ∈ Icc 0 T', ∀ j, j ≤ m → ∀ y, ‖iteratedFDeriv ℝ j (X r) y‖ ≤ CX) →
      (∀ r ∈ Icc 0 T', ∀ j, 1 ≤ j → j ≤ m + 1 → wq ((d + 2 : ℕ) : ℝ) j (spatialDensity (fe r)) ≤ C) →
      ∀ t ∈ Icc 0 T', ∀ i, i ≤ m → ∀ y, ‖iteratedFDeriv ℝ i (fe t) y‖ ≤
        A * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))) := by
  obtain ⟨KF, hKF, hfield⟩ := field_le_ext (d := d) hs
  set C' : ℝ := max C 0 with hC'
  have hC0 : 0 ≤ C' := le_max_right _ _
  set Fb : ℝ := KF * (((d : ℝ) + 1) ^ (m + 1) * C') with hFb
  have hFb0 : 0 ≤ Fb := by positivity
  set a : ℝ := Kκ * Fb + CX with ha
  have ha0 : 0 ≤ a := by positivity
  set K : ℝ := 1 + a with hK
  obtain ⟨D, hD1, hDb⟩ := flowDeriv_bound (B := Phase d) (S := K * T) (by positivity) m
  set Wb : ℝ := (1 + T) * (1 + a * T) with hWb
  have hWb0 : 0 < Wb := mul_pos (by linarith) (by have := mul_nonneg ha0 hT; linarith)
  set L : ℝ := ((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1) with hL
  have hL0 : 0 ≤ L := by positivity
  have hD0 : 0 ≤ D := by linarith
  set A : ℝ := (m.factorial : ℝ) * D ^ m * (A₀ * Wb ^ L) with hA
  refine ⟨A, by positivity, fun {T'} hT'0 hT'T {f₀} hg hgd hgb {κ fe X} hfes hfed hFJ hXJ hXb {Φ} hΦc hΦ
    {Yi} hinv hfe hκ hXk hQ t ht i hi y => ?_⟩
  obtain ⟨h0, hJH, hJY, hsmY, hDY, hwq⟩ := ext_setup hs hT'0 hg hgd hfes hfed hFJ hXJ hXb hΦc hΦ hinv hfe
  set F : ℝ → Pos d → Pos d := fun r => rieszFieldSmooth s (fe r) with hFdef
  set G : ℝ → Pos d → Pos d := fun r y => κ • F r y + X r y with hGdef
  have hfed' : ∀ r, ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fe r) z‖ ≤ C :=
    fun r k L => (hfed k L).imp fun C hC z => hC r z
  have hFs : ∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F r) := fun r => contDiff_rieszFieldSmooth hs hfes hfed r
  have hXs : ∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (X r) := hXJ.1
  have hGJ : IsJC G := isJC_add (isJC_smul_fun continuous_const ⟨hFJ.1, hFJ.2⟩) ⟨hXJ.1, hXJ.2⟩
  set H : ℝ → Phase d → Phase d := fun r (p : Phase d) => (p.2, G r p.1) with hHdef
  have hHk : ∀ r j p, 1 ≤ j → ‖iteratedFDeriv ℝ j (H r) p‖ ≤ 1 + ‖iteratedFDeriv ℝ j (G r) p.1‖ :=
    fun r j p hj => by
      have h := KineticRiesz.Impl.LaneA.kin_iteratedFDeriv_le (hGJ.1 r) 1 hj p
      simpa only [one_smul, abs_one, one_mul] using h
  have hFl : ∀ r ∈ Icc 0 T', ∀ j, j ≤ m → ∀ x, ‖iteratedFDeriv ℝ j (F r) x‖ ≤ Fb := by
    intro r hr j hj x
    refine (hfield (hfes r) (hfed' r) j C' hC0 (fun I y => ?_) x).trans ?_
    · refine ((hwq (j + 1)).2 r hr I y).trans ?_
      exact mul_le_mul_of_nonneg_right ((hQ r hr (j + 1) (by omega) (by omega)).trans (le_max_left _ _))
        (by positivity)
    · have := pow_le_pow_succ (d := d) hj
      calc KF * ((d : ℝ) ^ (j + 1) * C') = KF * C' * (d : ℝ) ^ (j + 1) := by ring
        _ ≤ KF * C' * ((d : ℝ) + 1) ^ (m + 1) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = Fb := by rw [hFb]; ring
  have hGl : ∀ r ∈ Icc 0 T', ∀ j, j ≤ m → ∀ x, ‖iteratedFDeriv ℝ j (G r) x‖ ≤ a := fun r hr j hj x =>
    (norm_iteratedFDeriv_smul_add_le (hFs r) (hXs r) κ j x).trans
      (add_le_add (mul_le_mul hκ (hFl r hr j hj x) (norm_nonneg _) hKκ) (hXk r hr j hj x))
  have hJG : JC G := ⟨hGJ.1, hGJ.2⟩
  have htT : t ≤ T := ht.2.trans hT'T
  -- weight
  have hwt : ∀ z, 1 + ‖z‖ ≤ Wb * (1 + ‖Yi t z‖) := by
    intro z
    have h := one_add_norm_le_backward (G := G) (JC.continuous hJG) hΦc hΦ
      (fun r => (hinv r).2) ht.1 (a := a)
      (fun σ' hσ' x => by
        have := hGl σ' ⟨hσ'.1, hσ'.2.trans ht.2⟩ 0 (by omega) x
        rwa [norm_iteratedFDeriv_zero] at this) z
    rw [h0, id] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact weight_mono ht.1 htT ha0
  -- flow derivatives of the backward map
  obtain ⟨hJZ, hvar, -⟩ := l4_flow hJH hJY hinv hsmY hDY t
  have hHb : ∀ r ∈ Icc 0 t, ∀ y j, 1 ≤ j → j ≤ m → ‖iteratedFDeriv ℝ j (H r) y‖ ≤ K :=
    fun r hr y j hj1 hjm =>
      (hHk r j y hj1).trans (by linarith [hGl r ⟨hr.1, hr.2.trans ht.2⟩ j hjm y.1, hK])
  have hYt : ∀ l, 1 ≤ l → l ≤ i → ∀ z, ‖iteratedFDeriv ℝ l (Yi t) z‖ ≤ D ^ l := fun l hl1 hl z => by
    have := hDb _ _ t 0 K hJH hJZ hvar (by linarith)
      (by rw [sub_zero]; exact mul_le_mul_of_nonneg_left htT (by linarith)) hHb 0 ⟨le_rfl, ht.1⟩ z l hl1
      (hl.trans hi)
    rwa [h0] at this
  have hfet : fe t = f₀ ∘ Yi t := funext fun w => by
    rw [Function.comp_apply, ← hfe t ht (Yi t w), (hinv t).2 w]
  rw [hfet]
  have h := norm_iteratedFDeriv_transport_le hg (hsmY t).2 hA₀ hWb0 hL0 (n := i)
    (fun i' hi' y' => hgb i' (hi'.trans hi) y') hYt hwt y
  refine h.trans ?_
  have hw : 0 ≤ (1 + ‖y‖) ^ (-L) := by positivity
  have hf : (i.factorial : ℝ) ≤ m.factorial := Nat.cast_le.2 (Nat.factorial_le hi)
  have hDp : D ^ i ≤ D ^ m := pow_le_pow_right₀ hD1 hi
  calc (i.factorial : ℝ) * (A₀ * Wb ^ L * (1 + ‖y‖) ^ (-L)) * D ^ i
      = (i.factorial : ℝ) * D ^ i * (A₀ * Wb ^ L * (1 + ‖y‖) ^ (-L)) := by ring
    _ ≤ (m.factorial : ℝ) * D ^ m * (A₀ * Wb ^ L * (1 + ‖y‖) ^ (-L)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hf hDp (by positivity) (by positivity)) (by positivity)
    _ = A * (1 + ‖y‖) ^ (-L) := by rw [hA]; ring

end KineticRiesz.Impl.LaneH.RemStab
