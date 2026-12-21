module

public import KineticRiesz.Impl.LaneD.L4Phi

/-!
# lem:local, node L4 step 3c-5 (L4Pt, part 0): the representation with a time-dependent remainder bound (lane D)

Source: proof of lem:local, l.9672-9700 and l.9745-9748. The remainder of the order-`m` B-inequality is an integral in
time. Its integrand at time `r` contains the field and flow derivatives of order `m - 1` at time `r`. These are bounded
by the Gronwall unknown at `r` (FieldQuant) and by `∫_r^t` of it (FlowDerivInt). A sup-in-time bound (as in `l4_rep`,
`l4_phi`) would break the linear Gronwall structure. So here the constant `M` of `l4_rep`/`l4_phi` is replaced by an
interval-integrable function `M r`, and `M * t` by `∫_0^t M`.

* `rep_core_int`: `rep_core` with `M r`.
* `l4_rep_int`, `l4_phi_int`: `l4_rep`, `l4_phi` with `M r`.
Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz

namespace KineticRiesz.Impl.LaneD.L4RepInt

open KineticRiesz.Impl.LaneD.JointCont KineticRiesz.Impl.LaneD.VarTop KineticRiesz.Impl.LaneD.SrcTop
  KineticRiesz.Impl.LaneD.TransTop KineticRiesz.Impl.LaneD.FlowDeriv KineticRiesz.Impl.LaneD.L4Rep
  KineticRiesz.Impl.LaneD.L4Phi

variable {d : ℕ}

/-- `rep_core` with a time-dependent bound `M r`. -/
theorem rep_core_int {ι : Type} (Fl : Finset ι) (L : Phase d →L[ℝ] ℝ) {P0 : ℝ → Phase d →L[ℝ] Phase d}
    {Sw : ℝ → Phase d} {Tc : ι → ℝ → Phase d} {t a T1 : ℝ} {M : ℝ → ℝ} {bv : Phase d}
    (hPc : Continuous P0) (hSwc : Continuous Sw) (hTcc : ∀ c, Continuous (Tc c)) (ht : 0 ≤ t)
    (hab : |a - L bv| ≤ T1) (hb : bv = -∫ r in (0 : ℝ)..t, P0 r (Sw r))
    (hM : ∀ r ∈ uIoc (0 : ℝ) t, ‖P0 r‖ * ‖Sw r - ∑ c ∈ Fl, Tc c r‖ ≤ M r)
    (hMi : IntervalIntegrable M volume 0 t) :
    |a + ∑ c ∈ Fl, ∫ r in (0 : ℝ)..t, L (P0 r (Tc c r))| ≤ T1 + ‖L‖ * ∫ r in (0 : ℝ)..t, M r := by
  have hI1 : ∀ c, IntervalIntegrable (fun r => L (P0 r (Tc c r))) volume 0 t := fun c =>
    (L.continuous.comp (hPc.clm_apply (hTcc c))).intervalIntegrable 0 t
  have hTsc : Continuous (fun r => ∑ c ∈ Fl, Tc c r) := continuous_finsetSum _ fun c _ => hTcc c
  have hI2 : IntervalIntegrable (fun r => L (P0 r (Sw r - ∑ c ∈ Fl, Tc c r))) volume 0 t :=
    (L.continuous.comp (hPc.clm_apply (hSwc.sub hTsc))).intervalIntegrable 0 t
  have hI3 : IntervalIntegrable (fun r => P0 r (Sw r)) volume 0 t :=
    (hPc.clm_apply hSwc).intervalIntegrable 0 t
  have hpt : ∀ r, L (P0 r (Sw r)) =
      L (P0 r (Sw r - ∑ c ∈ Fl, Tc c r)) + ∑ c ∈ Fl, L (P0 r (Tc c r)) := fun r => by
    rw [map_sub, map_sub, map_sum, map_sum]; abel
  have hsplit : L bv + ∑ c ∈ Fl, ∫ r in (0 : ℝ)..t, L (P0 r (Tc c r)) =
      -∫ r in (0 : ℝ)..t, L (P0 r (Sw r - ∑ c ∈ Fl, Tc c r)) := by
    rw [hb, map_neg, ← L.intervalIntegral_comp_comm hI3]
    simp_rw [hpt]
    have hI4 : IntervalIntegrable (fun r => ∑ c ∈ Fl, L (P0 r (Tc c r))) volume 0 t :=
      (continuous_finsetSum _ fun c _ => L.continuous.comp (hPc.clm_apply (hTcc c))).intervalIntegrable 0 t
    rw [intervalIntegral.integral_add hI2 hI4,
      intervalIntegral.integral_finsetSum fun c _ => hI1 c]
    abel
  have hR : ‖∫ r in (0 : ℝ)..t, L (P0 r (Sw r - ∑ c ∈ Fl, Tc c r))‖ ≤
      ∫ r in (0 : ℝ)..t, ‖L‖ * M r := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht
      (Filter.Eventually.of_forall fun r hr => ?_) (hMi.const_mul ‖L‖)
    have hr' : r ∈ uIoc (0 : ℝ) t := by rwa [uIoc_of_le ht]
    calc ‖L (P0 r (Sw r - ∑ c ∈ Fl, Tc c r))‖ ≤ ‖L‖ * ‖P0 r (Sw r - ∑ c ∈ Fl, Tc c r)‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (‖P0 r‖ * ‖Sw r - ∑ c ∈ Fl, Tc c r‖) :=
          mul_le_mul_of_nonneg_left ((P0 r).le_opNorm _) (norm_nonneg _)
      _ ≤ ‖L‖ * M r := mul_le_mul_of_nonneg_left (hM r hr') (norm_nonneg _)
  rw [intervalIntegral.integral_const_mul] at hR
  have hkey : a + ∑ c ∈ Fl, ∫ r in (0 : ℝ)..t, L (P0 r (Tc c r)) =
      (a - L bv) - ∫ r in (0 : ℝ)..t, L (P0 r (Sw r - ∑ c ∈ Fl, Tc c r)) := by
    rw [← neg_add_eq_sub (∫ r in (0 : ℝ)..t, _), ← hsplit]; ring
  rw [hkey]
  refine (abs_sub _ _).trans (add_le_add hab ?_)
  rw [← Real.norm_eq_abs]
  exact hR

/-- **L4 step 2, integral form.** `l4_rep` with a time-dependent bound `M r`. -/
theorem l4_rep_int : ∃ K1 K2 : ℝ, 0 ≤ K1 ∧ 0 ≤ K2 ∧
    ∀ {f₀ : Phase d → ℝ} {H Z : ℝ → Phase d → Phase d} {G : ℝ → Pos d → Pos d} {t : ℝ},
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ → JC H → JC Z → (∀ r p, H r p = (p.2, G r p.1)) →
    (∀ u z, fderiv ℝ (Z u) z =
      1 - ∫ r in u..t, (fderiv ℝ (H r) (Z r z)).comp (fderiv ℝ (Z r) z)) →
    0 ≤ t → ∀ (k : ℕ) (z : Phase d) {P : ℝ → ℝ → Phase d →L[ℝ] Phase d}, Continuous (uncurry P) →
    (∀ u r, P u r = 1 - ∫ s in u..r, (fderiv ℝ (H s) (Z s z)).comp (P s r)) →
    ∀ (E : Fin (k + 2) → Phase d) (M : ℝ → ℝ), IntervalIntegrable M volume 0 t →
    (∀ r ∈ uIoc (0 : ℝ) t, ‖P 0 r‖ *
      ((K2 * ∑ i ∈ Finset.range k, ((k + 1).choose (i + 1) : ℝ) *
            ‖iteratedFDeriv ℝ (i + 1) (fun y => fderiv ℝ (H r) (Z r y)) z‖ *
            ‖iteratedFDeriv ℝ (k + 1 - (i + 1)) (fderiv ℝ (Z r)) z‖ +
        (∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length ≠ k + 1),
          ‖iteratedFDeriv ℝ c.length (fderiv ℝ (G r)) (Z r z).1‖ *
            ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) (fun y => (Z r y).1) z‖) *
          ‖fderiv ℝ (Z r) z‖) * (∏ j, ‖Fin.init E j‖) * ‖E (Fin.last (k + 1))‖) ≤ M r) →
    |iteratedFDeriv ℝ (k + 2) (f₀ ∘ Z 0) z E +
        ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length = k + 1),
          ∫ r in (0 : ℝ)..t, fderiv ℝ f₀ (Z 0 z)
            (P 0 r ((0 : Pos d), iteratedFDeriv ℝ (k + 2) (G r) (Z r z).1 (aRep Z c z r E)))| ≤
      K1 * (∑ i ∈ Finset.range (k + 1), ((k + 1).choose (i + 1) : ℝ) *
        ‖iteratedFDeriv ℝ (i + 1) (fun y => fderiv ℝ f₀ (Z 0 y)) z‖ *
        ‖iteratedFDeriv ℝ (k + 1 - (i + 1)) (fderiv ℝ (Z 0)) z‖) * (∏ j, ‖E j‖) +
      ‖fderiv ℝ f₀ (Z 0 z)‖ * ∫ r in (0 : ℝ)..t, M r := by
  obtain ⟨K1, hK1, hT⟩ := transTop (X := Phase d)
  obtain ⟨K2, hK2, hS⟩ := srcTop (d := d)
  refine ⟨K1, K2, hK1, hK2, fun {f₀ H Z G t} hf₀ hH hZ hHG hvar ht k z P hP hPi E M hMi hM => ?_⟩
  have hG : JC G := jc_of_kin hH hHG
  have hZE : iteratedFDeriv ℝ (k + 2) (Z 0) z E =
      (iteratedFDeriv ℝ (k + 1) (fderiv ℝ (Z 0)) z (Fin.init E)) (E (Fin.last (k + 1))) :=
    iteratedFDeriv_succ_apply_right E
  have hDu := varTop_duhamel hH hZ hvar k z hP hPi (Fin.init E) (E (Fin.last (k + 1))) (u0 := 0) 0
    ⟨le_rfl, ht⟩
  have hTeq : ∀ r, ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length = k + 1),
      ((0 : Pos d), (c.compAlongOrderedFinpartition
        (iteratedFDeriv ℝ c.length (fderiv ℝ (G r)) (Z r z).1)
        (fun i => iteratedFDeriv ℝ (c.partSize i) (fun y => (Z r y).1) z)) (Fin.init E)
          (fderiv ℝ (Z r) z (E (Fin.last (k + 1)))).1) =
      ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length = k + 1),
        ((0 : Pos d), iteratedFDeriv ℝ (k + 2) (G r) (Z r z).1 (aRep Z c z r E)) := by
    intro r
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc' : c.length = k + 1 := (Finset.mem_filter.1 hc).2
    rw [compAlong_top_eq (G r) _ c hc', aRep_of_length Z hc' z r E]
    rfl
  have hPc : Continuous (fun r => P 0 r) := hP.comp (continuous_const.prodMk continuous_id)
  have hSwc : Continuous (fun r => (Sv H Z (k + 1) z r (Fin.init E)) (E (Fin.last (k + 1)))) :=
    (ContinuousLinearMap.apply ℝ (Phase d) (E (Fin.last (k + 1)))).continuous.comp
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + 1) => Phase d) (Phase d →L[ℝ] Phase d)
        (Fin.init E)).continuous.comp (continuous_Sv hH hZ (k + 1) z))
  have hTcc : ∀ c : OrderedFinpartition (k + 1), Continuous (fun r =>
      ((0 : Pos d), iteratedFDeriv ℝ (k + 2) (G r) (Z r z).1 (aRep Z c z r E))) := fun c =>
    continuous_topTerm_slice hZ hG c E z
  have hab : |iteratedFDeriv ℝ (k + 2) (f₀ ∘ Z 0) z E -
      fderiv ℝ f₀ (Z 0 z) (iteratedFDeriv ℝ (k + 2) (Z 0) z E)| ≤
      K1 * (∑ i ∈ Finset.range (k + 1), ((k + 1).choose (i + 1) : ℝ) *
        ‖iteratedFDeriv ℝ (i + 1) (fun y => fderiv ℝ f₀ (Z 0 y)) z‖ *
        ‖iteratedFDeriv ℝ (k + 1 - (i + 1)) (fderiv ℝ (Z 0)) z‖) * (∏ j, ‖E j‖) :=
    hT hf₀ (hZ.1 0) (k + 1) z E
  have hM' : ∀ r ∈ uIoc (0 : ℝ) t, ‖P 0 r‖ *
      ‖(Sv H Z (k + 1) z r (Fin.init E)) (E (Fin.last (k + 1))) -
        ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length = k + 1),
          ((0 : Pos d), iteratedFDeriv ℝ (k + 2) (G r) (Z r z).1 (aRep Z c z r E))‖ ≤ M r := by
    intro r hr
    rw [← hTeq r]
    exact (mul_le_mul_of_nonneg_left (hS hH hZ hHG hG.1 k z r (Fin.init E) (E (Fin.last (k + 1))))
      (norm_nonneg _)).trans (hM r hr)
  exact rep_core_int (Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length = k + 1))
    (fderiv ℝ f₀ (Z 0 z)) (P0 := fun r => P 0 r)
    (Sw := fun r => (Sv H Z (k + 1) z r (Fin.init E)) (E (Fin.last (k + 1))))
    (Tc := fun c r => ((0 : Pos d), iteratedFDeriv ℝ (k + 2) (G r) (Z r z).1 (aRep Z c z r E)))
    hPc hSwc hTcc ht hab (hZE.trans hDu) hM' hMi

/-- **L4 step 3b, integral form.** `l4_phi` with a time-dependent bound `M r`. -/
theorem l4_phi_int : ∃ K1 K2 : ℝ, 0 ≤ K1 ∧ 0 ≤ K2 ∧
    ∀ {f₀ : Phase d → ℝ} {H Z : ℝ → Phase d → Phase d} {G F : ℝ → Pos d → Pos d} {t κ : ℝ},
    (∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F r)) → (∀ r, G r = κ • F r) →
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ → JC H → JC Z → (∀ r p, H r p = (p.2, G r p.1)) →
    (∀ u z, fderiv ℝ (Z u) z =
      1 - ∫ r in u..t, (fderiv ℝ (H r) (Z r z)).comp (fderiv ℝ (Z r) z)) →
    0 ≤ t → ∀ (k : ℕ) (z : Phase d) {P : ℝ → ℝ → Phase d →L[ℝ] Phase d}, Continuous (uncurry P) →
    (∀ u r, P u r = 1 - ∫ s in u..r, (fderiv ℝ (H s) (Z s z)).comp (P s r)) →
    ∀ (E : Fin (k + 2) → Phase d) (M : ℝ → ℝ), IntervalIntegrable M volume 0 t →
    (∀ r ∈ uIoc (0 : ℝ) t, ‖P 0 r‖ *
      ((K2 * ∑ i ∈ Finset.range k, ((k + 1).choose (i + 1) : ℝ) *
            ‖iteratedFDeriv ℝ (i + 1) (fun y => fderiv ℝ (H r) (Z r y)) z‖ *
            ‖iteratedFDeriv ℝ (k + 1 - (i + 1)) (fderiv ℝ (Z r)) z‖ +
        (∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length ≠ k + 1),
          ‖iteratedFDeriv ℝ c.length (fderiv ℝ (G r)) (Z r z).1‖ *
            ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) (fun y => (Z r y).1) z‖) *
          ‖fderiv ℝ (Z r) z‖) * (∏ j, ‖Fin.init E j‖) * ‖E (Fin.last (k + 1))‖) ≤ M r) →
    |iteratedFDeriv ℝ (k + 2) (f₀ ∘ Z 0) z E +
        κ * ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length = k + 1),
          ∫ r in (0 : ℝ)..t, inner ℝ (yRep (fderiv ℝ f₀ (Z 0 z)) (P 0) r)
            (iteratedFDeriv ℝ (k + 2) (F r) (Z r z).1 (aRep Z c z r E))| ≤
      K1 * (∑ i ∈ Finset.range (k + 1), ((k + 1).choose (i + 1) : ℝ) *
        ‖iteratedFDeriv ℝ (i + 1) (fun y => fderiv ℝ f₀ (Z 0 y)) z‖ *
        ‖iteratedFDeriv ℝ (k + 1 - (i + 1)) (fderiv ℝ (Z 0)) z‖) * (∏ j, ‖E j‖) +
      ‖fderiv ℝ f₀ (Z 0 z)‖ * ∫ r in (0 : ℝ)..t, M r := by
  obtain ⟨K1, K2, hK1, hK2, hrep⟩ := l4_rep_int (d := d)
  refine ⟨K1, K2, hK1, hK2, fun {f₀ H Z G F t κ} hF hGF hf₀ hH hZ hHG hvar ht k z P hP hPi E M hMi hM => ?_⟩
  have h := hrep hf₀ hH hZ hHG hvar ht k z hP hPi E M hMi hM
  have hq : ∀ c r, ((0 : Pos d), iteratedFDeriv ℝ (k + 2) (G r) (Z r z).1 (aRep Z c z r E)) =
      ((0 : Pos d), κ • iteratedFDeriv ℝ (k + 2) (F r) (Z r z).1 (aRep Z c z r E)) := fun c r => by
    rw [hGF r, iteratedFDeriv_const_smul_apply ((hF r).contDiffAt.of_le (le_top_nat (k + 2)))]
    rfl
  simp_rw [hq] at h
  rwa [topSum_eq] at h

end KineticRiesz.Impl.LaneD.L4RepInt
