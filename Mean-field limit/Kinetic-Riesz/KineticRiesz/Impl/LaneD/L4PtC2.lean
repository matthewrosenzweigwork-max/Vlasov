module

public import KineticRiesz.Impl.LaneD.L4RepInt
public import KineticRiesz.Impl.LaneD.L4PtM

/-!
# lem:local, node L4 step 3c-5 (L4Pt-c, part 2): the pointwise remainder bound (lane D)

Source: proof of lem:local, l.9672-9700 and l.9745-9748. At one phase point `z`, the remainder
`Rest = D^m(f₀ ∘ Z₀)(z)[E] + κ Σ_c ∫_0^t ⟪y_r, D^mF_r(X_r)[a_{c,r}]⟫ dr` of the order-`m` representation (`m = k + 2`)
is bounded by `A D^{k+2} (c₁ (1 + h_Z(0)) + c₂ P_b (1 + K) ∫_0^t emark_k(h_H(r), h_Z(r)) dr`.
Here `A` bounds `D^i f₀` (`i ≤ k + 2`) at `Z₀ z`, `K` and `D^l` bound the field and flow derivatives of order `≤ k`,
and `h_H`, `h_Z` are the top-order excesses at order `k + 1`. The integrand `emark` is affine in `(h_H, h_Z)` for `k ≥ 2`
(L4PtM).
Combines `L4RepInt.l4_phi_int`, `L4PtA.tt_bound` and `L4PtM.xr_bound`. Hypotheses on arbitrary functions; no frozen
statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz

namespace KineticRiesz.Impl.LaneD.L4PtC2

open KineticRiesz.Impl.LaneD.JointCont KineticRiesz.Impl.LaneD.L4Rep KineticRiesz.Impl.LaneD.L4Phi
  KineticRiesz.Impl.LaneD.L4RepInt KineticRiesz.Impl.LaneD.L4PtA KineticRiesz.Impl.LaneD.L4PtM

variable {d : ℕ}

theorem continuous_emark (k : ℕ) {bH bZ : ℝ → ℝ} (h1 : Continuous bH) (h2 : Continuous bZ) :
    Continuous (fun r => emark k (bH r) (bZ r)) := by
  by_cases hk : k = 1
  · simp only [emark, hk, ↓reduceIte]; fun_prop
  · simp only [emark, hk, ↓reduceIte]; fun_prop

/-- **L4Pt-c, part 2.** Pointwise bound for the remainder of the order-`(k + 2)` representation. -/
theorem rest_bound (k : ℕ) (hk : 1 ≤ k) : ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
    ∀ {f₀ : Phase d → ℝ} {H Z : ℝ → Phase d → Phase d} {G F : ℝ → Pos d → Pos d} {t κ : ℝ},
    (∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F r)) → (∀ r, G r = κ • F r) →
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ → JC H → JC Z → (∀ r p, H r p = (p.2, G r p.1)) →
    (∀ u z, fderiv ℝ (Z u) z =
      1 - ∫ r in u..t, (fderiv ℝ (H r) (Z r z)).comp (fderiv ℝ (Z r) z)) →
    0 ≤ t → ∀ (z : Phase d) {P : ℝ → ℝ → Phase d →L[ℝ] Phase d}, Continuous (uncurry P) →
    (∀ u r, P u r = 1 - ∫ s in u..r, (fderiv ℝ (H s) (Z s z)).comp (P s r)) →
    ∀ (E : Fin (k + 2) → Phase d), (∀ i, ‖E i‖ ≤ 1) →
    ∀ {A K D Pb : ℝ} {bH bZ : ℝ → ℝ}, 0 ≤ A → 0 ≤ K → 1 ≤ D → 0 ≤ Pb →
    Continuous bH → Continuous bZ → (∀ r, 0 ≤ bH r) → (∀ r, 0 ≤ bZ r) →
    (∀ i, i ≤ k + 2 → ‖iteratedFDeriv ℝ i f₀ (Z 0 z)‖ ≤ A) →
    (∀ r ∈ Icc 0 t, ∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j (H r) (Z r z)‖ ≤ K) →
    (∀ r ∈ Icc 0 t, ‖iteratedFDeriv ℝ (k + 1) (H r) (Z r z)‖ ≤ K + bH r) →
    (∀ r ∈ Icc 0 t, ∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j (G r) (Z r z).1‖ ≤ K) →
    (∀ r ∈ Icc 0 t, ‖iteratedFDeriv ℝ (k + 1) (G r) (Z r z).1‖ ≤ K + bH r) →
    (∀ r ∈ Icc 0 t, ∀ l, 1 ≤ l → l ≤ k → ‖iteratedFDeriv ℝ l (Z r) z‖ ≤ D ^ l) →
    (∀ r ∈ Icc 0 t, ‖iteratedFDeriv ℝ (k + 1) (Z r) z‖ ≤ D ^ (k + 1) + bZ r) →
    (∀ r ∈ Icc 0 t, ‖P 0 r‖ ≤ Pb) →
    |iteratedFDeriv ℝ (k + 2) (f₀ ∘ Z 0) z E +
        κ * ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length = k + 1),
          ∫ r in (0 : ℝ)..t, inner ℝ (yRep (fderiv ℝ f₀ (Z 0 z)) (P 0) r)
            (iteratedFDeriv ℝ (k + 2) (F r) (Z r z).1 (aRep Z c z r E))| ≤
      A * D ^ (k + 2) * (c₁ * (1 + bZ 0) +
        c₂ * (Pb * (1 + K)) * ∫ r in (0 : ℝ)..t, emark k (bH r) (bZ r)) := by
  obtain ⟨K1, K2, hK1, hK2, hphi⟩ := l4_phi_int (d := d)
  obtain ⟨cT, hcT, htt⟩ := tt_bound (E := Phase d) (F := Phase d) k hk
  obtain ⟨cM, hcM, hxr⟩ := xr_bound (d := d) k hk K2 hK2
  refine ⟨K1 * cT, cM, mul_nonneg hK1 hcT, hcM, fun {f₀ H Z G F t κ} hF hGF hf₀ hH hZ hHG hvar ht z P hP
    hPi E hE A K D Pb bH bZ hA hK hD hPb hbHc hbZc hbH0 hbZ0 hfA hHl hHt hGl hGt hZl hZt hPbd => ?_⟩
  have h0t : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  set C0 : ℝ := Pb * (cM * (1 + K) * D ^ (k + 2)) with hC0
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hC00 : 0 ≤ C0 := by positivity
  have hMi : IntervalIntegrable (fun r => C0 * emark k (bH r) (bZ r)) volume 0 t :=
    (continuous_const.mul (continuous_emark k hbHc hbZc)).intervalIntegrable 0 t
  have hprod : (∏ j, ‖Fin.init E j‖) * ‖E (Fin.last (k + 1))‖ ≤ 1 :=
    (mul_le_mul (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => hE _) (hE _) (norm_nonneg _)
      zero_le_one).trans (le_of_eq (one_mul 1))
  have hM : ∀ r ∈ uIoc (0 : ℝ) t, ‖P 0 r‖ *
      ((K2 * ∑ i ∈ Finset.range k, ((k + 1).choose (i + 1) : ℝ) *
            ‖iteratedFDeriv ℝ (i + 1) (fun y => fderiv ℝ (H r) (Z r y)) z‖ *
            ‖iteratedFDeriv ℝ (k + 1 - (i + 1)) (fderiv ℝ (Z r)) z‖ +
        (∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length ≠ k + 1),
          ‖iteratedFDeriv ℝ c.length (fderiv ℝ (G r)) (Z r z).1‖ *
            ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) (fun y => (Z r y).1) z‖) *
          ‖fderiv ℝ (Z r) z‖) * (∏ j, ‖Fin.init E j‖) * ‖E (Fin.last (k + 1))‖) ≤
        C0 * emark k (bH r) (bZ r) := by
    intro r hr
    rw [uIoc_of_le ht] at hr
    have hr' : r ∈ Icc 0 t := ⟨hr.1.le, hr.2⟩
    have hX := hxr (hH.1 r) (hZ.1 r) z hK hD (hbH0 r) (hbZ0 r) (hHl r hr') (hHt r hr') (hGl r hr')
      (hGt r hr') (hZl r hr') (hZt r hr')
    have hX0 : 0 ≤ K2 * ∑ i ∈ Finset.range k, ((k + 1).choose (i + 1) : ℝ) *
            ‖iteratedFDeriv ℝ (i + 1) (fun y => fderiv ℝ (H r) (Z r y)) z‖ *
            ‖iteratedFDeriv ℝ (k + 1 - (i + 1)) (fderiv ℝ (Z r)) z‖ +
        (∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length ≠ k + 1),
          ‖iteratedFDeriv ℝ c.length (fderiv ℝ (G r)) (Z r z).1‖ *
            ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) (fun y => (Z r y).1) z‖) *
          ‖fderiv ℝ (Z r) z‖ :=
      add_nonneg (mul_nonneg hK2 (Finset.sum_nonneg fun i _ => by positivity))
        (mul_nonneg (Finset.sum_nonneg fun c _ => by positivity) (norm_nonneg _))
    have hPX : 0 ≤ ‖P 0 r‖ * (K2 * ∑ i ∈ Finset.range k, ((k + 1).choose (i + 1) : ℝ) *
            ‖iteratedFDeriv ℝ (i + 1) (fun y => fderiv ℝ (H r) (Z r y)) z‖ *
            ‖iteratedFDeriv ℝ (k + 1 - (i + 1)) (fderiv ℝ (Z r)) z‖ +
        (∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length ≠ k + 1),
          ‖iteratedFDeriv ℝ c.length (fderiv ℝ (G r)) (Z r z).1‖ *
            ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) (fun y => (Z r y).1) z‖) *
          ‖fderiv ℝ (Z r) z‖) := mul_nonneg (norm_nonneg _) hX0
    rw [show ∀ a b c e : ℝ, a * (b * c * e) = (a * b) * (c * e) from fun a b c e => by ring]
    refine (mul_le_of_le_one_right hPX hprod).trans ?_
    calc _ ≤ Pb * (cM * (1 + K) * D ^ (k + 2) * emark k (bH r) (bZ r)) :=
          mul_le_mul (hPbd r hr') hX hX0 hPb
      _ = C0 * emark k (bH r) (bZ r) := by rw [hC0]; ring
  have h := hphi hF hGF hf₀ hH hZ hHG hvar ht k z hP hPi E (fun r => C0 * emark k (bH r) (bZ r)) hMi hM
  refine h.trans ?_
  have hTT := htt hf₀ (hZ.1 0) z hA hD (hbZ0 0) hfA (hZl 0 h0t) (hZt 0 h0t)
  have hTT0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), ((k + 1).choose (i + 1) : ℝ) *
      ‖iteratedFDeriv ℝ (i + 1) (fun y => fderiv ℝ f₀ (Z 0 y)) z‖ *
      ‖iteratedFDeriv ℝ (k + 1 - (i + 1)) (fderiv ℝ (Z 0)) z‖ := Finset.sum_nonneg fun i _ => by positivity
  have hE1 : ∏ j, ‖E j‖ ≤ 1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => hE _
  have hfd : ‖fderiv ℝ f₀ (Z 0 z)‖ ≤ A := by
    rw [← norm_iteratedFDeriv_one]; exact hfA 1 (by omega)
  have hI0 : 0 ≤ ∫ r in (0 : ℝ)..t, emark k (bH r) (bZ r) :=
    intervalIntegral.integral_nonneg ht fun r _ => zero_le_one.trans (one_le_emark (hbH0 r) (hbZ0 r))
  rw [intervalIntegral.integral_const_mul]
  calc _ ≤ K1 * (cT * A * D ^ (k + 2) * (1 + bZ 0)) * 1 +
        A * (C0 * ∫ r in (0 : ℝ)..t, emark k (bH r) (bZ r)) := by
        refine add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hTT hK1) hE1
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by have := hbZ0 0; positivity))
          (mul_le_mul_of_nonneg_right hfd (mul_nonneg hC00 hI0))
    _ = _ := by rw [hC0]; ring

end KineticRiesz.Impl.LaneD.L4PtC2
