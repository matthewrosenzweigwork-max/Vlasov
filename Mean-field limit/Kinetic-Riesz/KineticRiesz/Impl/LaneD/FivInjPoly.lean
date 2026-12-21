module

public import KineticRiesz.Impl.LaneG.FailEntInject
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# th:failure (iv), node Fiv5g: polynomial density bound on `N^{-J}` cubes (source l.6692-6712)

"If the inverse derivative and second derivative of the original map `F` have the respective bounds `N^a, N^b`,
choose `J > max{3, a+b} + 1`. A cube of side `N^{-J}` meeting the restricted set at `z₀` stays in the enlarged patch
... For `z, z̃` in the cube, `|F(z) - F(z̃)| ≥ |DF(z₀)(z - z̃)| - C_k N^{b-J}|z - z̃| ≥ ½ N^{-a}|z - z̃|`. Thus we have
injectivity and the inverse Jacobian is at most `(2N^a)^{2dk}` on each of `O_k(N^{2dkJ})` cubes."

Assembly of F's staged generic pieces (LaneG.FailEnt, FailEntInject):
* `map_le_of_gridCubes`: with inverse-derivative bound `c|v| ≤ |DF(z₀)v|` on the restricted set `Q`, second derivative
  `‖D²F‖ ≤ K` on an enlarged set `U` containing the `s`-neighbourhood of `Q`, and `2 K s ≤ c`, the push-forward of
  `ρ · vol` restricted to `Q` (`ρ ≤ M` on `Q`, `Q` in the sup-ball of radius `R`) is at most
  `(2⌈R/s⌉ + 1)^n · M · (c/2)^{-n}` times Lebesgue measure.
* `map_le_poly`: the source's instance `c = N^{-a}`, `s = N^{-J}`, `K = C N^b`, with `J ≥ a + b + 1` and `2C ≤ N`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.Fiv5

open MeasureTheory Set Metric
open scoped ENNReal NNReal

open KineticRiesz.Impl.LaneG.FailEnt

variable {n : ℕ}

/-- **Fiv5g (cube form).** -/
theorem map_le_of_gridCubes {U Q : Set (Fin n → ℝ)} (hQ : MeasurableSet Q) {R : ℝ}
    (hQR : Q ⊆ closedBall (0 : Fin n → ℝ) R) {s : ℝ} (hs : 0 < s)
    (hQU : ∀ z₀ ∈ Q, ∀ x, ‖x - z₀‖ ≤ s → x ∈ U)
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {F' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    {F'' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))}
    (hF : ∀ x ∈ U, HasFDerivAt F (F' x) x) (hF' : ∀ x ∈ U, HasFDerivAt F' (F'' x) x)
    {c K : ℝ} (hc : 0 < c) (hinv : ∀ z₀ ∈ Q, ∀ v, c * ‖v‖ ≤ ‖F' z₀ v‖)
    (hF'' : ∀ x ∈ U, ‖F'' x‖ ≤ K) (hsK : 2 * K * s ≤ c)
    {ρ : (Fin n → ℝ) → ℝ≥0∞} (hρ : Measurable ρ) {M : ℝ≥0} (hρM : ∀ x ∈ Q, ρ x ≤ M) :
    ((volume.withDensity ρ).restrict Q).map F ≤
      ((((2 * ⌈R / s⌉ + 1).toNat ^ n : ℕ) : ℝ≥0∞) * M * (ENNReal.ofReal ((c / 2) ^ n))⁻¹) • volume := by
  classical
  set P : (Fin n → ℤ) → Set (Fin n → ℝ) := fun z =>
    if (gridCube s z ∩ Q).Nonempty then gridCube s z else ∅ with hP
  -- on a cube meeting `Q` at `z₀`: the cube lies in `U` and `‖F' x - F' z₀‖ ≤ c/2`
  have key : ∀ z : Fin n → ℤ, (gridCube s z ∩ Q).Nonempty →
      (∀ x ∈ gridCube s z, x ∈ U) ∧ ∃ z₀ ∈ Q, ∀ x ∈ gridCube s z, ‖F' x - F' z₀‖ ≤ c / 2 := by
    intro z ⟨z₀, hz₀c, hz₀Q⟩
    have hsub : ∀ x ∈ gridCube s z, x ∈ U := fun x hx =>
      hQU z₀ hz₀Q x (norm_sub_le_of_mem_gridCube hs hx hz₀c)
    refine ⟨hsub, z₀, hz₀Q, fun x hx => ?_⟩
    have hK0 : 0 ≤ K := (norm_nonneg (F'' z₀)).trans (hF'' z₀ (hsub z₀ hz₀c))
    have hlip := (convex_gridCube s z).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := F') (f' := F'') (fun y hy => (hF' y (hsub y hy)).hasFDerivWithinAt)
      (fun y hy => hF'' y (hsub y hy)) hz₀c hx
    have hxz := norm_sub_le_of_mem_gridCube hs hx hz₀c
    calc ‖F' x - F' z₀‖ ≤ K * ‖x - z₀‖ := hlip
      _ ≤ K * s := mul_le_mul_of_nonneg_left hxz hK0
      _ ≤ c / 2 := by linarith
  have hPm : ∀ z ∈ cubeIdx s R, MeasurableSet (P z) := fun z _ => by
    simp only [hP]
    split_ifs
    · exact measurableSet_gridCube s z
    · exact MeasurableSet.empty
  have hcov : Q ⊆ ⋃ z ∈ cubeIdx s R, P z := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (subset_biUnion_gridCube (n := n) hs R (hQR hx))
    have hne : (gridCube s z ∩ Q).Nonempty := ⟨x, hxz, hx⟩
    refine mem_iUnion₂.2 ⟨z, hz, ?_⟩
    simp only [hP, hne, ↓reduceIte]
    exact hxz
  have hFP : ∀ z ∈ cubeIdx s R, ∀ x ∈ P z, HasFDerivWithinAt F (F' x) (P z) x := fun z _ x hx => by
    by_cases hne : (gridCube s z ∩ Q).Nonempty
    · simp only [hP, hne, ↓reduceIte] at hx ⊢
      exact (hF x ((key z hne).1 x hx)).hasFDerivWithinAt
    · simp only [hP, hne, ↓reduceIte] at hx
      exact absurd hx (notMem_empty x)
  have hinj : ∀ z ∈ cubeIdx s R, InjOn F (P z) := fun z hz => by
    by_cases hne : (gridCube s z ∩ Q).Nonempty
    · obtain ⟨hsub, z₀, hz₀Q, hnear⟩ := key z hne
      have hPz : P z = gridCube s z := by simp only [hP, hne, ↓reduceIte]
      have h := injOn_of_fderiv_near (convex_gridCube s z)
        (fun x hx => (hF x (hsub x hx)).hasFDerivWithinAt) (hinv z₀ hz₀Q) hnear
        (by linarith : c / 2 < c)
      rwa [hPz]
    · have hPz : P z = ∅ := by simp only [hP, hne, ↓reduceIte]
      rw [hPz]
      exact injOn_empty F
  have hdet : ∀ z ∈ cubeIdx s R, ∀ x ∈ P z, ∀ v, c / 2 * ‖v‖ ≤ ‖F' x v‖ := fun z _ x hx v => by
    by_cases hne : (gridCube s z ∩ Q).Nonempty
    · simp only [hP, hne, ↓reduceIte] at hx
      obtain ⟨-, z₀, hz₀Q, hnear⟩ := key z hne
      have h := norm_apply_ge_of_near (hinv z₀ hz₀Q) (hnear x hx) v
      linarith
    · simp only [hP, hne, ↓reduceIte] at hx
      exact absurd hx (notMem_empty x)
  have h := map_restrict_withDensity_le_of_cover volume (cubeIdx s R) hQ P hPm hcov hFP hinj
    (by linarith : (0 : ℝ) < c / 2) hdet hρ hρM
  rwa [card_cubeIdx, Module.finrank_fin_fun] at h

/-- **Fiv5g (source exponents, l.6695-6705):** inverse derivative `≤ N^a` (`N^{-a}|v| ≤ |DF(z₀)v|` on `Q`), second
derivative `≤ C N^b` on `U ⊇ (N^{-J}`-neighbourhood of `Q)`, `J ≥ a + b + 1`, `2C ≤ N`: the output subdensity is at most
`(2⌈R N^J⌉ + 1)^n · M · (2N^a)^n`. -/
theorem map_le_poly {U Q : Set (Fin n → ℝ)} (hQ : MeasurableSet Q) {R : ℝ}
    (hQR : Q ⊆ closedBall (0 : Fin n → ℝ) R) {N a b J C : ℝ} (hN : 1 ≤ N) (hJ : a + b + 1 ≤ J)
    (hC : 0 ≤ C) (hCN : 2 * C ≤ N)
    (hQU : ∀ z₀ ∈ Q, ∀ x, ‖x - z₀‖ ≤ N ^ (-J) → x ∈ U)
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {F' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    {F'' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))}
    (hF : ∀ x ∈ U, HasFDerivAt F (F' x) x) (hF' : ∀ x ∈ U, HasFDerivAt F' (F'' x) x)
    (hinv : ∀ z₀ ∈ Q, ∀ v, N ^ (-a) * ‖v‖ ≤ ‖F' z₀ v‖)
    (hF'' : ∀ x ∈ U, ‖F'' x‖ ≤ C * N ^ b)
    {ρ : (Fin n → ℝ) → ℝ≥0∞} (hρ : Measurable ρ) {M : ℝ≥0} (hρM : ∀ x ∈ Q, ρ x ≤ M) :
    ((volume.withDensity ρ).restrict Q).map F ≤
      ((((2 * ⌈R * N ^ J⌉ + 1).toNat ^ n : ℕ) : ℝ≥0∞) * M * ENNReal.ofReal ((2 * N ^ a) ^ n)) • volume := by
  have hN0 : 0 < N := by linarith
  have hs : 0 < N ^ (-J) := Real.rpow_pos_of_pos hN0 _
  have hc : 0 < N ^ (-a) := Real.rpow_pos_of_pos hN0 _
  have hsK : 2 * (C * N ^ b) * N ^ (-J) ≤ N ^ (-a) := by
    have h1 : N ^ b * N ^ (-J) ≤ N ^ (-a - 1) := by
      rw [← Real.rpow_add hN0]
      exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
    have h2 : N ^ (-a - 1) * N = N ^ (-a) := by
      rw [← Real.rpow_add_one hN0.ne']; ring_nf
    have h3 : 0 ≤ N ^ (-a - 1) := (Real.rpow_pos_of_pos hN0 _).le
    calc 2 * (C * N ^ b) * N ^ (-J) = 2 * C * (N ^ b * N ^ (-J)) := by ring
      _ ≤ 2 * C * N ^ (-a - 1) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ N * N ^ (-a - 1) := mul_le_mul_of_nonneg_right hCN h3
      _ = N ^ (-a) := by rw [mul_comm, h2]
  have h := map_le_of_gridCubes hQ hQR hs hQU hF hF' hc hinv hF'' hsK hρ hρM
  have hRs : R / N ^ (-J) = R * N ^ J := by
    rw [Real.rpow_neg hN0.le, div_inv_eq_mul]
  have hinvc : (ENNReal.ofReal ((N ^ (-a) / 2) ^ n))⁻¹ = ENNReal.ofReal ((2 * N ^ a) ^ n) := by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← inv_pow, inv_div, Real.rpow_neg hN0.le,
      div_inv_eq_mul]
  rwa [hRs, hinvc] at h

/-- **Fiv5g from F's [PKG] (FIV5_IFACES v1):** the PKG conjunction (open patch `U`, collar `Nn^{-3}`, `C²` on `U`,
inverse-derivative bound `Nn^a` on `S`, second-derivative bound `Nn^b` on `U`) with `J > 3`, `J ≥ a + b + 1`, `2 ≤ Nn`
gives the polynomial bound on the push-forward of `ρ · vol` restricted to `S`. -/
theorem map_le_of_pkg {F : (Fin n → ℝ) → (Fin n → ℝ)} {S U : Set (Fin n → ℝ)} {a b Nn : ℝ}
    (hpkg : IsOpen U ∧ S ⊆ U ∧ Metric.thickening (Nn ^ (-(3 : ℝ))) S ⊆ U ∧ ContDiffOn ℝ 2 F U ∧
      (∀ z ∈ S, ∀ v, Nn ^ (-a) * ‖v‖ ≤ ‖fderiv ℝ F z v‖) ∧
      (∀ z ∈ U, ‖iteratedFDeriv ℝ 2 F z‖ ≤ Nn ^ b))
    (hS : MeasurableSet S) {R : ℝ} (hSR : S ⊆ closedBall (0 : Fin n → ℝ) R) {J : ℝ}
    (hN : 2 ≤ Nn) (hJ3 : 3 < J) (hJ : a + b + 1 ≤ J)
    {ρ : (Fin n → ℝ) → ℝ≥0∞} (hρ : Measurable ρ) {M : ℝ≥0} (hρM : ∀ x ∈ S, ρ x ≤ M) :
    ((volume.withDensity ρ).restrict S).map F ≤
      ((((2 * ⌈R * Nn ^ J⌉ + 1).toNat ^ n : ℕ) : ℝ≥0∞) * M * ENNReal.ofReal ((2 * Nn ^ a) ^ n)) • volume := by
  obtain ⟨hU, -, hcol, hcd, hinv, hD2⟩ := hpkg
  have hN1 : 1 < Nn := by linarith
  have hN0 : 0 < Nn := by linarith
  have hcd' := (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hU).1 (by rw [one_add_one_eq_two]; exact hcd)
  have hQU : ∀ z₀ ∈ S, ∀ x, ‖x - z₀‖ ≤ Nn ^ (-J) → x ∈ U := fun z₀ hz₀ x hx => by
    have hlt : Nn ^ (-J) < Nn ^ (-(3 : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt hN1 (by linarith)
    exact hcol (Metric.mem_thickening_iff.2 ⟨z₀, hz₀, by rw [dist_eq_norm]; linarith⟩)
  refine map_le_poly hS hSR (le_of_lt hN1) hJ zero_le_one (by linarith) hQU
    (F' := fderiv ℝ F) (F'' := fderiv ℝ (fderiv ℝ F))
    (fun x hx => ((hcd.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hx)).hasFDerivAt)
    (fun x hx => ((hcd'.2.2.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)).hasFDerivAt)
    hinv (fun x hx => ?_) hρ hρM
  rw [one_mul, ← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
  exact hD2 x hx

end KineticRiesz.Impl.LaneD.Fiv5
