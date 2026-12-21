module

public import KineticRiesz.Impl.LaneA.LemEstC2Gen

/-!
# lem:est LE-9b, part 3 step and induction (author A): uniform `Lip DΨ_{t,0}` by backward short steps

Abstract form of 9b-3 (notes/LE9B_ROUTE.txt, UPDATE (R13), steps (b), (c)). `Gm r` stands for `Ψ_{i,r,0}`,
`Z t u` for `Ψ_{i,t,u}`, `V r p = (v, E_{i,r}(x))` with derivative `DV r`.
Inputs: `Gm u ∘ Z t u = Gm t`; the characteristic ODE of `Z`; `‖DGm r‖ ≤ ℓ`; `‖DV r‖ ≤ L`; and the field
`C^{1,1}` bound "`Lip DGm r ≤ X ⇒ Lip DV r ≤ A₂ + B₂ X`" at the same time `r` (from `LemEstC2Field`).
All statements are for a family of flows indexed by `κ` (the species), since `F_r` involves every species.
- `window_bound`: on `[u, u + τ]`, `Lip DGm r ≤ 2 (e₁² M_u + ℓ A₂ e₁² τ e₁)`, `e₁ = e^{L τ}`, provided
  `ℓ B₂ e₁² τ e₁ ≤ 1/2` (composition `Gm r = Gm u ∘ Z r u`, `flow_props_bwd` for `Z r u`, `absorb_iter`).
- `uniform_lip`: with `τ > 0` and `Gm 0 = id` (as a derivative statement), for all `r ∈ [0, T]`
  `Lip DGm r ≤ 2 b K (2 a)^K`, `a = e₁²`, `b = ℓ A₂ e₁² τ e₁`, `K = ⌈T/τ⌉₊` (induction over steps).
- `exists_tau`: a step `τ > 0` with `ℓ B₂ e^{2Lτ} τ e^{Lτ} ≤ 1/2`.
Constants (PRD-67 P-2): the bound uses only `ℓ, L, A₂, B₂, τ, T`. The a-priori constant `M₀` of the hypothesis
`hM₀` (per flow) is only the starting point of `absorb_iter` and does not enter the bound; `Bv` (bound of `V r 0`)
does not enter either.
-/

set_option autoImplicit false

public section

open Set Filter Topology

namespace KineticRiesz.Impl.LaneA.LemEstC2Step

open KineticRiesz.Impl.LaneA.LemEstC2Gen

/-- **Choice of the step.** -/
theorem exists_tau {ℓ B₂ L : ℝ} (hℓ : 0 ≤ ℓ) (hB₂ : 0 ≤ B₂) (hL : 0 ≤ L) :
    ∃ τ : ℝ, 0 < τ ∧ ℓ * B₂ * Real.exp (L * τ) ^ 2 * (τ * Real.exp (L * τ)) ≤ 1 / 2 := by
  set c : ℝ := (ℓ * B₂ + 1) * Real.exp L ^ 3 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨min 1 (1 / (2 * c)), lt_min one_pos (by positivity), ?_⟩
  set τ := min 1 (1 / (2 * c)) with hτ
  have hτ0 : 0 < τ := lt_min one_pos (by positivity)
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have hτc : τ ≤ 1 / (2 * c) := min_le_right _ _
  have h2c : 2 * c * τ ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hτc; linarith
  have he : Real.exp (L * τ) ≤ Real.exp L := Real.exp_le_exp.2 (by nlinarith)
  have he0 : 0 ≤ Real.exp (L * τ) := (Real.exp_pos _).le
  have he3 : Real.exp (L * τ) ^ 3 ≤ Real.exp L ^ 3 := pow_le_pow_left₀ he0 he 3
  have hlb : 0 ≤ ℓ * B₂ := mul_nonneg hℓ hB₂
  calc ℓ * B₂ * Real.exp (L * τ) ^ 2 * (τ * Real.exp (L * τ)) = ℓ * B₂ * Real.exp (L * τ) ^ 3 * τ := by ring
    _ ≤ (ℓ * B₂ + 1) * Real.exp L ^ 3 * τ := by
        gcongr
        linarith
    _ = c * τ := by rw [hc]
    _ ≤ 1 / 2 := by linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {κ : Type*}

/-- **One window**, for a family of flows indexed by `κ` (the species): the field of every member at time `r`
depends on the bound `X` for all members at time `r`. -/
theorem window_bound {T τ ℓ L A₂ B₂ Bv : ℝ} {Gm : κ → ℝ → E → E} {Z : κ → ℝ → ℝ → E → E}
    {V : κ → ℝ → E → E} {DV : κ → ℝ → E → E →L[ℝ] E} (hτ : 0 ≤ τ) (hℓ : 0 ≤ ℓ) (hL : 0 ≤ L)
    (hA₂ : 0 ≤ A₂) (hB₂ : 0 ≤ B₂) (hBv : 0 ≤ Bv)
    (hsmall : ℓ * B₂ * Real.exp (L * τ) ^ 2 * (τ * Real.exp (L * τ)) ≤ 1 / 2)
    (hcomp : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T, Gm i u ∘ Z i t u = Gm i t)
    (hZid : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ z, Z i t t z = z)
    (hZode : ∀ i z, ∀ t ∈ Icc (0 : ℝ) T, ∀ r ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun r => Z i t r z) (V i r (Z i t r z)) (Icc 0 T) r)
    (hGc : ∀ i, ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (Gm i r))
    (hGℓ : ∀ i, ∀ r ∈ Icc (0 : ℝ) T, ∀ z, ‖fderiv ℝ (Gm i r) z‖ ≤ ℓ)
    (hM₀ : ∃ M₀ : ℝ, ∀ i, ∀ r ∈ Icc (0 : ℝ) T, ∀ z z',
      ‖fderiv ℝ (Gm i r) z - fderiv ℝ (Gm i r) z'‖ ≤ M₀ * ‖z - z'‖)
    (hV : ∀ i, ∀ r ∈ Icc (0 : ℝ) T, ∀ p, HasFDerivAt (V i r) (DV i r p) p)
    (hDV : ∀ i, ∀ r ∈ Icc (0 : ℝ) T, ∀ p, ‖DV i r p‖ ≤ L)
    (hV0 : ∀ i, ∀ r ∈ Icc (0 : ℝ) T, ‖V i r 0‖ ≤ Bv)
    (hDVl : ∀ r ∈ Icc (0 : ℝ) T, ∀ X : ℝ, 0 ≤ X →
      (∀ j z z', ‖fderiv ℝ (Gm j r) z - fderiv ℝ (Gm j r) z'‖ ≤ X * ‖z - z'‖) →
      ∀ i p p', ‖DV i r p - DV i r p'‖ ≤ (A₂ + B₂ * X) * ‖p - p'‖)
    {u Mu : ℝ} (hu : u ∈ Icc (0 : ℝ) T) (hMu : 0 ≤ Mu)
    (hGu : ∀ i z z', ‖fderiv ℝ (Gm i u) z - fderiv ℝ (Gm i u) z'‖ ≤ Mu * ‖z - z'‖) :
    ∀ i, ∀ r ∈ Icc (0 : ℝ) T, u ≤ r → r ≤ u + τ → ∀ z z',
      ‖fderiv ℝ (Gm i r) z - fderiv ℝ (Gm i r) z'‖ ≤
        2 * (Real.exp (L * τ) ^ 2 * Mu + ℓ * A₂ * Real.exp (L * τ) ^ 2 * (τ * Real.exp (L * τ))) *
          ‖z - z'‖ := by
  set e₁ : ℝ := Real.exp (L * τ) with he₁
  have he₁0 : 0 ≤ e₁ := (Real.exp_pos _).le
  set ι := κ × {r : ℝ // r ∈ Icc (0 : ℝ) T ∧ u ≤ r ∧ r ≤ u + τ} × E × E
  set qf : ι → ℝ := fun j => ‖fderiv ℝ (Gm j.1 j.2.1.1) j.2.2.1 - fderiv ℝ (Gm j.1 j.2.1.1) j.2.2.2‖ with hqf
  set wf : ι → ℝ := fun j => ‖j.2.2.1 - j.2.2.2‖ with hwf
  set α : ℝ := e₁ ^ 2 * Mu + ℓ * A₂ * e₁ ^ 2 * (τ * e₁) with hα
  set β : ℝ := ℓ * B₂ * e₁ ^ 2 * (τ * e₁) with hβ
  have hα0 : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ β := by positivity
  obtain ⟨M₀, hM₀⟩ := hM₀
  have hX₀ : ∀ j, qf j ≤ M₀ * wf j := fun j => hM₀ j.1 j.2.1.1 j.2.1.2.1 j.2.2.1 j.2.2.2
  have hstep : ∀ X, (∀ j, qf j ≤ X * wf j) → ∀ j, qf j ≤ (α + β * X) * wf j := by
    intro X hPX j
    obtain ⟨i, ⟨r, hr0, hur, hru⟩, z, z'⟩ := j
    have hw0 : 0 ≤ ‖z - z'‖ := norm_nonneg _
    by_cases hXn : X < 0
    · have h1 := hPX ⟨i, ⟨r, hr0, hur, hru⟩, z, z'⟩
      simp only [hqf, hwf] at h1 ⊢
      have : X * ‖z - z'‖ ≤ (α + β * X) * ‖z - z'‖ :=
        mul_le_mul_of_nonneg_right (by nlinarith) hw0
      linarith
    push Not at hXn
    have hsub : ∀ r' ∈ Icc u r, r' ∈ Icc (0 : ℝ) T := fun r' hr' =>
      ⟨hu.1.trans hr'.1, hr'.2.trans hr0.2⟩
    have hDVl' : ∀ r' ∈ Icc u r, ∀ p p', ‖DV i r' p - DV i r' p'‖ ≤ (A₂ + B₂ * X) * ‖p - p'‖ :=
      fun r' hr' => hDVl r' (hsub r' hr') X hXn (fun j y y' =>
        hPX ⟨j, ⟨r', hsub r' hr', hr'.1, hr'.2.trans hru⟩, y, y'⟩) i
    have hZ' : ∀ y, ∀ r' ∈ Icc u r,
        HasDerivWithinAt (fun r' => Z i r r' y) (V i r' (Z i r r' y)) (Icc u r) r' := fun y r' hr' =>
      (hZode i y r hr0 r' (hsub r' hr')).mono (Icc_subset_Icc hu.1 hr0.2)
    obtain ⟨hc1, hd1, hl1⟩ := flow_props_bwd (a := u) (b := r) (τ := τ) (Z := Z i r) hur (by linarith) hL
      (by positivity : 0 ≤ A₂ + B₂ * X) hBv (fun r' hr' => hV i r' (hsub r' hr'))
      (fun r' hr' => hDV i r' (hsub r' hr')) hDVl' (fun r' hr' => hV0 i r' (hsub r' hr')) hZ'
      (fun y => hZid i r hr0 y)
    have hGud : Differentiable ℝ (Gm i u) := (hGc i u hu).differentiable one_ne_zero
    have hZd : Differentiable ℝ (Z i r u) := hc1.differentiable one_ne_zero
    have hcd := comp_deriv_lip (F := Gm i u) (G := Z i r u) (DF := fderiv ℝ (Gm i u))
      (DG := fderiv ℝ (Z i r u)) (fun x => (hGud x).hasFDerivAt) (fun x => (hZd x).hasFDerivAt) hℓ hMu
      (hGℓ i u hu) (hGu i) hd1 hl1
    have hfd : ∀ x, fderiv ℝ (Gm i r) x =
        (fderiv ℝ (Gm i u) (Z i r u x)).comp (fderiv ℝ (Z i r u) x) := by
      intro x
      have e : Gm i r = fun y => Gm i u (Z i r u y) := by
        rw [← hcomp i r hr0 u hu]; rfl
      rw [e]
      exact (hcd x x).1.fderiv
    simp only [hqf, hwf]
    rw [hfd z, hfd z']
    refine ((hcd z z').2).trans (le_of_eq ?_)
    rw [hα, hβ]
    ring
  have key := absorb_iter (q := qf) (w := wf) (fun j => norm_nonneg _) hα0 hβ0 (by rw [hβ]; exact hsmall)
    hX₀ hstep
  intro i r hr hur hru z z'
  exact key ⟨i, ⟨r, hr, hur, hru⟩, z, z'⟩

/-- **Uniform `Lip DΨ_{i,t,0}` on `[0, T]`** by induction over the windows. -/
theorem uniform_lip {T τ ℓ L A₂ B₂ Bv : ℝ} {Gm : κ → ℝ → E → E} {Z : κ → ℝ → ℝ → E → E}
    {V : κ → ℝ → E → E} {DV : κ → ℝ → E → E →L[ℝ] E} (hτ : 0 < τ) (hℓ : 0 ≤ ℓ) (hL : 0 ≤ L)
    (hA₂ : 0 ≤ A₂) (hB₂ : 0 ≤ B₂) (hBv : 0 ≤ Bv)
    (hsmall : ℓ * B₂ * Real.exp (L * τ) ^ 2 * (τ * Real.exp (L * τ)) ≤ 1 / 2)
    (hcomp : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T, Gm i u ∘ Z i t u = Gm i t)
    (hZid : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ z, Z i t t z = z)
    (hZode : ∀ i z, ∀ t ∈ Icc (0 : ℝ) T, ∀ r ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun r => Z i t r z) (V i r (Z i t r z)) (Icc 0 T) r)
    (hGc : ∀ i, ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (Gm i r))
    (hGℓ : ∀ i, ∀ r ∈ Icc (0 : ℝ) T, ∀ z, ‖fderiv ℝ (Gm i r) z‖ ≤ ℓ)
    (hM₀ : ∃ M₀ : ℝ, ∀ i, ∀ r ∈ Icc (0 : ℝ) T, ∀ z z',
      ‖fderiv ℝ (Gm i r) z - fderiv ℝ (Gm i r) z'‖ ≤ M₀ * ‖z - z'‖)
    (hV : ∀ i, ∀ r ∈ Icc (0 : ℝ) T, ∀ p, HasFDerivAt (V i r) (DV i r p) p)
    (hDV : ∀ i, ∀ r ∈ Icc (0 : ℝ) T, ∀ p, ‖DV i r p‖ ≤ L)
    (hV0 : ∀ i, ∀ r ∈ Icc (0 : ℝ) T, ‖V i r 0‖ ≤ Bv)
    (hDVl : ∀ r ∈ Icc (0 : ℝ) T, ∀ X : ℝ, 0 ≤ X →
      (∀ j z z', ‖fderiv ℝ (Gm j r) z - fderiv ℝ (Gm j r) z'‖ ≤ X * ‖z - z'‖) →
      ∀ i p p', ‖DV i r p - DV i r p'‖ ≤ (A₂ + B₂ * X) * ‖p - p'‖)
    (hG0 : ∀ i z z', fderiv ℝ (Gm i 0) z = fderiv ℝ (Gm i 0) z') :
    ∀ i, ∀ r ∈ Icc (0 : ℝ) T, ∀ z z', ‖fderiv ℝ (Gm i r) z - fderiv ℝ (Gm i r) z'‖ ≤
      (2 * (ℓ * A₂ * Real.exp (L * τ) ^ 2 * (τ * Real.exp (L * τ))) * ⌈T / τ⌉₊ *
        (2 * Real.exp (L * τ) ^ 2) ^ ⌈T / τ⌉₊) * ‖z - z'‖ := by
  set e₁ : ℝ := Real.exp (L * τ) with he₁
  have he₁1 : 1 ≤ e₁ := Real.one_le_exp (by positivity)
  set a : ℝ := e₁ ^ 2 with ha
  set b : ℝ := ℓ * A₂ * e₁ ^ 2 * (τ * e₁) with hb
  have ha1 : 1 ≤ 2 * a := by rw [ha]; nlinarith
  have hb0 : 0 ≤ b := by rw [hb]; have := hτ.le; positivity
  set g : ℕ → ℝ := fun k => 2 * b * k * (2 * a) ^ k with hg
  have hg0 : ∀ k, 0 ≤ g k := fun k => by
    simp only [hg]; have : (0 : ℝ) ≤ 2 * a := by linarith
    positivity
  have hgm : ∀ k : ℕ, g k ≤ g (k + 1) := fun k => by
    simp only [hg]
    have hp : (2 * a) ^ k ≤ (2 * a) ^ (k + 1) := pow_le_pow_right₀ ha1 (Nat.le_succ k)
    have hp0 : 0 ≤ (2 * a) ^ k := pow_nonneg (by linarith) k
    push_cast
    have h1 : (k : ℝ) * (2 * a) ^ k ≤ ((k : ℝ) + 1) * (2 * a) ^ (k + 1) := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 2 * b)
    linarith
  have hgs : ∀ k : ℕ, 2 * (a * g k + b) ≤ g (k + 1) := fun k => by
    simp only [hg]
    have hp1 : 1 ≤ (2 * a) ^ (k + 1) := one_le_pow₀ ha1
    push_cast
    have e : 2 * (a * (2 * b * k * (2 * a) ^ k) + b) = 2 * b * (k * (2 * a) ^ (k + 1) + 1) := by ring
    rw [e]
    have : (k : ℝ) * (2 * a) ^ (k + 1) + 1 ≤ ((k : ℝ) + 1) * (2 * a) ^ (k + 1) := by nlinarith
    have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 2 * b)
    linarith
  have claim : ∀ k : ℕ, ∀ r ∈ Icc (0 : ℝ) T, r ≤ k * τ → ∀ i z z',
      ‖fderiv ℝ (Gm i r) z - fderiv ℝ (Gm i r) z'‖ ≤ g k * ‖z - z'‖ := by
    intro k
    induction k with
    | zero =>
      intro r hr hrk i z z'
      have hr0 : r = 0 := le_antisymm (by simpa using hrk) hr.1
      subst hr0
      rw [hG0 i z z', sub_self, norm_zero]
      exact mul_nonneg (hg0 0) (norm_nonneg _)
    | succ k ih =>
      intro r hr hrk i z z'
      by_cases hrk' : r ≤ k * τ
      · exact (ih r hr hrk' i z z').trans (mul_le_mul_of_nonneg_right (hgm k) (norm_nonneg _))
      push Not at hrk'
      have hu : (k : ℝ) * τ ∈ Icc (0 : ℝ) T := ⟨by positivity, hrk'.le.trans hr.2⟩
      have hw := window_bound hτ.le hℓ hL hA₂ hB₂ hBv hsmall hcomp hZid hZode hGc hGℓ hM₀ hV hDV hV0
        hDVl hu (hg0 k) (ih _ hu le_rfl) i r hr hrk'.le (by push_cast at hrk; linarith) z z'
      refine hw.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact hgs k
  intro i r hr z z'
  have hK : T ≤ (⌈T / τ⌉₊ : ℝ) * τ := by
    have := Nat.le_ceil (T / τ)
    rwa [div_le_iff₀ hτ] at this
  exact claim ⌈T / τ⌉₊ r hr (hr.2.trans hK) i z z'

end KineticRiesz.Impl.LaneA.LemEstC2Step
