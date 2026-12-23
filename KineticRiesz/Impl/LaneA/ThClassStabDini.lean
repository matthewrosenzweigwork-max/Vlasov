module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# th:class TC-19 layer 1 (author A): upper right Dini derivatives and a touching Gronwall lemma

Source l.4834-4851: "upper differentiation of each finite sum gives
`d⁺/dt |u|_{ρ,j} ≤ |u̇|_{ρ,j} - C₀ε_n(|u|_{ρ,j+1} - |u|_{ρ,j})` also at vanishing Fourier coefficients", then
Gronwall "up to the first exit". `DiniLe f x D` says `limsup_{z↓x} slope f x z ≤ D`.

The Gronwall lemma `gronwall_touch` needs the differential inequality only where `f x ≤ M`; with
`(f 0 + η b) exp ∫₀ᵇ K < M` this replaces the first-exit argument of the source (the barrier is never touched
above `M`). The rate `K` is time dependent (the source's `C(n^R + n^{-R}Λ + ε_n)`).
-/

set_option autoImplicit false

@[expose] public section

open Filter Topology Set

namespace KineticRiesz.Impl.LaneA.ThClassStab

/-- Upper right Dini derivative bound: `limsup_{z↓x} slope f x z ≤ D`. -/
def DiniLe (f : ℝ → ℝ) (x D : ℝ) : Prop := ∀ r, D < r → ∀ᶠ z in 𝓝[>] x, slope f x z < r

theorem DiniLe.of_hasDerivWithinAt {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivWithinAt f f' (Ici x) x) :
    DiniLe f x f' := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).1 h.Ioi_of_Ici
  exact fun r hr => (tendsto_order.1 ht).2 r hr

theorem DiniLe.mono {f : ℝ → ℝ} {x D D' : ℝ} (h : DiniLe f x D) (hD : D ≤ D') : DiniLe f x D' :=
  fun r hr => h r (hD.trans_lt hr)

theorem slope_add_fun (f g : ℝ → ℝ) (x z : ℝ) :
    slope (fun t => f t + g t) x z = slope f x z + slope g x z := by
  simp only [slope_def_field]; ring

theorem DiniLe.add {f g : ℝ → ℝ} {x D E : ℝ} (hf : DiniLe f x D) (hg : DiniLe g x E) :
    DiniLe (fun t => f t + g t) x (D + E) := by
  intro r hr
  have h1 := hf (D + (r - D - E) / 2) (by linarith)
  have h2 := hg (E + (r - D - E) / 2) (by linarith)
  filter_upwards [h1, h2] with z hz1 hz2
  rw [slope_add_fun]; linarith

theorem DiniLe.const {x : ℝ} (c : ℝ) : DiniLe (fun _ => c) x 0 := by
  intro r hr
  exact Eventually.of_forall fun z => by simp only [slope_def_field, sub_self, zero_div]; exact hr

theorem DiniLe.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {x : ℝ} {D : ι → ℝ}
    (h : ∀ i ∈ s, DiniLe (f i) x (D i)) : DiniLe (fun t => ∑ i ∈ s, f i t) x (∑ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DiniLe.const (x := x) 0
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have := h1.add h2
    simpa [Finset.sum_insert ha] using this

theorem DiniLe.const_mul {f : ℝ → ℝ} {x D : ℝ} (hf : DiniLe f x D) {c : ℝ} (hc : 0 ≤ c) :
    DiniLe (fun t => c * f t) x (c * D) := by
  intro r hr
  rcases hc.eq_or_lt with h0 | hpos
  · subst h0
    exact Eventually.of_forall fun z => by
      simp only [slope_def_field, zero_mul, sub_self, zero_div]; simpa using hr
  · have h1 := hf (r / c) (by rw [lt_div_iff₀ hpos]; linarith)
    filter_upwards [h1] with z hz
    have : slope (fun t => c * f t) x z = c * slope f x z := by simp only [slope_def_field]; ring
    rw [this]
    calc c * slope f x z < c * (r / c) := mul_lt_mul_of_pos_left hz hpos
      _ = r := by field_simp

/-- The norm of a curve: `d⁺/dt ‖a‖ ≤ ‖a'‖` (also where `a` vanishes). -/
theorem DiniLe.norm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ → E} {a' : E}
    {x : ℝ} (h : HasDerivWithinAt a a' (Ici x) x) : DiniLe (fun t => ‖a t‖) x ‖a'‖ := by
  intro r hr
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).1 h.Ioi_of_Ici
  have hn := (tendsto_order.1 ht.norm).2 r hr
  filter_upwards [hn, self_mem_nhdsWithin] with z hz hzx
  have hzx' : 0 < z - x := sub_pos.2 hzx
  refine lt_of_le_of_lt ?_ hz
  rw [slope_def_field, slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hzx', div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_sub_norm_le _ _) (inv_nonneg.2 hzx'.le)

/-- Product with a differentiable nonnegative weight: `d⁺(p g) ≤ p D + g p'`. -/
theorem DiniLe.weight_mul {p g : ℝ → ℝ} {x p' D : ℝ} (hp : HasDerivWithinAt p p' (Ici x) x)
    (hp0 : ∀ z, 0 ≤ p z) (hg : DiniLe g x D) : DiniLe (fun t => p t * g t) x (p x * D + g x * p') := by
  intro r hr
  set e := r - (p x * D + g x * p') with he
  have he0 : 0 < e := by rw [he]; linarith
  set δ := e / (2 * (p x + 1)) with hδ
  have hpx := hp0 x
  have hδ0 : 0 < δ := div_pos he0 (by linarith)
  have hpδ : p x * δ < e := by
    rw [hδ, mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  have hsl := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).1 hp.Ioi_of_Ici
  have hpc : Tendsto p (𝓝[>] x) (𝓝 (p x)) :=
    (hp.continuousWithinAt.mono Ioi_subset_Ici_self).tendsto
  have hlim : Tendsto (fun z => p z * (D + δ) + g x * slope p x z) (𝓝[>] x)
      (𝓝 (p x * (D + δ) + g x * p')) :=
    (hpc.mul_const _).add (hsl.const_mul _)
  have hlt : p x * (D + δ) + g x * p' < r := by nlinarith
  filter_upwards [(tendsto_order.1 hlim).2 r hlt, hg (D + δ) (by linarith), self_mem_nhdsWithin]
    with z hz1 hz2 hzx
  have hzx' : z - x ≠ 0 := (sub_pos.2 hzx).ne'
  have hsplit : slope (fun t => p t * g t) x z = p z * slope g x z + g x * slope p x z := by
    simp only [slope_def_field]; field_simp; ring
  rw [hsplit]
  have := mul_le_mul_of_nonneg_left hz2.le (hp0 z)
  linarith

/-- **Touching Gronwall.** With `K ≥ 0` continuous, `D` an upper right Dini bound for `f` on `[0,b)` that
satisfies `D ≤ K f + η` wherever `f ≤ M`, and `(f 0 + η b) exp ∫₀ᵇ K < M`:
`f t ≤ (f 0 + η t) exp ∫₀ᵗ K` on `[0,b]`. -/
theorem gronwall_touch {f D K : ℝ → ℝ} {b η M : ℝ} (hf : ContinuousOn f (Icc 0 b))
    (hK : Continuous K) (hK0 : ∀ x, 0 ≤ K x) (hη : 0 ≤ η) (hf0 : 0 ≤ f 0)
    (hD : ∀ x ∈ Ico 0 b, DiniLe f x (D x))
    (hbd : ∀ x ∈ Ico 0 b, f x ≤ M → D x ≤ K x * f x + η)
    (hM : (f 0 + η * b) * Real.exp (∫ τ in (0 : ℝ)..b, K τ) < M) :
    ∀ t ∈ Icc 0 b, f t ≤ (f 0 + η * t) * Real.exp (∫ τ in (0 : ℝ)..t, K τ) := by
  set G : ℝ → ℝ := fun t => ∫ τ in (0 : ℝ)..t, K τ with hG
  have hGd : ∀ t, HasDerivAt G (K t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hK.intervalIntegrable _ _)
      (hK.stronglyMeasurableAtFilter _ _) hK.continuousAt
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun t => (hGd t).continuousAt
  have hG0 : ∀ t, 0 ≤ t → 0 ≤ G t := fun t ht =>
    intervalIntegral.integral_nonneg ht fun τ _ => hK0 τ
  have hGmono : ∀ t ∈ Icc 0 b, G t ≤ G b := by
    intro t ht
    have h1 : G b - G t = ∫ τ in t..b, K τ :=
      intervalIntegral.integral_interval_sub_left (hK.intervalIntegrable _ _) (hK.intervalIntegrable _ _)
    have h2 : 0 ≤ ∫ τ in t..b, K τ := intervalIntegral.integral_nonneg ht.2 fun τ _ => hK0 τ
    linarith
  -- the ε-barrier
  set Bε : ℝ → ℝ → ℝ := fun ε t => (f 0 + ε + (η + ε) * t) * Real.exp (G t) with hBε
  have key : ∀ ε, 0 < ε → Bε ε b < M → ∀ t ∈ Icc 0 b, f t ≤ Bε ε t := by
    intro ε hε hεM
    have hBd : ∀ t, HasDerivAt (Bε ε) ((η + ε) * Real.exp (G t) +
        (f 0 + ε + (η + ε) * t) * (Real.exp (G t) * K t)) t := by
      intro t
      have h1 : HasDerivAt (fun t => f 0 + ε + (η + ε) * t) (η + ε) t := by
        simpa using ((hasDerivAt_id t).const_mul (η + ε)).const_add (f 0 + ε)
      exact h1.mul (hGd t).exp
    refine image_le_of_liminf_slope_right_lt_deriv_boundary' (f' := D) hf ?_ ?_
      (hBε ▸ (Continuous.continuousOn (by fun_prop))) (fun x _ => (hBd x).hasDerivWithinAt) ?_
    · intro x hx r hr
      exact ((hD x hx) r hr).frequently
    · simp only [hBε, hG, intervalIntegral.integral_same, Real.exp_zero, mul_zero, add_zero, mul_one]
      linarith
    · intro x hx hfx
      have hxM : f x ≤ M := by
        rw [hfx]
        have hGx := hGmono x (Ico_subset_Icc_self hx)
        have hpos : 0 ≤ f 0 + ε + (η + ε) * x := by nlinarith [hx.1]
        calc Bε ε x = (f 0 + ε + (η + ε) * x) * Real.exp (G x) := rfl
          _ ≤ (f 0 + ε + (η + ε) * b) * Real.exp (G b) := by
            apply mul_le_mul _ (Real.exp_le_exp.2 hGx) (Real.exp_pos _).le
            all_goals nlinarith [mul_le_mul_of_nonneg_left hx.2.le (by linarith : (0 : ℝ) ≤ η + ε)]
          _ ≤ M := hεM.le
      have h1 := hbd x hx hxM
      have hex : 1 ≤ Real.exp (G x) := Real.one_le_exp (hG0 x hx.1)
      have hKx := hK0 x
      have : K x * f x + η < (η + ε) * Real.exp (G x) +
          (f 0 + ε + (η + ε) * x) * (Real.exp (G x) * K x) := by
        rw [hfx]
        have : K x * Bε ε x = (f 0 + ε + (η + ε) * x) * (Real.exp (G x) * K x) := by
          simp only [hBε]; ring
        rw [this]; nlinarith
      linarith
  -- pass to ε → 0
  intro t ht
  have hc : Tendsto (fun ε => Bε ε b) (𝓝[>] 0) (𝓝 ((f 0 + η * b) * Real.exp (G b))) := by
    have : Continuous (fun ε => Bε ε b) := by simp only [hBε]; fun_prop
    have h := this.tendsto 0
    simp only [hBε, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hcT : Tendsto (fun ε => Bε ε t) (𝓝[>] 0) (𝓝 ((f 0 + η * t) * Real.exp (G t))) := by
    have : Continuous (fun ε => Bε ε t) := by simp only [hBε]; fun_prop
    have h := this.tendsto 0
    simp only [hBε, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f t ≤ Bε ε t := by
    filter_upwards [(tendsto_order.1 hc).2 M hM, self_mem_nhdsWithin] with ε h1 h2
    exact key ε h2 h1 t ht
  exact ge_of_tendsto hcT hev

end KineticRiesz.Impl.LaneA.ThClassStab
