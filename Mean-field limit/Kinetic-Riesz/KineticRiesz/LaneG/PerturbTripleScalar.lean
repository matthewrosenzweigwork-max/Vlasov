module

public import KineticRiesz.LaneG.PerturbForce
public import KineticRiesz.LaneG.GroupOrbit

/-!
# lem:perturb, sec:triple#asymptotics (scalar part). Author Lane H, for Lane G's provider.

Three repelling particles on the line (`d = 1`, `0 < s`, unit coupling), ordered `x₀ < x₁ < x₂`, with
gaps `g₁ = x₁ - x₀`, `g₂ = x₂ - x₁` bounded below by `c₀` and velocities bounded by `V` (both from the
energy, in `PerturbTriple`). Starting near `(-1, 0, 1)` at rest, both gaps are `≥ c (1 + |t|)` for all `t`.

Route (PRD proposal, see handback): the sum `S = g₁ + g₂` has `S'' ≥ 4 S^{-s-1} > 0`, hence grows linearly;
the asymmetry `D = g₁ - g₂` has `D'' = 3 (g₁^{-s-1} - g₂^{-s-1})`; Gronwall on `[0, T]`, then a bootstrap on
`[T, ∞)` with the integrable tail `∫ (1+v)^{-s-1}`; time reversal for `t < 0`.
-/

set_option autoImplicit false

public section

noncomputable section

namespace KineticRiesz.Impl.LaneG.Perturb

open Set Filter Topology

/-! ### Calculus helpers -/

/-- comparison of increments from a comparison of derivatives on the open interval -/
theorem tri_sub_le {f G f' G' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hG : ∀ t ∈ Icc a b, HasDerivAt G (G' t) t)
    (h : ∀ t ∈ Ioo a b, f' t ≤ G' t) : f b - f a ≤ G b - G a := by
  have hm : MonotoneOn (fun t => G t - f t) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
    · intro t ht; exact ((hG t ht).sub (hf t ht)).continuousAt.continuousWithinAt
    · rw [interior_Icc]; intro t ht
      exact ((hG t (Ioo_subset_Icc_self ht)).sub
        (hf t (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro t ht
      rw [show (fun t => G t - f t) = G - f from rfl,
        ((hG t (Ioo_subset_Icc_self ht)).sub (hf t (Ioo_subset_Icc_self ht))).deriv]
      linarith [h t ht]
  have := hm ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simp only at this
  linarith

theorem tri_sub_le_lin {f f' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (h : ∀ t ∈ Ioo a b, f' t ≤ c) :
    f b - f a ≤ c * (b - a) := by
  have := tri_sub_le (G := fun t => c * t) (G' := fun _ => c) hab hf
    (fun t _ => by simpa using (hasDerivAt_id t).const_mul c) h
  linarith

theorem tri_lin_le_sub {f f' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (h : ∀ t ∈ Ioo a b, c ≤ f' t) :
    c * (b - a) ≤ f b - f a := by
  have := tri_sub_le (f := fun t => c * t) (f' := fun _ => c) hab
    (fun t _ => by simpa using (hasDerivAt_id t).const_mul c) hf h
  linarith

/-- `|a^{-p} - b^{-p}| ≤ p μ^{-p-1} |a - b|` for `a, b ≥ μ > 0` -/
theorem tri_rpow_diff {p a b μ : ℝ} (hp : 0 ≤ p) (hμ : 0 < μ) (ha : μ ≤ a) (hb : μ ≤ b) :
    |a ^ (-p) - b ^ (-p)| ≤ p * μ ^ (-p - 1) * |a - b| := by
  rcases le_total b a with h | h
  · have h1 := KineticRiesz.Impl.LaneG.Perturb.rpow_neg_sub_le hp (hμ.trans_le hb) h
    have h2 : b ^ (-p - 1) ≤ μ ^ (-p - 1) := Real.rpow_le_rpow_of_nonpos hμ hb (by linarith)
    have h3 : a ^ (-p) ≤ b ^ (-p) := Real.rpow_le_rpow_of_nonpos (hμ.trans_le hb) h (by linarith)
    rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ b ^ (-p) - a ^ (-p)),
      abs_of_nonneg (by linarith : 0 ≤ a - b)]
    calc b ^ (-p) - a ^ (-p) ≤ p * (a - b) * b ^ (-p - 1) := h1
      _ ≤ p * (a - b) * μ ^ (-p - 1) := by
          have : 0 ≤ p * (a - b) := mul_nonneg hp (by linarith)
          exact mul_le_mul_of_nonneg_left h2 this
      _ = _ := by ring
  · have h1 := KineticRiesz.Impl.LaneG.Perturb.rpow_neg_sub_le hp (hμ.trans_le ha) h
    have h2 : a ^ (-p - 1) ≤ μ ^ (-p - 1) := Real.rpow_le_rpow_of_nonpos hμ ha (by linarith)
    have h3 : b ^ (-p) ≤ a ^ (-p) := Real.rpow_le_rpow_of_nonpos (hμ.trans_le ha) h (by linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ a ^ (-p) - b ^ (-p)), abs_sub_comm,
      abs_of_nonneg (by linarith : 0 ≤ b - a)]
    calc a ^ (-p) - b ^ (-p) ≤ p * (b - a) * a ^ (-p - 1) := h1
      _ ≤ p * (b - a) * μ ^ (-p - 1) := by
          have : 0 ≤ p * (b - a) := mul_nonneg hp (by linarith)
          exact mul_le_mul_of_nonneg_left h2 this
      _ = _ := by ring

/-! ### Step A: linear growth of the outer distance `S = x₂ - x₀` -/

theorem tri_sum_growth {s V ε c0 : ℝ} (hs : 0 < s) (hc0 : 0 < c0) (hV : 0 ≤ V)
    {S σ σd : ℝ → ℝ} (hS : ∀ t, HasDerivAt S (σ t) t) (hσ : ∀ t, HasDerivAt σ (σd t) t)
    (hσd : ∀ t, 4 * S t ^ (-(s + 1)) ≤ σd t) (hSlow : ∀ t, 2 * c0 ≤ S t)
    (hσV : ∀ t, |σ t| ≤ 2 * V) (hS0 : S 0 ≤ 3) (hσ0 : -(2 * ε) ≤ σ 0)
    (hε : ε ≤ (3 + 2 * V) ^ (-(s + 1))) :
    ∀ t, 0 ≤ t → min c0 (2 * (3 + 2 * V) ^ (-(s + 1))) * (1 + t) ≤ S t := by
  set κh := 2 * (3 + 2 * V) ^ (-(s + 1)) with hκh
  have hW : 0 < 3 + 2 * V := by linarith
  have hWq : 0 < (3 + 2 * V) ^ (-(s + 1)) := Real.rpow_pos_of_pos hW _
  have hSpos : ∀ t, 0 < S t := fun t => by linarith [hSlow t]
  have hσd0 : ∀ t, 0 ≤ σd t := fun t => by
    have := Real.rpow_nonneg (hSpos t).le (-(s + 1)); linarith [hσd t]
  -- `S ≤ 3 + 2V` on `[0, 1]`
  have hSup : ∀ t ∈ Icc (0 : ℝ) 1, S t ≤ 3 + 2 * V := by
    intro t ht
    have := tri_sub_le_lin (c := 2 * V) ht.1 (fun u _ => hS u)
      (fun u _ => (abs_le.1 (hσV u)).2)
    nlinarith [ht.2]
  -- `σ 1 - σ 0 ≥ 2 κh`
  have hσ1 : 2 * κh * (1 - 0) ≤ σ 1 - σ 0 := by
    refine tri_lin_le_sub zero_le_one (fun u _ => hσ u) fun u hu => ?_
    have h1 := Real.rpow_le_rpow_of_nonpos (hSpos u) (hSup u (Ioo_subset_Icc_self hu))
      (by linarith : -(s + 1) ≤ 0)
    linarith [hσd u]
  have hσκ : κh ≤ σ 1 := by linarith
  -- `σ` is nondecreasing
  have hσmono : ∀ t, 1 ≤ t → σ 1 ≤ σ t := fun t ht => by
    have := tri_lin_le_sub (c := 0) ht (fun u _ => hσ u) fun u _ => hσd0 u
    linarith
  intro t ht
  have hm1 : min c0 κh ≤ c0 := min_le_left _ _
  have hm2 : min c0 κh ≤ κh := min_le_right _ _
  have hm0 : 0 ≤ min c0 κh := le_min hc0.le (by positivity)
  rcases le_total t 1 with h1 | h1
  · nlinarith [hSlow t]
  · have hgrow := tri_lin_le_sub (c := κh) h1 (fun u _ => hS u)
      fun u hu => hσκ.trans (hσmono u hu.1.le)
    have : min c0 κh * (t - 1) ≤ κh * (t - 1) := mul_le_mul_of_nonneg_right hm2 (by linarith)
    nlinarith [hSlow 1]

/-! ### Step B: Gronwall for the asymmetry on `[0, T]` -/

theorem tri_gronwall {Λ0 T : ℝ} (hT : 0 ≤ T) {D η ηd : ℝ → ℝ}
    (hD : ∀ t, HasDerivAt D (η t) t) (hη : ∀ t, HasDerivAt η (ηd t) t)
    (hηd : ∀ t, |ηd t| ≤ Λ0 * |D t|) :
    ∀ t ∈ Icc 0 T, |D t| ≤ max |D 0| |η 0| * Real.exp (max 1 Λ0 * T) ∧
      |η t| ≤ max |D 0| |η 0| * Real.exp (max 1 Λ0 * T) := by
  set Λ := max 1 Λ0 with hΛ
  have hΛ1 : 1 ≤ Λ := le_max_left _ _
  have hΛ2 : Λ0 ≤ Λ := le_max_right _ _
  have hu : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun t => (D t, η t)) (η t, ηd t) (Icc 0 T) t :=
    fun t _ => ((hD t).prodMk (hη t)).hasDerivWithinAt
  have hbd : ∀ t ∈ Icc (0 : ℝ) T, ‖((η t, ηd t) : ℝ × ℝ)‖ ≤ 0 + Λ * ‖((D t, η t) : ℝ × ℝ)‖ := by
    intro t _
    rw [Prod.norm_def, Prod.norm_def]
    simp only [Real.norm_eq_abs, zero_add]
    have hm := le_max_left |D t| |η t|
    have hm' := le_max_right |D t| |η t|
    have h0 : 0 ≤ max |D t| |η t| := le_trans (abs_nonneg _) hm
    refine max_le ?_ ?_
    · nlinarith
    · calc |ηd t| ≤ Λ0 * |D t| := hηd t
        _ ≤ Λ * max |D t| |η t| := mul_le_mul hΛ2 hm (abs_nonneg _) (by linarith)
  intro t ht
  have h := KineticRiesz.LaneG.norm_le_of_linear_growth (u := fun t => (D t, η t))
    (u' := fun t => (η t, ηd t)) (a := 0) (b := T) (T := T) le_rfl hT (by linarith) le_rfl le_rfl
    (by linarith) hu hbd t ht
  simp only [Prod.norm_def, Real.norm_eq_abs, zero_div, add_zero] at h
  exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

/-! ### Step C: the bootstrap on `[T, ∞)` -/

theorem tri_boot_step {s m W T t : ℝ} (hs : 0 < s) (hm : 0 < m) (hT : 0 ≤ T) (hTt : T ≤ t)
    {g1 g2 D η : ℝ → ℝ} (hD : ∀ t, HasDerivAt D (η t) t)
    (hη : ∀ t, HasDerivAt η (3 * (g1 t ^ (-(s + 1)) - g2 t ^ (-(s + 1)))) t)
    (hDdef : ∀ t, D t = g1 t - g2 t) (hS : m * (1 + t) ≤ g1 t + g2 t)
    (hSup : ∀ v, 0 ≤ v → g1 v + g2 v ≤ W * (1 + v)) (hpos : ∀ v, 0 < g1 v ∧ 0 < g2 v)
    (htail : 3 * (s + 1) * W * (m / 4) ^ (-(s + 1) - 1) * (1 + T) ^ (-s) / s ≤ m / 8)
    (hDT : |D T| ≤ m / 8) (hηT : |η T| ≤ m / 8)
    (hboot : ∀ v ∈ Ioo T t, m / 4 * (1 + v) < g1 v ∧ m / 4 * (1 + v) < g2 v) :
    3 * m / 8 * (1 + t) ≤ g1 t ∧ 3 * m / 8 * (1 + t) ≤ g2 t := by
  set Γ := 3 * (s + 1) * W * (m / 4) ^ (-(s + 1) - 1) with hΓ
  have hm4 : 0 < m / 4 := by positivity
  have hm4e : 0 ≤ (m / 4) ^ (-(s + 1) - 1) := Real.rpow_nonneg hm4.le _
  -- (a) the asymmetry force decays like `(1+v)^{-(s+1)}` under the bootstrap
  have hηd : ∀ v ∈ Ioo T t, |3 * (g1 v ^ (-(s + 1)) - g2 v ^ (-(s + 1)))| ≤
      Γ * (1 + v) ^ (-(s + 1)) := by
    intro v hv
    have hv0 : 0 < 1 + v := by linarith [hv.1]
    obtain ⟨hb1, hb2⟩ := hboot v hv
    have hμ : 0 < m / 4 * (1 + v) := by positivity
    have hdiff := tri_rpow_diff (p := s + 1) (by linarith) hμ hb1.le hb2.le
    have hg := hpos v
    have hgg : |g1 v - g2 v| ≤ W * (1 + v) := by
      rw [abs_le]; constructor <;> linarith [hSup v (by linarith [hv.1])]
    have hsplit : (m / 4 * (1 + v)) ^ (-(s + 1) - 1) =
        (m / 4) ^ (-(s + 1) - 1) * (1 + v) ^ (-(s + 1) - 1) := Real.mul_rpow hm4.le hv0.le
    have hpow : (1 + v) ^ (-(s + 1) - 1) * (1 + v) = (1 + v) ^ (-(s + 1)) := by
      rw [← Real.rpow_add_one hv0.ne']; congr 1; ring
    have hW0 : 0 ≤ W := by
      have := hSup v (by linarith [hv.1]); nlinarith
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have he : 0 ≤ (1 + v) ^ (-(s + 1) - 1) := Real.rpow_nonneg hv0.le _
    calc 3 * |g1 v ^ (-(s + 1)) - g2 v ^ (-(s + 1))|
        ≤ 3 * ((s + 1) * (m / 4 * (1 + v)) ^ (-(s + 1) - 1) * |g1 v - g2 v|) := by linarith
      _ ≤ 3 * ((s + 1) * (m / 4 * (1 + v)) ^ (-(s + 1) - 1) * (W * (1 + v))) := by
          gcongr
      _ = Γ * ((1 + v) ^ (-(s + 1) - 1) * (1 + v)) := by rw [hsplit, hΓ]; ring
      _ = Γ * (1 + v) ^ (-(s + 1)) := by rw [hpow]
  -- (b) `|η| ≤ m/4` on `[T, t]`
  set G : ℝ → ℝ := fun v => -(Γ / s) * (1 + v) ^ (-s) with hG
  have hGd : ∀ v ∈ Icc T t, HasDerivAt G (Γ * (1 + v) ^ (-(s + 1))) v := by
    intro v hv
    have hv0 : 0 < 1 + v := by linarith [hv.1]
    have h1 := (((hasDerivAt_id v).const_add 1).rpow_const (p := -s) (Or.inl hv0.ne')).const_mul
      (-(Γ / s))
    refine h1.congr_deriv ?_
    show -(Γ / s) * (1 * -s * (1 + v) ^ (-s - 1)) = _
    have : (1 + v) ^ (-s - 1) = (1 + v) ^ (-(s + 1)) := by congr 1; ring
    rw [this]; field_simp
  have hGT : ∀ w ∈ Icc T t, G w - G T ≤ Γ * (1 + T) ^ (-s) / s := by
    intro w hw
    have hw0 : 0 ≤ (1 + w) ^ (-s) := Real.rpow_nonneg (by linarith [hw.1]) _
    have hΓ0 : 0 ≤ Γ := by
      have := hSup T hT
      have hW0 : 0 ≤ W := by nlinarith [hpos T]
      rw [hΓ]; positivity
    show -(Γ / s) * (1 + w) ^ (-s) - -(Γ / s) * (1 + T) ^ (-s) ≤ _
    have : Γ / s * (1 + w) ^ (-s) ≥ 0 := by positivity
    have h2 : Γ * (1 + T) ^ (-s) / s = Γ / s * (1 + T) ^ (-s) := by ring
    linarith
  have hηb : ∀ w ∈ Icc T t, |η w| ≤ m / 4 := by
    intro w hw
    have hsub : Icc T w ⊆ Icc T t := Icc_subset_Icc_right hw.2
    have hup := tri_sub_le hw.1 (fun u _ => hη u) (fun u hu => hGd u (hsub hu))
      (fun u hu => le_trans (le_abs_self _)
        (hηd u ⟨hu.1, lt_of_lt_of_le hu.2 hw.2⟩))
    have hdn := tri_sub_le (f := fun v => -η v) hw.1 (fun u _ => (hη u).neg)
      (fun u hu => hGd u (hsub hu))
      (fun u hu => le_trans (neg_le_abs _) (hηd u ⟨hu.1, lt_of_lt_of_le hu.2 hw.2⟩))
    have := hGT w hw
    rw [abs_le] at hηT ⊢
    constructor <;> linarith
  -- (c) `|D t| ≤ m/8 + (m/4)(t - T)`
  have hD1 := tri_sub_le_lin (c := m / 4) hTt (fun u _ => hD u)
    fun u hu => (abs_le.1 (hηb u (Ioo_subset_Icc_self hu))).2
  have hD2 := tri_sub_le_lin (f := fun v => -D v) (c := m / 4) hTt (fun u _ => (hD u).neg)
    fun u hu => by have := (abs_le.1 (hηb u (Ioo_subset_Icc_self hu))).1; linarith
  rw [abs_le] at hDT
  have hDt := hDdef t
  constructor <;> nlinarith

theorem tri_boot {s m W T : ℝ} (hs : 0 < s) (hm : 0 < m) (hT : 0 ≤ T)
    {g1 g2 D η : ℝ → ℝ} (hD : ∀ t, HasDerivAt D (η t) t)
    (hη : ∀ t, HasDerivAt η (3 * (g1 t ^ (-(s + 1)) - g2 t ^ (-(s + 1)))) t)
    (hDdef : ∀ t, D t = g1 t - g2 t) (hg1c : Continuous g1) (hg2c : Continuous g2)
    (hS : ∀ t, 0 ≤ t → m * (1 + t) ≤ g1 t + g2 t)
    (hSup : ∀ v, 0 ≤ v → g1 v + g2 v ≤ W * (1 + v)) (hpos : ∀ v, 0 < g1 v ∧ 0 < g2 v)
    (htail : 3 * (s + 1) * W * (m / 4) ^ (-(s + 1) - 1) * (1 + T) ^ (-s) / s ≤ m / 8)
    (hDT : |D T| ≤ m / 8) (hηT : |η T| ≤ m / 8) :
    ∀ t, T ≤ t → m / 4 * (1 + t) < g1 t ∧ m / 4 * (1 + t) < g2 t := by
  intro t ht
  by_contra hcon
  set F : Set ℝ := {v | T ≤ v} ∩ ({v | g1 v ≤ m / 4 * (1 + v)} ∪ {v | g2 v ≤ m / 4 * (1 + v)})
    with hF
  have htF : t ∈ F := by
    refine ⟨ht, ?_⟩
    by_contra h'
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at h'
    exact hcon h'
  have hFc : IsClosed F :=
    (isClosed_le continuous_const continuous_id).inter
      ((isClosed_le hg1c (by fun_prop)).union (isClosed_le hg2c (by fun_prop)))
  have hbdd : BddBelow F := ⟨T, fun v hv => hv.1⟩
  have ht0F : sInf F ∈ F := hFc.csInf_mem ⟨t, htF⟩ hbdd
  have hboot : ∀ v ∈ Ioo T (sInf F), m / 4 * (1 + v) < g1 v ∧ m / 4 * (1 + v) < g2 v := by
    intro v hv
    have hvF : v ∉ F := fun hvF => absurd (csInf_le hbdd hvF) (not_le.2 hv.2)
    simp only [hF, mem_inter_iff, mem_ofPred_eq, mem_union, not_and, not_or, not_le] at hvF
    exact hvF hv.1.le
  have hT0 : T ≤ sInf F := ht0F.1
  obtain ⟨h1, h2⟩ := tri_boot_step hs hm hT hT0 hD hη hDdef (hS _ (hT.trans hT0)) hSup hpos htail
    hDT hηT hboot
  have hpos1 : 0 < m * (1 + sInf F) := by have := hT.trans hT0; positivity
  rcases ht0F.2 with h | h
  · simp only [mem_ofPred_eq] at h; nlinarith
  · simp only [mem_ofPred_eq] at h; nlinarith

/-! ### Assembly: forward in time, then both directions -/

/-- the outer distance grows linearly and at most linearly (forward in time) -/
theorem tri_outer {s c0 V ε : ℝ} (hs : 0 < s) (hc0 : 0 < c0) (hV : 0 ≤ V)
    {x0 x1 x2 v0 v2 : ℝ → ℝ}
    (hx0 : ∀ t, HasDerivAt x0 (v0 t) t) (hx2 : ∀ t, HasDerivAt x2 (v2 t) t)
    (hv0 : ∀ t, HasDerivAt v0 (-((x1 t - x0 t) ^ (-(s + 1))) - (x2 t - x0 t) ^ (-(s + 1))) t)
    (hv2 : ∀ t, HasDerivAt v2 ((x2 t - x0 t) ^ (-(s + 1)) + (x2 t - x1 t) ^ (-(s + 1))) t)
    (hgap : ∀ t, c0 ≤ x1 t - x0 t ∧ c0 ≤ x2 t - x1 t)
    (hvel : ∀ t, |v0 t| ≤ V ∧ |v2 t| ≤ V)
    (hS0 : x2 0 - x0 0 ≤ 3) (hσ0 : -(2 * ε) ≤ v2 0 - v0 0) (hε : ε ≤ (3 + 2 * V) ^ (-(s + 1))) :
    (∀ t, 0 ≤ t → min c0 (2 * (3 + 2 * V) ^ (-(s + 1))) * (1 + t) ≤ x2 t - x0 t) ∧
      (∀ t, 0 ≤ t → x2 t - x0 t ≤ (3 + 2 * V) * (1 + t)) := by
  have hS : ∀ t, HasDerivAt (fun t => x2 t - x0 t) (v2 t - v0 t) t := fun t => (hx2 t).sub (hx0 t)
  have hσ : ∀ t, HasDerivAt (fun t => v2 t - v0 t)
      (((x2 t - x0 t) ^ (-(s + 1)) + (x2 t - x1 t) ^ (-(s + 1))) -
        (-((x1 t - x0 t) ^ (-(s + 1))) - (x2 t - x0 t) ^ (-(s + 1)))) t :=
    fun t => (hv2 t).sub (hv0 t)
  have hσd : ∀ t, 4 * (x2 t - x0 t) ^ (-(s + 1)) ≤
      ((x2 t - x0 t) ^ (-(s + 1)) + (x2 t - x1 t) ^ (-(s + 1))) -
        (-((x1 t - x0 t) ^ (-(s + 1))) - (x2 t - x0 t) ^ (-(s + 1))) := by
    intro t
    obtain ⟨g1, g2⟩ := hgap t
    have h1 := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < x1 t - x0 t)
      (by linarith : x1 t - x0 t ≤ x2 t - x0 t) (by linarith : -(s + 1) ≤ 0)
    have h2 := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < x2 t - x1 t)
      (by linarith : x2 t - x1 t ≤ x2 t - x0 t) (by linarith : -(s + 1) ≤ 0)
    linarith
  have hSlow : ∀ t, 2 * c0 ≤ x2 t - x0 t := fun t => by linarith [hgap t]
  have hσV : ∀ t, |v2 t - v0 t| ≤ 2 * V := fun t => by
    obtain ⟨a, b⟩ := hvel t
    rw [abs_le] at a b ⊢; constructor <;> linarith
  refine ⟨tri_sum_growth hs hc0 hV hS hσ hσd hSlow hσV hS0 hσ0 hε, fun t ht => ?_⟩
  have := tri_sub_le_lin (c := 2 * V) ht (fun u _ => hS u) (fun u _ => (abs_le.1 (hσV u)).2)
  nlinarith

/-- the asymmetry at time `T`, from Gronwall on `[0, T]` -/
theorem tri_asym {s c0 T M : ℝ} (hs : 0 < s) (hc0 : 0 < c0) (hT : 0 ≤ T)
    {x0 x1 x2 v0 v1 v2 : ℝ → ℝ}
    (hx0 : ∀ t, HasDerivAt x0 (v0 t) t) (hx1 : ∀ t, HasDerivAt x1 (v1 t) t)
    (hx2 : ∀ t, HasDerivAt x2 (v2 t) t)
    (hv0 : ∀ t, HasDerivAt v0 (-((x1 t - x0 t) ^ (-(s + 1))) - (x2 t - x0 t) ^ (-(s + 1))) t)
    (hv1 : ∀ t, HasDerivAt v1 ((x1 t - x0 t) ^ (-(s + 1)) - (x2 t - x1 t) ^ (-(s + 1))) t)
    (hv2 : ∀ t, HasDerivAt v2 ((x2 t - x0 t) ^ (-(s + 1)) + (x2 t - x1 t) ^ (-(s + 1))) t)
    (hgap : ∀ t, c0 ≤ x1 t - x0 t ∧ c0 ≤ x2 t - x1 t)
    (hM : max |2 * x1 0 - x0 0 - x2 0| |2 * v1 0 - v0 0 - v2 0| ≤ M) :
    (∀ t, HasDerivAt (fun t => 2 * x1 t - x0 t - x2 t) (2 * v1 t - v0 t - v2 t) t) ∧
    (∀ t, HasDerivAt (fun t => 2 * v1 t - v0 t - v2 t)
      (3 * ((x1 t - x0 t) ^ (-(s + 1)) - (x2 t - x1 t) ^ (-(s + 1)))) t) ∧
    |2 * x1 T - x0 T - x2 T| ≤ M * Real.exp (max 1 (3 * (s + 1) * c0 ^ (-(s + 1) - 1)) * T) ∧
    |2 * v1 T - v0 T - v2 T| ≤ M * Real.exp (max 1 (3 * (s + 1) * c0 ^ (-(s + 1) - 1)) * T) := by
  have hD : ∀ t, HasDerivAt (fun t => 2 * x1 t - x0 t - x2 t) (2 * v1 t - v0 t - v2 t) t :=
    fun t => (((hx1 t).const_mul 2).sub (hx0 t)).sub (hx2 t)
  have hη : ∀ t, HasDerivAt (fun t => 2 * v1 t - v0 t - v2 t)
      (3 * ((x1 t - x0 t) ^ (-(s + 1)) - (x2 t - x1 t) ^ (-(s + 1)))) t := fun t =>
    ((((hv1 t).const_mul 2).sub (hv0 t)).sub (hv2 t)).congr_deriv (by ring)
  have hηd : ∀ t, |3 * ((x1 t - x0 t) ^ (-(s + 1)) - (x2 t - x1 t) ^ (-(s + 1)))| ≤
      3 * (s + 1) * c0 ^ (-(s + 1) - 1) * |2 * x1 t - x0 t - x2 t| := by
    intro t
    obtain ⟨g1, g2⟩ := hgap t
    have := tri_rpow_diff (p := s + 1) (by linarith) hc0 g1 g2
    have he : 2 * x1 t - x0 t - x2 t = (x1 t - x0 t) - (x2 t - x1 t) := by ring
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), he]
    nlinarith
  have hgr := tri_gronwall hT hD hη hηd T ⟨hT, le_rfl⟩
  have he := (Real.exp_pos (max 1 (3 * (s + 1) * c0 ^ (-(s + 1) - 1)) * T)).le
  exact ⟨hD, hη, hgr.1.trans (mul_le_mul_of_nonneg_right hM he),
    hgr.2.trans (mul_le_mul_of_nonneg_right hM he)⟩

theorem tri_forward {s c0 V : ℝ} (hs : 0 < s) (hc0 : 0 < c0) (hV : 0 ≤ V) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, 0 < c ∧ ∀ x0 x1 x2 v0 v1 v2 : ℝ → ℝ,
      (∀ t, HasDerivAt x0 (v0 t) t) → (∀ t, HasDerivAt x1 (v1 t) t) →
      (∀ t, HasDerivAt x2 (v2 t) t) →
      (∀ t, HasDerivAt v0 (-((x1 t - x0 t) ^ (-(s + 1))) - (x2 t - x0 t) ^ (-(s + 1))) t) →
      (∀ t, HasDerivAt v1 ((x1 t - x0 t) ^ (-(s + 1)) - (x2 t - x1 t) ^ (-(s + 1))) t) →
      (∀ t, HasDerivAt v2 ((x2 t - x0 t) ^ (-(s + 1)) + (x2 t - x1 t) ^ (-(s + 1))) t) →
      (∀ t, c0 ≤ x1 t - x0 t ∧ c0 ≤ x2 t - x1 t) →
      (∀ t, |v0 t| ≤ V ∧ |v1 t| ≤ V ∧ |v2 t| ≤ V) →
      |x0 0 + 1| ≤ ε → |x1 0| ≤ ε → |x2 0 - 1| ≤ ε → |v0 0| ≤ ε → |v1 0| ≤ ε → |v2 0| ≤ ε →
      ∀ t, 0 ≤ t → c * (1 + t) ≤ x1 t - x0 t ∧ c * (1 + t) ≤ x2 t - x1 t := by
  have hW : 0 < 3 + 2 * V := by linarith
  have hκh0 : 0 < 2 * (3 + 2 * V) ^ (-(s + 1)) := by
    have := Real.rpow_pos_of_pos hW (-(s + 1)); positivity
  obtain ⟨m, hmdef⟩ : ∃ m, m = min c0 (2 * (3 + 2 * V) ^ (-(s + 1))) := ⟨_, rfl⟩
  have hm : 0 < m := hmdef ▸ lt_min hc0 hκh0
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = 3 * (s + 1) * (3 + 2 * V) * (m / 4) ^ (-(s + 1) - 1) := ⟨_, rfl⟩
  have hΓ0 : 0 < Γ := by
    have := Real.rpow_pos_of_pos (by positivity : 0 < m / 4) (-(s + 1) - 1); rw [hΓ]; positivity
  have htend : Tendsto (fun T : ℝ => (1 + T) ^ (-s)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hs).comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((htend.eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < m * s / (8 * Γ)))).and (eventually_ge_atTop 0))
  obtain ⟨hTtail, hT0⟩ := hT T le_rfl
  have htail : Γ * (1 + T) ^ (-s) / s ≤ m / 8 := by
    rw [div_le_iff₀ hs]
    have := mul_lt_mul_of_pos_left hTtail hΓ0
    have h8 : Γ * (m * s / (8 * Γ)) = m / 8 * s := by field_simp
    linarith
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = max 1 (3 * (s + 1) * c0 ^ (-(s + 1) - 1)) := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (1 / 4) (min ((3 + 2 * V) ^ (-(s + 1)))
      (m / 32 * Real.exp (-(Λ * T)))) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ lt_min (by norm_num) (lt_min (Real.rpow_pos_of_pos hW _) (by positivity))
  have hε1 : ε ≤ 1 / 4 := hε ▸ min_le_left _ _
  have hε2 : ε ≤ (3 + 2 * V) ^ (-(s + 1)) := hε ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ m / 32 * Real.exp (-(Λ * T)) := hε ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hexp : 4 * ε * Real.exp (Λ * T) ≤ m / 8 := by
    have h1 : Real.exp (-(Λ * T)) * Real.exp (Λ * T) = 1 := by
      rw [← Real.exp_add]; simp
    have h2 := mul_le_mul_of_nonneg_right hε3 (Real.exp_pos (Λ * T)).le
    nlinarith
  have hc0T : 0 < c0 / (1 + T) := by positivity
  refine ⟨ε, hε0, min (c0 / (1 + T)) (m / 4), lt_min hc0T (by positivity),
    fun x0 x1 x2 v0 v1 v2 hx0 hx1 hx2 hv0 hv1 hv2 hgap hvel e0 e1 e2 f0 f1 f2 => ?_⟩
  rw [abs_le] at e0 e1 e2 f0 f1 f2
  obtain ⟨hgrow, hSupW⟩ := tri_outer hs hc0 hV hx0 hx2 hv0 hv2 hgap
    (fun t => ⟨(hvel t).1, (hvel t).2.2⟩) (by linarith only [e0, e2, hε1])
    (by linarith only [f0, f2]) hε2
  have hinit : max |2 * x1 0 - x0 0 - x2 0| |2 * v1 0 - v0 0 - v2 0| ≤ 4 * ε := by
    refine max_le ?_ ?_ <;> rw [abs_le] <;> constructor
    · linarith only [e0, e1, e2]
    · linarith only [e0, e1, e2]
    · linarith only [f0, f1, f2]
    · linarith only [f0, f1, f2]
  obtain ⟨hD, hη, hDT, hηT⟩ := tri_asym hs hc0 hT0 hx0 hx1 hx2 hv0 hv1 hv2 hgap hinit
  rw [← hΛ] at hDT hηT
  have hcont : ∀ {f f' : ℝ → ℝ}, (∀ t, HasDerivAt f (f' t) t) → Continuous f := fun hf =>
    continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hboot := tri_boot (W := 3 + 2 * V) hs hm hT0 hD hη (fun t => by ring)
    ((hcont hx1).sub (hcont hx0)) ((hcont hx2).sub (hcont hx1))
    (fun t ht => by have := hgrow t ht; rw [← hmdef] at this; linarith only [this])
    (fun t ht => by have := hSupW t ht; linarith only [this])
    (fun v => ⟨by linarith only [(hgap v).1, hc0], by linarith only [(hgap v).2, hc0]⟩)
    (by rw [← hΓ]; exact htail) (hDT.trans hexp) (hηT.trans hexp)
  intro t ht
  have hc1 : min (c0 / (1 + T)) (m / 4) ≤ c0 / (1 + T) := min_le_left _ _
  have hc2 : min (c0 / (1 + T)) (m / 4) ≤ m / 4 := min_le_right _ _
  rcases le_total t T with htT | htT
  · have hq : c0 / (1 + T) * (1 + t) ≤ c0 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hT0])]
      exact mul_le_mul_of_nonneg_left (by linarith only [htT]) hc0.le
    have h1 : min (c0 / (1 + T)) (m / 4) * (1 + t) ≤ c0 / (1 + T) * (1 + t) :=
      mul_le_mul_of_nonneg_right hc1 (by linarith only [ht])
    exact ⟨by linarith only [(hgap t).1, hq, h1], by linarith only [(hgap t).2, hq, h1]⟩
  · obtain ⟨b1, b2⟩ := hboot t htT
    have h1 : min (c0 / (1 + T)) (m / 4) * (1 + t) ≤ m / 4 * (1 + t) :=
      mul_le_mul_of_nonneg_right hc2 (by linarith only [ht])
    exact ⟨by linarith only [b1, h1], by linarith only [b2, h1]⟩

/-- both time directions, by time reversal `t ↦ -t`, `v ↦ -v` -/
theorem tri_scalar {s c0 V : ℝ} (hs : 0 < s) (hc0 : 0 < c0) (hV : 0 ≤ V) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, 0 < c ∧ ∀ x0 x1 x2 v0 v1 v2 : ℝ → ℝ,
      (∀ t, HasDerivAt x0 (v0 t) t) → (∀ t, HasDerivAt x1 (v1 t) t) →
      (∀ t, HasDerivAt x2 (v2 t) t) →
      (∀ t, HasDerivAt v0 (-((x1 t - x0 t) ^ (-(s + 1))) - (x2 t - x0 t) ^ (-(s + 1))) t) →
      (∀ t, HasDerivAt v1 ((x1 t - x0 t) ^ (-(s + 1)) - (x2 t - x1 t) ^ (-(s + 1))) t) →
      (∀ t, HasDerivAt v2 ((x2 t - x0 t) ^ (-(s + 1)) + (x2 t - x1 t) ^ (-(s + 1))) t) →
      (∀ t, c0 ≤ x1 t - x0 t ∧ c0 ≤ x2 t - x1 t) →
      (∀ t, |v0 t| ≤ V ∧ |v1 t| ≤ V ∧ |v2 t| ≤ V) →
      |x0 0 + 1| ≤ ε → |x1 0| ≤ ε → |x2 0 - 1| ≤ ε → |v0 0| ≤ ε → |v1 0| ≤ ε → |v2 0| ≤ ε →
      ∀ τ : ℝ, c * (1 + |τ|) ≤ x1 τ - x0 τ ∧ c * (1 + |τ|) ≤ x2 τ - x1 τ := by
  obtain ⟨ε, hε, c, hc, H⟩ := tri_forward hs hc0 hV
  refine ⟨ε, hε, c, hc, fun x0 x1 x2 v0 v1 v2 hx0 hx1 hx2 hv0 hv1 hv2 hgap hvel e0 e1 e2 f0 f1 f2 τ
    => ?_⟩
  rcases le_total 0 τ with hτ | hτ
  · rw [abs_of_nonneg hτ]
    exact H x0 x1 x2 v0 v1 v2 hx0 hx1 hx2 hv0 hv1 hv2 hgap hvel e0 e1 e2 f0 f1 f2 τ hτ
  · rw [abs_of_nonpos hτ]
    have hrx : ∀ {x v : ℝ → ℝ}, (∀ t, HasDerivAt x (v t) t) →
        ∀ t, HasDerivAt (fun t => x (-t)) (-v (-t)) t := fun {x v} hx t => by
      exact ((hx (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
    have hrv : ∀ {v a : ℝ → ℝ}, (∀ t, HasDerivAt v (a t) t) →
        ∀ t, HasDerivAt (fun t => -v (-t)) (a (-t)) t := fun {v a} hv t => by
      exact ((hv (-t)).comp t (hasDerivAt_neg t)).neg.congr_deriv (by ring)
    have H' := H (fun t => x0 (-t)) (fun t => x1 (-t)) (fun t => x2 (-t))
      (fun t => -v0 (-t)) (fun t => -v1 (-t)) (fun t => -v2 (-t))
      (hrx hx0) (hrx hx1) (hrx hx2)
      (hrv (a := fun t => -((x1 t - x0 t) ^ (-(s + 1))) - (x2 t - x0 t) ^ (-(s + 1))) hv0)
      (hrv (a := fun t => (x1 t - x0 t) ^ (-(s + 1)) - (x2 t - x1 t) ^ (-(s + 1))) hv1)
      (hrv (a := fun t => (x2 t - x0 t) ^ (-(s + 1)) + (x2 t - x1 t) ^ (-(s + 1))) hv2)
      (fun t => hgap (-t))
      (fun t => by simp only [abs_neg]; exact hvel (-t))
      (by simpa using e0) (by simpa using e1) (by simpa using e2)
      (by simpa using f0) (by simpa using f1) (by simpa using f2) (-τ) (by linarith)
    simpa using H'

end KineticRiesz.Impl.LaneG.Perturb
