module

public import KineticRiesz.Impl.LaneC.LemFieldderKsharp
public import KineticRiesz.Impl.LaneC.LemPairAux
public import KineticRiesz.Impl.LaneC.LemPairVar

/-!
# lem:fieldder, conjunct 1: `K^♮` is bounded and Lipschitz (fixed `N`, `r₀ > 0`, `M > 0`)

Consumer: lem:fieldder conjunct 1 (domination when differentiating the subtracted mean
`∫ K^♮(z, y) f_w(y) dy` and the time integrals defining `U_i^{ij}`, `E_i^{ij}` under the integral
sign). Qualitative only: the constants may depend on `N, r₀, M, δ, H, α`.
-/

set_option autoImplicit false

public section

open Set Filter Topology Metric
open scoped ContDiff

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.LaneC.Sec2

variable {d : ℕ}

/-- A continuous function on a proper space that is bounded off a ball is bounded. -/
theorem bound_of_far {E F : Type*} [NormedAddCommGroup E] [ProperSpace E] [NormedAddCommGroup F]
    {G : E → F} (hG : Continuous G) {R B : ℝ} (hfar : ∀ y, R < ‖y‖ → ‖G y‖ ≤ B) :
    ∃ B' : ℝ, 0 ≤ B' ∧ ∀ y, ‖G y‖ ≤ B' := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hG.continuousOn
  refine ⟨max (max C B) 0, le_max_right _ _, fun y => ?_⟩
  by_cases hy : R < ‖y‖
  · exact (hfar y hy).trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact (hC y (by simpa using not_lt.1 hy)).trans ((le_max_left _ _).trans (le_max_left _ _))

/-- Bounded derivative gives a global Lipschitz bound. -/
theorem norm_sub_le_of_fderiv_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} (hG : Differentiable ℝ G) {B : ℝ}
    (hB : ∀ y, ‖fderiv ℝ G y‖ ≤ B) (x y : E) : ‖G x - G y‖ ≤ B * ‖x - y‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hG z) (fun z _ => hB z) convex_univ
    (mem_univ y) (mem_univ x)

/-- A `C¹` map whose value and derivative are bounded off a ball is bounded and Lipschitz. -/
theorem bdd_lip_of_far {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} (hG : ContDiff ℝ 1 G) {R B : ℝ}
    (hfar : ∀ y, R < ‖y‖ → ‖G y‖ ≤ B ∧ ‖fderiv ℝ G y‖ ≤ B) :
    ∃ B' : ℝ, 0 ≤ B' ∧ ∀ x y, ‖G x‖ ≤ B' ∧ ‖G x - G y‖ ≤ B' * ‖x - y‖ := by
  obtain ⟨B₀, hB₀, h₀⟩ := bound_of_far hG.continuous fun y hy => (hfar y hy).1
  obtain ⟨B₁, hB₁, h₁⟩ := bound_of_far (hG.continuous_fderiv one_ne_zero)
    fun y hy => (hfar y hy).2
  refine ⟨max B₀ B₁, le_max_of_le_left hB₀, fun x y => ⟨(h₀ x).trans (le_max_left _ _), ?_⟩⟩
  exact (norm_sub_le_of_fderiv_bound (hG.differentiable one_ne_zero)
    (fun z => (h₁ z).trans (le_max_right _ _)) x y)

/-- `c • g` of bounded Lipschitz factors is bounded Lipschitz. -/
theorem bdd_lip_smul {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : E → ℝ} {g : E → F} {Bc Bg : ℝ} (hBc : 0 ≤ Bc) (hBg : 0 ≤ Bg)
    (hc : ∀ x y, ‖c x‖ ≤ Bc ∧ ‖c x - c y‖ ≤ Bc * ‖x - y‖)
    (hg : ∀ x y, ‖g x‖ ≤ Bg ∧ ‖g x - g y‖ ≤ Bg * ‖x - y‖) :
    ∀ x y, ‖c x • g x‖ ≤ 2 * Bc * Bg ∧ ‖c x • g x - c y • g y‖ ≤ (2 * Bc * Bg) * ‖x - y‖ := by
  intro x y
  have hcx := (hc x y).1
  have hgx := (hg x y).1
  have hgy := (hg y x).1
  refine ⟨?_, ?_⟩
  · rw [norm_smul]
    nlinarith [norm_nonneg (c x), norm_nonneg (g x), mul_le_mul hcx hgx (norm_nonneg _) hBc]
  · have e : c x • g x - c y • g y = c x • (g x - g y) + (c x - c y) • g y := by
      rw [smul_sub, sub_smul]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have h1 : ‖c x‖ * ‖g x - g y‖ ≤ Bc * (Bg * ‖x - y‖) :=
      mul_le_mul hcx (hg x y).2 (norm_nonneg _) hBc
    have h2 : ‖c x - c y‖ * ‖g y‖ ≤ (Bc * ‖x - y‖) * Bg :=
      mul_le_mul (hc x y).2 hgy (norm_nonneg _) (by positivity)
    nlinarith [norm_nonneg (x - y)]

/-- Composition with a map that is `A`-Lipschitz. -/
theorem bdd_lip_comp {E E' F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E']
    [NormedAddCommGroup F] {G : E' → F} {π : E → E'} {B A : ℝ} (hA : 0 ≤ A)
    (hπ : ∀ x y, ‖π x - π y‖ ≤ A * ‖x - y‖)
    (hG : ∀ x y, ‖G x‖ ≤ B ∧ ‖G x - G y‖ ≤ B * ‖x - y‖) :
    ∀ x y, ‖G (π x)‖ ≤ B * (1 + A) ∧ ‖G (π x) - G (π y)‖ ≤ B * (1 + A) * ‖x - y‖ := by
  intro x y
  have hB : 0 ≤ B := (norm_nonneg _).trans (hG (π x) (π x)).1
  refine ⟨(hG (π x) (π y)).1.trans (by nlinarith), ?_⟩
  calc ‖G (π x) - G (π y)‖ ≤ B * ‖π x - π y‖ := (hG _ _).2
    _ ≤ B * (A * ‖x - y‖) := mul_le_mul_of_nonneg_left (hπ x y) hB
    _ ≤ B * (1 + A) * ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]

/-- `K_far` is bounded and Lipschitz (`r₀ > 0`). -/
theorem Kfar_bdd_lip (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ} (hs : 0 ≤ s)
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hK : KernelBounds s CK K) (hχ : IsRadialCutoff χ) {r₀ : ℝ}
    (hr₀ : 0 < r₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, ‖Kfar K χ r₀ x‖ ≤ B ∧ ‖Kfar K χ r₀ x - Kfar K χ r₀ y‖ ≤ B * ‖x - y‖ := by
  set R : ℝ := min (2 * r₀) 1 with hR
  have hR0 : 0 < R := lt_min (by positivity) one_pos
  have hR1 : R ≤ 1 := min_le_right _ _
  refine bdd_lip_of_far ((Kfar_contDiff hχ hK2 hr₀).of_le (by norm_num)) (R := 2 * r₀)
    (B := CK * R ^ (-(1 + s)) + CK * R ^ (-(1 + s + 1))) fun y hy => ?_
  have hyR : R ≤ ‖y‖ := (min_le_left _ _).trans hy.le
  have hy0 : y ≠ 0 := by
    intro h; rw [h, norm_zero] at hy; linarith
  have hopen : IsOpen {y : Pos d | 2 * r₀ < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hev : Kfar K χ r₀ =ᶠ[𝓝 y] K := by
    filter_upwards [hopen.mem_nhds hy] with y' hy'
    have hy0' : y' ≠ 0 := by
      intro h; simp only [h, norm_zero] at hy'; linarith
    have h1 : χ (r₀⁻¹ • y') = 0 := hχ.2.2.2.2 _ (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr₀), ← div_eq_inv_mul,
        lt_div_iff₀ hr₀]
      have : 2 * r₀ < ‖y'‖ := hy'
      linarith)
    simp [Kfar, hy0', h1]
  have h0 := LemPairAux.kernel_norm_le_of_ge hd hs hK 0 (by norm_num) hR0 hR1 hyR
  have h1 := LemPairAux.kernel_norm_le_of_ge hd hs hK 1 (by norm_num) hR0 hR1 hyR
  rw [norm_iteratedFDeriv_zero] at h0
  rw [norm_iteratedFDeriv_one] at h1
  simp only [CharP.cast_eq_zero, add_zero] at h0
  have hCK0 : 0 ≤ CK * R ^ (-(1 + s)) := (norm_nonneg _).trans h0
  have hCK1 : 0 ≤ CK * R ^ (-(1 + s + ((1 : ℕ) : ℝ))) := (norm_nonneg _).trans h1
  push_cast at h1 hCK1
  refine ⟨?_, ?_⟩
  · rw [hev.eq_of_nhds]; linarith
  · rw [hev.fderiv_eq]; linarith

/-- `K_L` is bounded and Lipschitz (`L > 0`). -/
theorem Kr_bdd_lip {K : Pos d → Pos d} {χ : Pos d → ℝ} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hχ : IsRadialCutoff χ) {L : ℝ} (hL : 0 < L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, ‖Kr K χ L x‖ ≤ B ∧ ‖Kr K χ L x - Kr K χ L y‖ ≤ B * ‖x - y‖ := by
  refine bdd_lip_of_far ((Kr_contDiff hχ hK2 hL).of_le (by norm_num)) (R := 2 * L) (B := 0)
    fun y hy => ?_
  have hopen : IsOpen {y : Pos d | 2 * L < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hev : Kr K χ L =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [hopen.mem_nhds hy] with y' hy'
    exact LemPairAux.Kr_eq_zero_of_far hχ hL y' hy'
  rw [hev.eq_of_nhds, hev.fderiv_eq, fderiv_const_apply]
  simp

/-- The velocity factor `1 - χ(a • v)` is bounded and Lipschitz. -/
theorem chiFactor_bdd_lip {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) (a : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y : Pos d, ‖1 - χ (a • x)‖ ≤ B ∧
      ‖(1 - χ (a • x)) - (1 - χ (a • y))‖ ≤ B * ‖x - y‖ := by
  obtain ⟨Mχ, hMχ0, -, hMχ, -⟩ := LemPairAux.chi_data hχ
  have hχd : ContDiff ℝ 1 χ := hχ.1.of_le (WithTop.coe_le_coe.2 le_top)
  refine ⟨max 1 (Mχ * ‖a‖), le_max_of_le_left zero_le_one, fun x y => ⟨?_, ?_⟩⟩
  · have h := PairFlow.radialCutoff_mem_Icc hχ (a • x)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h.1, h.2, le_max_left 1 (Mχ * ‖a‖)]
  · have e : (1 - χ (a • x)) - (1 - χ (a • y)) = χ (a • y) - χ (a • x) := by ring
    rw [e]
    have hlip := norm_sub_le_of_fderiv_bound (hχd.differentiable one_ne_zero) hMχ (a • y) (a • x)
    rw [← smul_sub, norm_smul] at hlip
    calc ‖χ (a • y) - χ (a • x)‖ ≤ Mχ * (‖a‖ * ‖y - x‖) := hlip
      _ = (Mχ * ‖a‖) * ‖x - y‖ := by rw [norm_sub_rev]; ring
      _ ≤ max 1 (Mχ * ‖a‖) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

theorem diff_fst_le (p q : Phase d × Phase d) :
    ‖(p.1.1 - p.2.1) - (q.1.1 - q.2.1)‖ ≤ 2 * ‖p - q‖ := by
  have e : (p.1.1 - p.2.1) - (q.1.1 - q.2.1) = (p - q).1.1 - (p - q).2.1 := by
    simp only [Prod.fst_sub, Prod.snd_sub]; abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖(p - q).1.1‖ ≤ ‖p - q‖ := (norm_fst_le _).trans (norm_fst_le _)
  have h2 : ‖(p - q).2.1‖ ≤ ‖p - q‖ := (norm_fst_le _).trans (norm_snd_le _)
  linarith

theorem diff_snd_le (p q : Phase d × Phase d) :
    ‖(p.1.2 - p.2.2) - (q.1.2 - q.2.2)‖ ≤ 2 * ‖p - q‖ := by
  have e : (p.1.2 - p.2.2) - (q.1.2 - q.2.2) = (p - q).1.2 - (p - q).2.2 := by
    simp only [Prod.fst_sub, Prod.snd_sub]; abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖(p - q).1.2‖ ≤ ‖p - q‖ := (norm_snd_le _).trans (norm_fst_le _)
  have h2 : ‖(p - q).2.2‖ ≤ ‖p - q‖ := (norm_snd_le _).trans (norm_snd_le _)
  linarith

/-- `K^♮` is bounded and Lipschitz jointly in `(z, z')` (`r₀ > 0`, `M > 0`). -/
theorem Ksharp_bdd_lip (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ} (hs : 0 ≤ s)
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hK : KernelBounds s CK K) (hχ : IsRadialCutoff χ)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (N δ H α : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p q : Phase d × Phase d,
      ‖Ksharp K χ r₀ M N δ H α p.1 p.2‖ ≤ B ∧
      ‖Ksharp K χ r₀ M N δ H α p.1 p.2 - Ksharp K χ r₀ M N δ H α q.1 q.2‖ ≤ B * ‖p - q‖ := by
  obtain ⟨n, hn⟩ := exists_dyadic_bound hM
  set Lm : ℕ → ℝ := fun m => (2 : ℝ) ^ (-(m : ℝ)) with hLm
  set am : ℕ → ℝ := fun m => (deltaL N δ H α (Lm m))⁻¹ with ham
  set term : ℕ → Phase d × Phase d → Pos d := fun m p =>
    if M ≤ Lm m ∧ Lm m ≤ r₀ then (1 - χ (am m • (p.1.2 - p.2.2))) • Kr K χ (Lm m) (p.1.1 - p.2.1)
    else 0 with hterm
  have heq : ∀ p : Phase d × Phase d, Ksharp K χ r₀ M N δ H α p.1 p.2 =
      Kfar K χ r₀ (p.1.1 - p.2.1) + ∑ m ∈ Finset.range n, term m p := fun p =>
    Ksharp_eq_sum K χ r₀ N δ H α hn p.1 p.2
  -- each dyadic term
  have hterm_b : ∀ m, ∃ B : ℝ, 0 ≤ B ∧ ∀ p q, ‖term m p‖ ≤ B ∧ ‖term m p - term m q‖ ≤ B * ‖p - q‖ := by
    intro m
    by_cases hc : M ≤ Lm m ∧ Lm m ≤ r₀
    · obtain ⟨Bc, hBc0, hBc⟩ := chiFactor_bdd_lip hχ (am m)
      obtain ⟨Bk, hBk0, hBk⟩ := Kr_bdd_lip (K := K) hK2 hχ (L := Lm m) (by positivity)
      have h1 := bdd_lip_comp (π := fun p : Phase d × Phase d => p.1.2 - p.2.2) (A := 2)
        (by norm_num) diff_snd_le hBc
      have h2 := bdd_lip_comp (π := fun p : Phase d × Phase d => p.1.1 - p.2.1) (A := 2)
        (by norm_num) diff_fst_le hBk
      have h3 := bdd_lip_smul (by positivity) (by positivity) h1 h2
      refine ⟨2 * (Bc * (1 + 2)) * (Bk * (1 + 2)), by positivity, fun p q => ?_⟩
      simp only [hterm, hc, and_self, if_true]
      exact h3 p q
    · refine ⟨0, le_rfl, fun p q => ?_⟩
      simp [hterm, hc]
  choose Bt hBt0 hBt using hterm_b
  obtain ⟨Bf, hBf0, hBf⟩ := Kfar_bdd_lip hd hs hK2 hK hχ hr₀
  have hf := bdd_lip_comp (π := fun p : Phase d × Phase d => p.1.1 - p.2.1) (A := 2)
    (by norm_num) diff_fst_le hBf
  refine ⟨Bf * (1 + 2) + ∑ m ∈ Finset.range n, Bt m,
    add_nonneg (by positivity) (Finset.sum_nonneg fun m _ => hBt0 m), fun p q => ?_⟩
  rw [heq p, heq q]
  refine ⟨?_, ?_⟩
  · refine (norm_add_le _ _).trans (add_le_add (hf p q).1 ?_)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => (hBt m p q).1)
  · have e : Kfar K χ r₀ (p.1.1 - p.2.1) + ∑ m ∈ Finset.range n, term m p -
        (Kfar K χ r₀ (q.1.1 - q.2.1) + ∑ m ∈ Finset.range n, term m q) =
        (Kfar K χ r₀ (p.1.1 - p.2.1) - Kfar K χ r₀ (q.1.1 - q.2.1)) +
          ∑ m ∈ Finset.range n, (term m p - term m q) := by
      rw [Finset.sum_sub_distrib]; abel
    rw [e, add_mul, Finset.sum_mul]
    refine (norm_add_le _ _).trans (add_le_add (hf p q).2 ?_)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => (hBt m p q).2)

end KineticRiesz.Impl.LaneC.LemFieldderAux
