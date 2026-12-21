module

public import KineticRiesz.Pro.PropVolterra
public import KineticRiesz.Impl.LaneH.Packet.Scalar

/-! # Position propagator and variation of constants (lem:packet, lines 7491–7512)
The statement retains the quantifiers and conclusions of the v4 statement text for
S-F5. The last conjunct supplies S-F6 at each fixed phase point with an arbitrary
continuous forcing. The connected S-F4 system takes as forcing the sum of the
remainder and the two top derivatives of the field. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.Propagator
open MeasureTheory Set Filter KineticRiesz.Impl.LaneN.Packet KineticRiesz.Impl.LaneZ.Packet
open KineticRiesz.Impl.LaneH.Packet

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {C₁ s δ M lam T : ℝ}

def weight (T s lam v : ℝ) := lam * (1 - clampI T v)^(s-2)

def forward (T s lam : ℝ) (L : ℝ → P → (V →L[ℝ] V)) : Kernel P V :=
  fun q p => (delay T q.1 q.2 * weight T s lam q.2) • L (clampI T q.2) p

theorem weight_cont (hT : 0 ≤ T) (h1 : T < 1) (s lam : ℝ) :
    Continuous (weight T s lam) := by
  refine continuous_const.mul ((continuous_const.sub (continuous_clampI T)).rpow_const ?_)
  intro v
  exact Or.inl (sub_ne_zero.mpr (lt_of_le_of_lt (clampI_mem hT v).2 h1).ne')

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem forward_eq (L : ℝ → P → (V →L[ℝ] V)) {t v : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) (hv : v ∈ Icc (0 : ℝ) t) (p : P) :
    forward T s lam L (t,v) p = ((t-v) * (lam * (1-v)^(s-2))) • L v p := by
  have hv' : v ∈ Icc (0 : ℝ) T := ⟨hv.1,hv.2.trans ht.2⟩
  simp only [forward, weight, delay_val ht hv' hv.2, clampI_of_mem hv']

theorem control_forward (L : ℝ → P → (V →L[ℝ] V)) (hC : 0 ≤ C₁)
    (hT : 0 ≤ T) (h1 : T < 1) (hd : δ < s)
    (hsm : |lam| * M / (s - δ) ≤ 1 / (8 * (1 + C₁)))
    (hL : ∀ u ∈ Icc (0 : ℝ) T, CkBOn 2 (C₁ * M * (1 - u) ^ (-δ)) (L u))
    (hLc : ∀ i ≤ 2, ContinuousOn (fun q : ℝ × P => iteratedFDeriv ℝ i (L q.1) q.2)
      (Icc 0 T ×ˢ univ)) :
    Control T (forward T s lam L) (fun v => |lam| * (C₁ * M) * (1 - v) ^ (s - 1 - δ)) := by
  have hCM : 0 ≤ C₁ * M := by
    have h := (norm_nonneg _).trans (norm_inst (hL 0 ⟨le_rfl,hT⟩) 0)
    simpa using h
  have hC' : 0 ≤ |lam| * (C₁ * M) := mul_nonneg (abs_nonneg _) hCM
  refine ⟨hT,h1.le,?_,?_,?_,?_,?_⟩
  · have hc := jcn_clamp hT (fun v hv => (hL v hv).1) hLc
    exact jcScale (reparam hc continuous_snd) ((delay_cont T).mul
      ((weight_cont hT h1 s lam).comp continuous_snd))
  · intro t v hv
    have hp : 0 < 1 - v := sub_pos.mpr (hv.2.trans_lt h1)
    have hb : delay T t v ≤ 1 - v := by
      rw [delay, clampI_of_mem hv]
      exact max_le (sub_le_sub ((clampI_mem hT t).2.trans h1.le) le_rfl) hp.le
    change CkBOn 2 _ (fun p => (delay T t v * weight T s lam v) • L (clampI T v) p)
    rw [clampI_of_mem hv]
    refine ⟨(hL v hv).1.const_smul _, fun j hj p => ?_⟩
    have hd' := ((hL v hv).1.of_le
      (by exact_mod_cast hj : (j : WithTop ℕ∞) ≤ ((2 : ℕ) : WithTop ℕ∞))).contDiffAt (x := p)
    rw [iteratedFDeriv_const_smul_apply' hd', norm_smul, Real.norm_eq_abs,
      weight, clampI_of_mem hv, abs_mul, abs_mul, abs_of_nonneg (delay_nonneg _ _ _),
      abs_of_nonneg (Real.rpow_nonneg hp.le _)]
    calc
      _ ≤ ((1 - v) * (|lam| * (1 - v)^(s - 2))) * (C₁ * M * (1-v)^(-δ)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hb (by positivity))
          ((hL v hv).2 j hj p) (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [show (1-v)^(s-1-δ) = (1-v)^(1 : ℝ) * (1-v)^(s-2) * (1-v)^(-δ) by
          rw [← Real.rpow_add hp, ← Real.rpow_add hp]
          congr 1
          ring, Real.rpow_one]
        ring
  · intro t v htv p
    simp only [forward, delay, max_eq_right (sub_nonpos.mpr htv), zero_mul, zero_smul]
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    refine continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const ?_)
    intro v hv
    exact Or.inl (sub_ne_zero.mpr (hv.2.trans_lt h1).ne')
  · rw [intervalIntegral.integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (integral_one_sub_rpow_le hd h1.le) hC').trans ?_
    calc
      _ = C₁ * (|lam| * M / (s - δ)) := by ring
      _ ≤ C₁ * (1 / (8 * (1+C₁))) := mul_le_mul_of_nonneg_left hsm hC
      _ ≤ 1 / 8 := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
        linarith

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem eq_kernel (L : ℝ → P → (V →L[ℝ] V)) {u t : ℝ}
    (hu : u ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc u T) (p : P) (Z : ℝ → (V →L[ℝ] V)) :
    ∫ v in u..t, forward T s lam L (t,v) p * Z v =
      lam • ∫ v in u..t, ((t-v) * (1-v)^(s-2)) • (L v p * Z v) := by
  rw [← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  intro v hv
  simp only [forward_eq L (show t ∈ Icc (0 : ℝ) T from ⟨hu.1.trans ht.1,ht.2⟩)
      (show v ∈ Icc (0 : ℝ) t from ⟨hu.1.trans hv.1,hv.2⟩), smul_mul_assoc, smul_smul]
  congr 1
  ring

/-- S-F5 and S-F6, with a uniform constant 2 for the positional Green operator. -/
theorem propagator_variation (P V : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [ProperSpace P] :
  ∀ C₁ : ℝ, 0 ≤ C₁ → ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 ≤ C ∧
    ∀ (s δ M lam ustar : ℝ) (L : ℝ → P → (V →L[ℝ] V)),
      0 < ustar → ustar < 1 → δ < s → |lam| * M / (s - δ) ≤ c₀ →
      (∀ u ∈ Icc (0 : ℝ) ustar, CkBOn 2 (C₁ * M * (1 - u) ^ (-δ)) (L u)) →
      (∀ i ≤ 2, ContinuousOn (fun q : ℝ × P => iteratedFDeriv ℝ i (L q.1) q.2) (Icc 0 ustar ×ˢ univ)) →
      ∃ Γ : ℝ → ℝ → P → (V →L[ℝ] V),
        (∀ u ∈ Icc (0 : ℝ) ustar, ∀ τ ∈ Icc u ustar, ∀ p : P,
          Γ τ u p = (τ - u) • (1 : V →L[ℝ] V) +
            lam • ∫ v in u..τ, ((τ - v) * (1 - v) ^ (s - 2)) • (L v p * Γ v u p)) ∧
        (∀ u ∈ Icc (0 : ℝ) ustar, ∀ τ ∈ Icc u ustar, CkBOn 2 (C * (τ - u)) (Γ τ u)) ∧
        (∀ i ≤ 2, ContinuousOn (fun q : ℝ × ℝ × P => iteratedFDeriv ℝ i (Γ q.1 q.2.1) q.2.2)
          {q : ℝ × ℝ × P | 0 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧ q.1 ≤ ustar}) ∧
        (∀ Γ' : ℝ → ℝ → P → (V →L[ℝ] V),
          (∀ u ∈ Icc (0 : ℝ) ustar, ∀ p : P, ContinuousOn (fun τ => Γ' τ u p) (Icc u ustar)) →
          (∀ u ∈ Icc (0 : ℝ) ustar, ∀ τ ∈ Icc u ustar, ∀ p : P,
            Γ' τ u p = (τ - u) • (1 : V →L[ℝ] V) +
              lam • ∫ v in u..τ, ((τ - v) * (1 - v) ^ (s - 2)) • (L v p * Γ' v u p)) →
          ∀ u ∈ Icc (0 : ℝ) ustar, ∀ τ ∈ Icc u ustar, ∀ p : P, Γ' τ u p = Γ τ u p) ∧
        (∀ p : P, ∀ X F : ℝ → V, ContinuousOn X (Icc 0 ustar) → ContinuousOn F (Icc 0 ustar) →
          (∀ t ∈ Icc (0 : ℝ) ustar, X t = lam • ∫ v in (0 : ℝ)..t, (t-v) • ((1-v)^(s-2) • (L v p (X v) + F v))) →
          ∀ t ∈ Icc (0 : ℝ) ustar, X t = lam • ∫ v in (0 : ℝ)..t, (1-v)^(s-2) • Γ t v p (F v)) := by
  intro C hC
  refine ⟨1 / (8 * (1+C)), 2, by positivity, zero_le_two, ?_⟩
  intro s δ M lam T L hT h1 hd hsm hL hLc
  have h := control_forward L hC hT.le h1 hd hsm hL hLc
  let K := forward T s lam L
  refine ⟨fun t u => resolvent T K (t,u), ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu t ht p
    exact (resolvent_crop h p hu ht).trans (congrArg ((t-u) • (1 : V →L[ℝ] V) + ·)
      (eq_kernel L hu ht p (fun v => resolvent T K (v,u) p)))
  · intro u hu t ht
    have hb := (sum_d h t u).1
    rw [delay_val ⟨hu.1.trans ht.1,ht.2⟩ hu ht.1] at hb
    exact hb
  · intro j hj
    exact (((resolvent_jc h).2 j hj).comp
      ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd)).continuousOn
  · intro Γ' hΓc hΓ u hu t ht p
    refine resolvent_unique h p hu (fun τ => Γ' τ u p) (hΓc u hu p) ?_ t ht
    intro τ hτ
    exact (hΓ u hu τ hτ p).trans (congrArg ((τ-u) • (1 : V →L[ℝ] V) + ·)
      (eq_kernel L hu hτ p (fun v => Γ' v u p)).symm)
  · intro p X F hX hF hIE t ht
    let f := fun v => weight T s lam v • F (clampI T v)
    have hf : Continuous f := (weight_cont hT.le h1 s lam).smul
      (hF.comp_continuous (continuous_clampI T) (clampI_mem hT.le))
    have hfeq (v : ℝ) (hv : v ∈ Icc (0 : ℝ) T) : f v = (lam * (1-v)^(s-2)) • F v := by
      simp only [f, weight, clampI_of_mem hv]
    have he (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) : X u =
        ∫ v in (0 : ℝ)..u, forward T s lam L (u,v) p (X v) + (u-v) • f v := by
      rw [hIE u hu, ← intervalIntegral.integral_smul]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hu.1]
      intro v hv
      simp only [forward_eq L hu hv, hfeq v ⟨hv.1,hv.2.trans hu.2⟩, smul_apply,
        smul_add, smul_smul]
      module
    rw [variation h p hf hX he t ht, ← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro v hv
    simp only [hfeq v ⟨hv.1,hv.2.trans ht.2⟩, map_smul, smul_smul, K]

#print axioms propagator_variation
end KineticRiesz.Pro.Propagator
end
