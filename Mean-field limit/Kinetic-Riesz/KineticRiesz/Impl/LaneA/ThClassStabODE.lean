module

public import KineticRiesz.ODE.Continuation

/-!
# th:class TC-19 layer 2 (author A): forward continuation under a forward a priori bound

Source l.4823-4865 compares "with the exact solution of eq:ode before permutation" on `[0,T]`; its existence on
`[0,T]` follows from local existence and the a priori bound "precluding a first exit". The staged
`ODECont.exists_extend_Icc` needs a priori bounds on two-sided intervals `[a,b] ∋ 0`; here only forward
solutions `[0,b]` are controlled, so we continue forward only.
-/

set_option autoImplicit false

@[expose] public section

open Set

namespace KineticRiesz.Impl.LaneA.ThClassStab

open KineticRiesz.ODECont

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Forward continuation.** If `f` is `C¹` on the open set `U`, and every solution from `x₀` on `[0,b] ⊆ [0,T]`
that stays in `U` stays in the compact `K ⊆ U`, then there is a solution on `[0,T]` in `U`. -/
theorem exists_fwd_of_apriori [CompleteSpace E] [ProperSpace E] {f : E → E} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {x₀ : E} (hx₀ : x₀ ∈ U) {T : ℝ} (hT : 0 ≤ T)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U)
    (hbd : ∀ (γ : ℝ → E) (b : ℝ), 0 ≤ b → b ≤ T → γ 0 = x₀ → IsSolOn f U γ 0 b →
      ∀ t ∈ Icc 0 b, γ t ∈ K) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ IsSolOn f U γ 0 T := by
  have hK' : IsCompact (insert x₀ K) := hK.insert x₀
  have hK'U : insert x₀ K ⊆ U := insert_subset hx₀ hKU
  obtain ⟨ε, hε, hloc⟩ := exists_uniform_local hU hf hK' hK'U
  have step : ∀ m : ℕ, ∃ γ : ℝ → E, γ 0 = x₀ ∧ IsSolOn f U γ 0 (min (m * ε) T) := by
    intro m
    induction m with
    | zero =>
      obtain ⟨α, hα0, hα⟩ := hloc x₀ (mem_insert _ _) 0
      refine ⟨α, hα0, ?_⟩
      have h0 : min ((0 : ℕ) * ε) T = 0 := by simp [hT]
      rw [h0]
      exact IsSolOn.mono (a := 0 - ε) (b := 0 + ε) hα (by linarith) (by linarith)
    | succ m ih =>
      obtain ⟨γ, hγ0, hγ⟩ := ih
      set c := min (m * ε) T with hc
      set c' := min ((m + 1 : ℕ) * ε) T with hc'
      have hc0 : 0 ≤ c := le_min (by positivity) hT
      have hcT : c ≤ T := min_le_right _ _
      have hcc' : c ≤ c' := min_le_min_right _ (by push_cast; nlinarith)
      have hc'ε : c' ≤ c + ε := by
        rcases le_total ((m : ℝ) * ε) T with h | h
        · have : c = m * ε := min_eq_left h
          rw [this]; exact (min_le_left _ _).trans (by push_cast; linarith)
        · have : c = T := min_eq_right h
          rw [this]; linarith [min_le_right ((m + 1 : ℕ) * ε) T]
      have hmem : γ c ∈ K := hbd γ c hc0 hcT hγ0 hγ c ⟨hc0, le_rfl⟩
      obtain ⟨α, hα0, hα⟩ := hloc (γ c) (mem_insert_of_mem _ hmem) c
      have hw : IsSolOn f U α c c' :=
        IsSolOn.mono (a := c - ε) (b := c + ε) hα (by linarith) hc'ε
      refine ⟨fun τ => if τ ≤ c then γ τ else α τ, by simp [hc0, hγ0], ?_⟩
      exact IsSolOn.glue hγ hw hα0.symm
  obtain ⟨m, hm⟩ := exists_nat_gt (T / ε)
  obtain ⟨γ, hγ0, hγ⟩ := step m
  have : min (m * ε) T = T := by
    apply min_eq_right
    have := (div_lt_iff₀ hε).mp hm
    linarith
  rw [this] at hγ
  exact ⟨γ, hγ0, hγ⟩

end KineticRiesz.Impl.LaneA.ThClassStab
