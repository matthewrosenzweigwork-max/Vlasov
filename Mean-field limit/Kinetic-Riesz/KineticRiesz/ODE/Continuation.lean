module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Thickening

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.ODECont

open Set Metric Filter Topology
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Gluing two solutions of `γ' = f γ` on adjacent closed intervals that agree at the junction. -/
theorem hasDerivWithinAt_glue {f : E → E} {u w : ℝ → E} {a c b : ℝ}
    (hu : ∀ t ∈ Icc a c, HasDerivWithinAt u (f (u t)) (Icc a c) t)
    (hw : ∀ t ∈ Icc c b, HasDerivWithinAt w (f (w t)) (Icc c b) t) (heq : u c = w c) :
    ∀ t ∈ Icc a b, HasDerivWithinAt (fun τ => if τ ≤ c then u τ else w τ)
      (f (if t ≤ c then u t else w t)) (Icc a b) t := by
  intro t ht
  set g : ℝ → E := fun τ => if τ ≤ c then u τ else w τ
  have hgu : EqOn g u (Icc a c) := fun τ hτ => by simp [g, hτ.2]
  have hgw : EqOn g w (Icc c b) := fun τ hτ => by
    by_cases h : τ ≤ c
    · have : τ = c := le_antisymm h hτ.1
      simp [g, this, heq]
    · simp [g, h]
  have hsplit : Icc a b ⊆ Icc a c ∪ Icc c b := fun τ hτ => by
    by_cases h : τ ≤ c
    · exact Or.inl ⟨hτ.1, h⟩
    · exact Or.inr ⟨le_of_not_ge h, hτ.2⟩
  apply HasDerivWithinAt.mono _ hsplit
  by_cases htc : t ≤ c
  · have hut : HasDerivWithinAt g (f (u t)) (Icc a c) t :=
      (hu t ⟨ht.1, htc⟩).congr hgu (hgu ⟨ht.1, htc⟩)
    simp only [htc, ↓reduceIte]
    refine hut.union ?_
    by_cases htc' : t = c
    · subst htc'
      have := (hw t ⟨le_rfl, ht.2⟩).congr hgw (hgw ⟨le_rfl, ht.2⟩)
      rw [heq]; exact this
    · have hlt : t < c := lt_of_le_of_ne htc htc'
      apply HasFDerivWithinAt.of_notMem_closure
      rw [isClosed_Icc.closure_eq]
      exact fun h => absurd h.1 (not_le.mpr hlt)
  · have hct : c < t := lt_of_not_ge htc
    have hwt : HasDerivWithinAt g (f (w t)) (Icc c b) t :=
      (hw t ⟨hct.le, ht.2⟩).congr hgw (hgw ⟨hct.le, ht.2⟩)
    simp only [htc, ↓reduceIte]
    apply HasDerivWithinAt.union _ hwt
    apply HasFDerivWithinAt.of_notMem_closure
    rw [isClosed_Icc.closure_eq]
    exact fun h => absurd h.2 (not_le.mpr hct)


/-- Picard–Lindelöf with the curve kept in the ball where the hypotheses hold (Mathlib's proof of
`IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀`, also recording the ball). -/
theorem exists_local_mem [CompleteSpace E] {f : E → E} {tmin tmax : ℝ} {t₀ : Icc tmin tmax} {x₀ : E}
    {a L K : ℝ≥0} (hf : IsPicardLindelof (fun _ => f) t₀ x₀ a 0 L K) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧ ∀ t ∈ Icc tmin tmax,
      α t ∈ closedBall x₀ a ∧ HasDerivWithinAt α (f (α t)) (Icc tmin tmax) t := by
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hf (mem_closedBall_self le_rfl)
  refine ⟨α.compProj, by rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀],
    fun t ht ↦ ⟨α.compProj_mem_closedBall hf.mul_max_le, ?_⟩⟩
  apply ODE.hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
    α.continuous_compProj.continuousOn (fun _ ht' ↦ α.compProj_mem_closedBall hf.mul_max_le)
    x₀ ht |>.congr_of_mem _ ht
  intro t' ht'
  nth_rw 1 [← hα]
  rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

/-- Uniform local existence near a compact subset of the open domain of a `C¹` field. -/
theorem exists_uniform_local [CompleteSpace E] [ProperSpace E] {f : E → E} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ ε > (0 : ℝ), ∀ y ∈ K, ∀ t₀ : ℝ, ∃ α : ℝ → E, α t₀ = y ∧
      ∀ t ∈ Icc (t₀ - ε) (t₀ + ε), α t ∈ U ∧
        HasDerivWithinAt α (f (α t)) (Icc (t₀ - ε) (t₀ + ε)) t := by
  obtain ⟨δ₁, hδ₁, hc₁⟩ := hK.exists_isCompact_cthickening
  obtain ⟨δ₂, hδ₂, hc₂⟩ := hK.exists_cthickening_subset_open hU hKU
  set r : ℝ := min δ₁ δ₂
  have hr : 0 < r := lt_min hδ₁ hδ₂
  set K' := cthickening r K
  have hK'U : K' ⊆ U := (cthickening_mono (min_le_right _ _) K).trans hc₂
  have hK' : IsCompact K' :=
    hc₁.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_left _ _) K)
  -- bounds on `f` and on its derivative over `K'`
  obtain ⟨L₀, hL₀⟩ := hK'.exists_bound_of_continuousOn (hf.continuousOn.mono hK'U)
  have hfd : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨C₀, hC₀⟩ := hK'.exists_bound_of_continuousOn (hfd.mono hK'U)
  set L : ℝ≥0 := ⟨max L₀ 0 + 1, by positivity⟩
  set C : ℝ≥0 := ⟨max C₀ 0, le_max_right _ _⟩
  set a : ℝ≥0 := ⟨r, hr.le⟩
  have hL : (0 : ℝ) < L := by
    show (0 : ℝ) < max L₀ 0 + 1
    positivity
  refine ⟨r / L, div_pos hr hL, fun y hy t₀ => ?_⟩
  have hball : closedBall y r ⊆ K' := closedBall_subset_cthickening hy r
  have hPL : IsPicardLindelof (fun _ => f) (tmin := t₀ - r / L) (tmax := t₀ + r / L)
      ⟨t₀, by constructor <;> linarith [div_pos hr hL]⟩
      y a 0 L C := by
    apply IsPicardLindelof.of_time_independent
    · intro x hx
      have := hL₀ x (hball hx)
      show ‖f x‖ ≤ max L₀ 0 + 1
      linarith [le_max_left L₀ 0]
    · apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) _ _ (convex_closedBall y r)
      · intro x hx
        exact (hf.contDiffAt (hU.mem_nhds (hK'U (hball hx)))).differentiableAt one_ne_zero
      · intro x hx
        rw [← NNReal.coe_le_coe, coe_nnnorm]
        exact (hC₀ x (hball hx)).trans (le_max_left _ _)
    · simp only [NNReal.coe_zero, sub_zero]
      have : max (t₀ + r / L - t₀) (t₀ - (t₀ - r / L)) = r / L := by ring_nf; simp
      rw [this, mul_div_cancel₀ _ hL.ne']
      rfl
  obtain ⟨α, hα0, hα⟩ := exists_local_mem hPL
  exact ⟨α, hα0, fun t ht => ⟨hK'U (hball (hα t ht).1), (hα t ht).2⟩⟩


/-- `γ` solves `γ' = f γ` on `[a,b]` and stays in `U`. -/
@[expose] def IsSolOn (f : E → E) (U : Set E) (γ : ℝ → E) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, γ t ∈ U ∧ HasDerivWithinAt γ (f (γ t)) (Icc a b) t

theorem IsSolOn.mono {f : E → E} {U : Set E} {γ : ℝ → E} {a b a' b' : ℝ} (h : IsSolOn f U γ a b)
    (ha : a ≤ a') (hb : b' ≤ b) : IsSolOn f U γ a' b' := fun t ht =>
  ⟨(h t ⟨ha.trans ht.1, ht.2.trans hb⟩).1,
    (h t ⟨ha.trans ht.1, ht.2.trans hb⟩).2.mono (Icc_subset_Icc ha hb)⟩

theorem IsSolOn.glue {f : E → E} {U : Set E} {u w : ℝ → E} {a c b : ℝ} (hu : IsSolOn f U u a c)
    (hw : IsSolOn f U w c b) (heq : u c = w c) :
    IsSolOn f U (fun τ => if τ ≤ c then u τ else w τ) a b := by
  intro t ht
  refine ⟨?_, hasDerivWithinAt_glue (fun τ hτ => (hu τ hτ).2) (fun τ hτ => (hw τ hτ).2) heq t ht⟩
  by_cases htc : t ≤ c
  · simp only [htc, ↓reduceIte]; exact (hu t ⟨ht.1, htc⟩).1
  · simp only [htc, ↓reduceIte]; exact (hw t ⟨(lt_of_not_ge htc).le, ht.2⟩).1

/-- Extension to `[-T, T]` under an a priori compact bound on `[-T, T]`. -/
theorem exists_extend_Icc [CompleteSpace E] [ProperSpace E] {f : E → E} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {x₀ : E} {T : ℝ} {K : Set E} (hK : IsCompact K)
    (hKU : K ⊆ U)
    (hbd : ∀ (γ : ℝ → E) (a b : ℝ), -T ≤ a → a ≤ 0 → 0 ≤ b → b ≤ T → γ 0 = x₀ →
      IsSolOn f U γ a b → ∀ t ∈ Icc a b, γ t ∈ K)
    {γ₀ : ℝ → E} {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hc₀T : c₀ ≤ T) (hγ₀ : IsSolOn f U γ₀ (-c₀) c₀)
    (h0 : γ₀ 0 = x₀) :
    ∃ γ : ℝ → E, IsSolOn f U γ (-T) T ∧ EqOn γ γ₀ (Icc (-c₀) c₀) := by
  obtain ⟨ε, hε, hloc⟩ := exists_uniform_local hU hf hK hKU
  have step : ∀ m : ℕ, ∃ γ : ℝ → E, IsSolOn f U γ (-min (c₀ + m * ε) T) (min (c₀ + m * ε) T) ∧
      EqOn γ γ₀ (Icc (-c₀) c₀) := by
    intro m
    induction m with
    | zero =>
      refine ⟨γ₀, ?_, fun _ _ => rfl⟩
      simpa [min_eq_left hc₀T] using hγ₀
    | succ m ih =>
      obtain ⟨γ, hγ, hγe⟩ := ih
      set c := min (c₀ + m * ε) T
      set c' := min (c₀ + (m + 1 : ℕ) * ε) T
      have hc0 : 0 ≤ c := le_min (by positivity) (hc₀.trans hc₀T)
      have hcc' : c ≤ c' := min_le_min_right _ (by push_cast; nlinarith)
      have hc'T : c' ≤ T := min_le_right _ _
      have hc'ε : c' ≤ c + ε := by
        rcases le_total (c₀ + m * ε) T with h | h
        · have : c = c₀ + m * ε := min_eq_left h
          rw [this]; exact (min_le_left _ _).trans (by push_cast; linarith)
        · have hcT : c = T := min_eq_right h
          rw [hcT]; linarith [hc'T]
      have hγ0 : γ 0 = x₀ := by rw [hγe ⟨by linarith, hc₀⟩, h0]
      have hmem : ∀ τ ∈ Icc (-c) c, γ τ ∈ K :=
        hbd γ (-c) c (by linarith [min_le_right (c₀ + m * ε) T]) (by linarith) hc0
          (min_le_right _ _) hγ0 hγ
      obtain ⟨αp, hαp0, hαp⟩ := hloc (γ c) (hmem c ⟨by linarith, le_rfl⟩) c
      obtain ⟨αm, hαm0, hαm⟩ := hloc (γ (-c)) (hmem (-c) ⟨le_rfl, by linarith⟩) (-c)
      have hw : IsSolOn f U αp c c' := IsSolOn.mono (a := c - ε) (b := c + ε) hαp
        (by linarith) hc'ε
      have hv : IsSolOn f U αm (-c') (-c) := IsSolOn.mono (a := -c - ε) (b := -c + ε) hαm
        (by linarith) (by linarith)
      have g₁sol := IsSolOn.glue hγ hw hαp0.symm
      set g₁ : ℝ → E := fun τ => if τ ≤ c then γ τ else αp τ
      have hg₁c : g₁ (-c) = γ (-c) := by simp [g₁, show -c ≤ c by linarith]
      have g₂sol := IsSolOn.glue hv g₁sol (by rw [hαm0, hg₁c])
      refine ⟨_, g₂sol, fun τ hτ => ?_⟩
      have hmε : (0 : ℝ) ≤ m * ε := by positivity
      have hc₀c : c₀ ≤ c := le_min (by linarith) hc₀T
      have hτc : τ ≤ c := hτ.2.trans hc₀c
      have hτc' : -c ≤ τ := le_trans (by linarith) hτ.1
      by_cases h1 : τ ≤ -c
      · have : τ = -c := le_antisymm h1 hτc'
        simp only [h1, ↓reduceIte]
        rw [this, hαm0, ← this]; exact hγe hτ
      · simp only [h1, ↓reduceIte, g₁, hτc]; exact hγe hτ
  obtain ⟨m, hm⟩ := exists_nat_gt ((T - c₀) / ε)
  obtain ⟨γ, hγ, hγe⟩ := step m
  have : min (c₀ + m * ε) T = T := by
    apply min_eq_right
    have := (div_lt_iff₀ hε).mp hm
    linarith
  rw [this] at hγ
  exact ⟨γ, hγ, hγe⟩


/-- **Global existence from an a priori compact bound.** If `f` is `C¹` on the open set `U` and, for
every `T > 0`, all solutions from `x₀` on subintervals `[a,b] ∋ 0` of `[-T,T]` that stay in `U` in
fact stay in a fixed compact `K_T ⊆ U`, then there is a global solution in `U` through `x₀`. -/
theorem exists_global_of_apriori [CompleteSpace E] [ProperSpace E] {f : E → E} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {x₀ : E} (hx₀ : x₀ ∈ U)
    (hbd : ∀ T : ℝ, 0 < T → ∃ K : Set E, IsCompact K ∧ K ⊆ U ∧
      ∀ (γ : ℝ → E) (a b : ℝ), -T ≤ a → a ≤ 0 → 0 ≤ b → b ≤ T → γ 0 = x₀ →
        IsSolOn f U γ a b → ∀ t ∈ Icc a b, γ t ∈ K) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ ∀ t, γ t ∈ U ∧ HasDerivAt γ (f (γ t)) t := by
  let P : ℕ → (ℝ → E) → Prop := fun n γ => IsSolOn f U γ (-(n + 1 : ℝ)) (n + 1) ∧ γ 0 = x₀
  -- base: a solution on `[-1, 1]`
  have base : ∃ γ, P 0 γ := by
    obtain ⟨ε, hε, hloc⟩ := exists_uniform_local hU hf (isCompact_singleton (x := x₀))
      (singleton_subset_iff.mpr hx₀)
    obtain ⟨α, hα0, hα⟩ := hloc x₀ rfl 0
    obtain ⟨K, hK, hKU, hKb⟩ := hbd 1 one_pos
    have hsol : IsSolOn f U α (-min ε 1) (min ε 1) :=
      IsSolOn.mono (a := 0 - ε) (b := 0 + ε) hα (by linarith [min_le_left ε 1])
        (by linarith [min_le_left ε 1])
    obtain ⟨γ, hγ, hγe⟩ := exists_extend_Icc hU hf hK hKU hKb (le_min hε.le zero_le_one)
      (min_le_right _ _) hsol hα0
    refine ⟨γ, by simpa using hγ, ?_⟩
    rw [hγe ⟨by linarith [le_min hε.le zero_le_one], le_min hε.le zero_le_one⟩, hα0]
  have step : ∀ (n : ℕ) (γ : ℝ → E), ∃ γ' : ℝ → E,
      P n γ → P (n + 1) γ' ∧ EqOn γ' γ (Icc (-(n + 1 : ℝ)) (n + 1)) := by
    intro n γ
    by_cases hP : P n γ
    · obtain ⟨K, hK, hKU, hKb⟩ := hbd (n + 2) (by positivity)
      obtain ⟨γ', hγ', hγ'e⟩ := exists_extend_Icc hU hf hK hKU hKb (by positivity)
        (by linarith) hP.1 hP.2
      refine ⟨γ', fun _ => ⟨?_, hγ'e⟩⟩
      have e : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
      refine ⟨?_, ?_⟩
      · show IsSolOn f U γ' (-(((n + 1 : ℕ) : ℝ) + 1)) (((n + 1 : ℕ) : ℝ) + 1)
        rw [e]; exact hγ'
      rw [hγ'e ⟨by linarith, by linarith⟩, hP.2]
    · exact ⟨γ, fun h => absurd h hP⟩
  obtain ⟨γb, hγb⟩ := base
  choose F hF using step
  let seq : ℕ → ℝ → E := fun n => Nat.rec (motive := fun _ => ℝ → E) γb (fun k γ => F k γ) n
  have hseq0 : seq 0 = γb := rfl
  have hseqS : ∀ n, seq (n + 1) = F n (seq n) := fun _ => rfl
  have hP : ∀ n, P n (seq n) := by
    intro n
    induction n with
    | zero => exact hγb
    | succ n ih => rw [hseqS]; exact (hF n (seq n) ih).1
  have hagree1 : ∀ n, EqOn (seq (n + 1)) (seq n) (Icc (-(n + 1 : ℝ)) (n + 1)) := fun n => by
    rw [hseqS]; exact (hF n (seq n) (hP n)).2
  have hagree : ∀ n k, EqOn (seq (n + k)) (seq n) (Icc (-(n + 1 : ℝ)) (n + 1)) := by
    intro n k
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      intro s hs
      rw [← add_assoc, hagree1 (n + k) ⟨le_trans (by push_cast; linarith) hs.1,
        hs.2.trans (by push_cast; linarith)⟩, ih hs]
  let G : ℝ → E := fun t => seq ⌈|t|⌉₊ t
  have hloc : ∀ t, G =ᶠ[𝓝 t] seq ⌈|t|⌉₊ := by
    intro t
    set N := ⌈|t|⌉₊
    have hN : |t| < N + 1 := by have := Nat.le_ceil |t|; linarith
    have hnb : Ioo (-(N + 1 : ℝ)) (N + 1) ∈ 𝓝 t :=
      Ioo_mem_nhds (by linarith [neg_abs_le t]) (by linarith [le_abs_self t])
    filter_upwards [hnb] with s hs
    set M := ⌈|s|⌉₊
    show seq M s = seq N s
    rcases le_total M N with hMN | hNM
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hMN
      have hsM : |s| ≤ M := Nat.le_ceil |s|
      rw [hk]
      exact (hagree M k ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩).symm
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hNM
      rw [hk]
      exact hagree N k ⟨hs.1.le, hs.2.le⟩
  refine ⟨G, ?_, fun t => ?_⟩
  · show seq ⌈|(0 : ℝ)|⌉₊ 0 = x₀
    simpa using (hP 0).2
  · set N := ⌈|t|⌉₊
    have hN : |t| < N + 1 := by have := Nat.le_ceil |t|; linarith
    have ht : t ∈ Icc (-(N + 1 : ℝ)) (N + 1) :=
      ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    obtain ⟨hU', hd⟩ := (hP N).1 t ht
    refine ⟨hU', ?_⟩
    have hd' : HasDerivAt (seq N) (f (seq N t)) t :=
      hd.hasDerivAt (Icc_mem_nhds (by linarith [neg_abs_le t]) (by linarith [le_abs_self t]))
    exact hd'.congr_of_eventuallyEq (hloc t)

end KineticRiesz.ODECont
