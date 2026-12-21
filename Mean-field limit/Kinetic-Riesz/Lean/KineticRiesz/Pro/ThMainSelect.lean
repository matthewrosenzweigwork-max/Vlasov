module

public import KineticRiesz.Pro.ThMainTime
public import KineticRiesz.Impl.LaneE.C4EasyExport
public import KineticRiesz.Impl.LaneE.CriterionHellinger
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

theorem select {F : ℕ → ℕ → Prop} (h : ∀ j, ∀ᶠ n in atTop, F j n) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ ∀ᶠ n in atTop, F (m n) n := by
  choose b hb using fun j => eventually_atTop.1 (h j)
  let m (n : ℕ) := Nat.findGreatest (fun k => b k ≤ n) n
  refine ⟨m, tendsto_atTop_atTop.2 (fun i => ⟨max i (b i), fun n hn =>
    Nat.le_findGreatest (le_of_max_le_left hn) (le_of_max_le_right hn)⟩), ?_⟩
  filter_upwards [eventually_ge_atTop (b 0)] with n hn
  exact hb _ n (Nat.findGreatest_spec (P := fun k => b k ≤ n) (Nat.zero_le n) hn)

theorem diagonal (E : ℕ → ℕ → ℕ → ℝ≥0∞)
    (h : ∀ j k, Tendsto (E j k) atTop (𝓝 0)) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      ∀ k, Tendsto (fun n => E (m n) k n) atTop (𝓝 0) := by
  obtain ⟨ε, -, hp, ht⟩ := exists_seq_strictAnti_tendsto' (show (0:ℝ≥0∞) < 1 from zero_lt_one)
  have h' : ∀ j, ∀ᶠ n in atTop, ∀ k ≤ j, E j k n ≤ ε j := by
    intro j
    exact (eventually_all_finite (finite_Iic j)).2 fun k _ =>
      ENNReal.tendsto_nhds_zero.1 (h j k) (ε j) (hp j).1
  obtain ⟨m,hm,hs⟩ := select h'
  refine ⟨m, hm, fun k => tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ht.comp hm) (Eventually.of_forall fun _ => zero_le) ?_⟩
  filter_upwards [hs, hm.eventually (eventually_ge_atTop k)] with n hn hkn
  exact hn k hkn


theorem choose_dates {u : ℕ → ℝ≥0∞} {r : ℝ≥0∞}
    (hu : ∀ j, 0 < u j) (h : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < r →
      ∀ᶠ j in atTop, ENNReal.ofReal T < u j) :
    ∃ (m : ℕ → ℕ) (S : ℕ → ℝ), Tendsto m atTop atTop ∧
      (∀ j, 0 < S j ∧ ENNReal.ofReal (S j) < u (m j)) ∧
      ∀ T : ℝ, 0 < T → ENNReal.ofReal T < r → ∀ᶠ j in atTop, T ≤ S j := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ r) with he | hr
  · choose v hv using fun j => exists_between (hu j)
    refine ⟨id, fun j => (v j).toReal, tendsto_id, fun j => ?_, ?_⟩
    · have hne := (lt_of_lt_of_le (hv j).2 le_top).ne
      exact ⟨ENNReal.toReal_pos (hv j).1.ne' hne, by
        rw [ENNReal.ofReal_toReal hne]; exact (hv j).2⟩
    · intro T _ hT
      exact (not_lt_of_ge (he ▸ zero_le) hT).elim
  obtain ⟨v, -, hv, ht⟩ := exists_seq_strictMono_tendsto' hr
  have hne (j) := (lt_of_lt_of_le (hv j).2 le_top).ne
  have hp (j) := ENNReal.toReal_pos (hv j).1.ne' (hne j)
  choose m hm using fun j => ((eventually_ge_atTop j).and
    (h _ (hp j) (by rw [ENNReal.ofReal_toReal (hne j)]; exact (hv j).2))).exists
  refine ⟨m, fun j => (v j).toReal, tendsto_atTop_mono (fun j => (hm j).1) tendsto_id,
    fun j => ⟨hp j, (hm j).2⟩, ?_⟩
  intro T hT hTr
  filter_upwards [ht.eventually_const_lt hTr] with j hj
  exact ((ENNReal.ofReal_lt_iff_lt_toReal hT.le (hne j)).1 hj).le
variable {q : ℕ} {hq : 2*q ≤ d} {μ f : Phase d → ℝ}
theorem bump_props (hμ : BumpForm q hq μ) :
    IsProbDensity μ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ ∧ HasCompactSupport μ := by
  rcases hμ with ⟨c,g,hμ⟩
  have hb : BumpWith q hq c g μ := hμ
  refine ⟨⟨LaneA.bumpWith_nonneg hb, LaneA.bumpWith_integrable hb, ?_⟩,
    LaneA.bumpWith_contDiff hb, LaneA.bumpWith_hasCompactSupport hb⟩
  have hm := hb.2.2.2.2.2.2
  rw [← ofReal_integral_eq_lintegral_ofReal (LaneA.bumpWith_integrable hb)
    (ae_of_all _ (LaneA.bumpWith_nonneg hb))] at hm
  exact ENNReal.ofReal_eq_one.1 hm

theorem bump_time (hs0 : 0 ≤ s) (hs : s < (d:ℝ)-1) (hμ : BumpForm q hq μ) :
    0 < rieszTMax s μ := by
  obtain ⟨hp, hsmooth, hc⟩ := bump_props hμ
  have hsd : s+1 < d := by linarith
  have ht : 0 < smoothLifespanFwd s 1 μ := by
    have hloc := (Impl.LaneA.lem_local s (Impl.LaneE.X5b.lemRange_of hs0 hsd) μ hp
      (Or.inl ⟨hsmooth, hc⟩)).2.2.2 hc 1
    by_contra! h
    exact hloc.1 (lt_of_le_of_lt h ENNReal.zero_lt_top)
      ⟨0, 0, fun b hb => (not_lt_of_ge (h.trans zero_le) hb).elim⟩
  obtain ⟨v,hv,hv'⟩ := exists_between ht
  have hvf := (hv'.trans_le le_top).ne
  obtain ⟨Φ,hΦ,-⟩ := Impl.LaneE.X5s.exists_good hs0 hsd hp.1 hc (T := v.toReal)
    (by rwa [ENNReal.ofReal_toReal hvf])
  simp only [rieszTMax, lt_iSup_iff]
  refine ⟨v.toNNReal, ⟨Φ,hΦ⟩, ?_⟩
  simpa [ENNReal.coe_toNNReal hvf] using hv


def Bumps (s : ℝ) (q : ℕ) (hq : 2*q ≤ d) (f : Phase d → ℝ) : Prop :=
  ∃ (u : ℕ → Phase d → ℝ) (a : ℕ → ℝ),
    (∀ j, BumpForm q hq (u j)) ∧
    (∀ j, 0 < a j) ∧ (∀ j, a j < 1) ∧ Tendsto a atTop (𝓝 1) ∧
    (∀ j, ∀ᵐ z, a j * u j z ≤ f z) ∧
    ∀ T : ℝ, 0 < T → ENNReal.ofReal T < rieszTMax s f →
      ∃ Φ : ℝ → Phase d → Phase d, ∃ hΦ : IsRieszCharSol s f T Φ,
        (∀ Φ', IsRieszCharSol s f T Φ' → ∀ t ∈ Icc (0:ℝ) T, Φ' t = Φ t) ∧
        ∃ (Ψ : ℕ → ℝ → Phase d → Phase d)
          (hc : ∀ j, ContinuousOn (Function.uncurry (Ψ j)) (Icc 0 T ×ˢ univ)),
          (∀ᶠ j in atTop, IsRieszCharSol s (u j) T (Ψ j)) ∧
          (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc (0:ℝ) T, ∀ z,
            u j z ≠ 0 → ‖Φ t z - Ψ j t z‖ ≤ ε) ∧
          (∀ φ : BoundedContinuousFunction C(Icc (0 : ℝ) T, Phase d) ℝ,
            Tendsto (fun j => ∫ z, φ (charPathOf (hc j) z) ∂(densMeas (u j)))
              atTop (𝓝 (∫ z, φ (charPathOf hΦ.flow_continuous z) ∂(densMeas f)))) ∧
          ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ j in atTop, ∀ t : Icc (0 : ℝ) T,
            etvDist (pushDensity (u j) (Ψ j) t) (pushDensity f Φ t) ≤ ε


theorem shrink {a : ℕ → ℝ} {u : ℕ → Phase d → ℝ} (ha : ∀ j, 0 < a j)
    (ht : Tendsto a atTop (𝓝 1)) (hu : ∀ j, IsProbDensity (u j))
    (hle : ∀ j, ∀ᵐ z, a j * u j z ≤ f z) :
    ∃ b : ℕ → ℝ, (∀ j, 0 < b j) ∧ (∀ j, b j < 1) ∧ Tendsto b atTop (𝓝 1) ∧
      (∀ j, ∀ᵐ z, b j * u j z ≤ f z) := by
  obtain ⟨v,-,hv,h⟩ := exists_seq_strictMono_tendsto' (show (0:ℝ) < 1 from zero_lt_one)
  refine ⟨fun j => min (a j) (v j), fun j => lt_min (ha j) (hv j).1,
    fun j => lt_of_le_of_lt (min_le_right _ _) (hv j).2, by simpa using ht.min h, ?_⟩
  intro j
  filter_upwards [hle j] with z hz
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) ((hu j).1 z)).trans hz

theorem date_bound {u : ℕ → Phase d → ℝ} (h : ∀ T : ℝ, 0 < T →
    ENNReal.ofReal T < rieszTMax s f →
    ∃ Ψ : ℕ → ℝ → Phase d → Phase d, ∀ᶠ j in atTop, IsRieszCharSol s (u j) T (Ψ j)) :
    ∀ T : ℝ, 0 < T → ENNReal.ofReal T < rieszTMax s f →
    ∀ᶠ j in atTop, ENNReal.ofReal T < rieszTMax s (u j) := by
  intro T hT hlt
  obtain ⟨v,hv,hv'⟩ := exists_between hlt
  have hvf := (hv'.trans_le le_top).ne
  have hv0 := (ENNReal.ofReal_pos.2 hT).trans hv
  obtain ⟨Ψ,hΨ⟩ := h v.toReal (ENNReal.toReal_pos hv0.ne' hvf)
    (by rwa [ENNReal.ofReal_toReal hvf])
  filter_upwards [hΨ] with j hj
  simp only [rieszTMax, lt_iSup_iff]
  exact ⟨v.toNNReal, ⟨Ψ j,hj⟩, by rwa [ENNReal.coe_toNNReal hvf]⟩

