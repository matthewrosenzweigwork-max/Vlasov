module

public import KineticRiesz.Impl.LaneE.C4Unif

/-!
# th:main approximation chain, C4.1 node H1.e: exclusion of the support exit (source l.5334-5336)

"The characteristic maps starting on `supp F₀` are uniformly close by the Lipschitz bound for `E`. This excludes the support
exit." Under the smallness `hsmall` (constants independent of the cut `B`), the stopping condition of C4Unif.unif_le holds on
all of `[0,b]` with radius `R₀ + 1`. Uniform continuity of the radius function on a compact set gives a uniform time step;
on each step unif_le plus C4Traj.traj_dist_int / traj_dist_int_mid improve the radius `R₀ + 1` to `R₀ + 1/2`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open MeasureTheory Set Metric
open scoped ENNReal NNReal

variable {d : ℕ}

/-- H1.e, exclusion of the support exit (source l.5334-5336): if the cut is close enough to `1` in the sense `hsmall`
(`ω → 0` as `η → 0`, constants independent of `B`), the stopping condition `hpath` of `unif_le` holds on the whole
interval `[0,b]` with radius `R₀ + 1`, `R₀` bounding the reference paths from `tsupport F₀`. Route: uniform continuity of the
radius function on a compact set gives a uniform time step `ρ / 2`; on each step `unif_le` and the trajectory comparisons
`traj_dist_int` / `traj_dist_int_mid` improve the radius bound `R₀ + 1` to `R₀ + 1/2`. -/
theorem exit_excl {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d)
    {F₀ B : Phase d → ℝ} (hF₀0 : ∀ z, 0 ≤ F₀ z) (hF₀c : HasCompactSupport F₀) {L : ℝ≥0}
    (hL : LipschitzWith L F₀) {M : ℝ} (hM : ∀ z, F₀ z ≤ M) (hB0 : ∀ z, 0 ≤ B z)
    (hB1 : ∀ z, B z ≤ 1) {m : ℝ} (hm : 0 < m) {b : ℝ} (hb : 0 < b) {f g : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 F₀ 0 b f)
    (hg : IsSmoothRieszSol s 1 (fun z => B z * F₀ z / m) 0 b g)
    {Φ Ψ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
    (hΨ : IsSmoothCharFlow s 1 g 0 b Ψ) {K : ℝ≥0}
    (hV : ∀ u ∈ Icc (0 : ℝ) b,
      LipschitzWith K (fun z : Phase d => (z.2, rieszFieldSmooth s (f u) z.1)))
    {R₀ : ℝ} (hR₀0 : 0 ≤ R₀) (hR₀ : ∀ v ∈ Icc (0 : ℝ) b, ∀ z ∈ tsupport F₀, ‖Φ v z‖ ≤ R₀)
    {η : ℝ} (hη : 0 < η) (hηB : ∫ z, |B z * F₀ z / m - F₀ z| ≤ η)
    (hsmall : Real.exp (K * b) * (b * (unifOmega d s m M (R₀ + 1) η *
      Real.exp (unifRate d s L K b (R₀ + 1) * b))) ≤ 1 / 2) :
    ∀ u ∈ Icc (0 : ℝ) b, ∀ v ∈ Icc (0 : ℝ) u, ∀ z z', Ψ u z = Φ u z' →
      (F₀ z ≠ 0 ∨ F₀ z' ≠ 0) → ‖Ψ v z‖ ≤ R₀ + 1 := by
  have hs := X5b.lemRange_of hs0 hsd
  have hR0 : 0 ≤ R₀ + 1 := by linarith
  obtain ⟨Y, Yi, hYc, hYic, hYinv, hΦY, -, -, -⟩ := flow_rep hs hb hf hΦ
  obtain ⟨Z, Zi, hZc, hZic, hZinv, hΨZ, -, -, -⟩ := flow_rep hs hb hg hΨ
  have hΦ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) f 0 b Φ := hΦ
  have hΨ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) g 0 b Ψ := hΨ
  have hb0 : (0 : ℝ) ∈ Icc (0 : ℝ) b := ⟨le_rfl, hb.le⟩
  -- the radius function and its compact domain
  obtain ⟨H, hHeq⟩ : ∃ H : ℝ × ℝ × Phase d → ℝ,
      H = fun p => max ‖Z p.2.1 p.2.2‖ ‖Z p.2.1 (Zi p.1 (Y p.1 p.2.2))‖ := ⟨_, rfl⟩
  have hH : ∀ u v z', H (u, v, z') = max ‖Z v z'‖ ‖Z v (Zi u (Y u z'))‖ := fun u v z' => by
    subst hHeq; rfl
  have hHc : Continuous H := by
    subst hHeq
    have h1 : Continuous fun p : ℝ × ℝ × Phase d => Z p.2.1 p.2.2 :=
      hZc.comp (continuous_snd.fst.prodMk continuous_snd.snd)
    have hY' : Continuous fun p : ℝ × ℝ × Phase d => Y p.1 p.2.2 :=
      hYc.comp (continuous_fst.prodMk continuous_snd.snd)
    have hZi' : Continuous fun p : ℝ × ℝ × Phase d => Zi p.1 (Y p.1 p.2.2) :=
      hZic.comp (continuous_fst.prodMk hY')
    have h2 : Continuous fun p : ℝ × ℝ × Phase d => Z p.2.1 (Zi p.1 (Y p.1 p.2.2)) :=
      hZc.comp (continuous_snd.fst.prodMk hZi')
    exact h1.norm.max h2.norm
  obtain ⟨C, hCeq⟩ : ∃ C : Set (ℝ × ℝ × Phase d),
      C = {p | 0 ≤ p.2.1 ∧ p.2.1 ≤ p.1 ∧ p.1 ≤ b ∧ p.2.2 ∈ tsupport F₀} := ⟨_, rfl⟩
  have hC : ∀ u v z', (u, v, z') ∈ C ↔ (0 ≤ v ∧ v ≤ u ∧ u ≤ b ∧ z' ∈ tsupport F₀) :=
    fun u v z' => by subst hCeq; exact Iff.rfl
  have hCc : IsCompact C := by
    subst hCeq
    refine ((isCompact_Icc (a := (0 : ℝ)) (b := b)).prod ((isCompact_Icc (a := (0 : ℝ)) (b := b)).prod
      (show IsCompact (tsupport F₀) from hF₀c))).of_isClosed_subset
      ?_ ?_
    · exact (isClosed_le continuous_const continuous_snd.fst).inter
        ((isClosed_le continuous_snd.fst continuous_fst).inter
        ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_tsupport F₀).preimage continuous_snd.snd)))
    · rintro p ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1.trans h2, h3⟩, ⟨h1, h2.trans h3⟩, h4⟩
  obtain ⟨ρ, hρ, hUC⟩ := Metric.uniformContinuousOn_iff.1
    (hCc.uniformContinuousOn_of_continuous hHc.continuousOn) (1 / 2) (by norm_num)
  -- the stopping condition of `unif_le` from a radius bound on `C`
  have hpathOf : ∀ τ ∈ Icc (0 : ℝ) b,
      (∀ u v z', (u, v, z') ∈ C → u ≤ τ → H (u, v, z') ≤ R₀ + 1) →
      ∀ u ∈ Icc (0 : ℝ) τ, ∀ v ∈ Icc (0 : ℝ) u, ∀ z z', Ψ u z = Φ u z' →
        (F₀ z ≠ 0 ∨ F₀ z' ≠ 0) → ‖Ψ v z‖ ≤ R₀ + 1 := by
    intro τ hτ hgood u hu v hv z z' hzz h
    have hub : u ∈ Icc (0 : ℝ) b := ⟨hu.1, hu.2.trans hτ.2⟩
    have hvb : v ∈ Icc (0 : ℝ) b := ⟨hv.1, hv.2.trans hub.2⟩
    rw [hΨZ v hvb]
    rcases h with h | h
    · have hp := hgood u v z ((hC u v z).2 ⟨hv.1, hv.2, hub.2, subset_tsupport _ h⟩) hu.2
      rw [hH] at hp
      exact (le_max_left _ _).trans hp
    · have hp := hgood u v z' ((hC u v z').2 ⟨hv.1, hv.2, hub.2, subset_tsupport _ h⟩) hu.2
      have hz : Zi u (Y u z') = z := by
        rw [← hΦY u hub, ← hzz, hΨZ u hub]; exact (hZinv u).1 z
      rw [hH, hz] at hp
      exact (le_max_right _ _).trans hp
  -- improvement on one interval
  have hA : ∀ τ ∈ Icc (0 : ℝ) b, unifRate d s L K τ (R₀ + 1) ≤ unifRate d s L K b (R₀ + 1) :=
    fun τ hτ => by
      unfold unifRate
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hτ.2 K.2))
        (mul_nonneg (sliceConst_nonneg hsd _) L.2)
  have hω0 : 0 ≤ unifOmega d s m M (R₀ + 1) η :=
    mul_nonneg (X5d.massConst_nonneg hsd _) (Real.rpow_nonneg hη.le _)
  have hder : ∀ {h : ℝ → Phase d → ℝ} {Θ : ℝ → Phase d → Phase d},
      IsSmoothCharFlowExt s 1 (fun _ _ => 0) h 0 b Θ → ∀ c ∈ Icc (0 : ℝ) b, ∀ z, ∀ u ∈ Icc (0 : ℝ) c,
      HasDerivWithinAt (fun r => Θ r z)
        ((fun u (y : Phase d) => (y.2, rieszFieldSmooth s (h u) y.1)) u (Θ u z)) (Icc 0 c) u := by
    intro h Θ hΘ c hc z u hu
    have hsub : Icc (0 : ℝ) c ⊆ Icc 0 b := Icc_subset_Icc le_rfl hc.2
    have := (hΘ.2 z u (hsub hu)).mono hsub
    simpa only [one_smul, add_zero] using this
  have improve : ∀ τ ∈ Icc (0 : ℝ) b,
      (∀ u v z', (u, v, z') ∈ C → u ≤ τ → H (u, v, z') ≤ R₀ + 1) →
      ∀ u v z', (u, v, z') ∈ C → u ≤ τ → H (u, v, z') ≤ R₀ + 1 / 2 := by
    intro τ hτ hgood
    have hU := (unif_le hs0 hsd hF₀0 hF₀c hL hM hB0 hB1 hm hb hf hg hΦ hΨ hτ
      (fun u hu => hV u ⟨hu.1, hu.2.trans hτ.2⟩) hR0 (hpathOf τ hτ hgood) hη hηB).1
    set ω := unifOmega d s m M (R₀ + 1) η with hωdef
    set A := unifRate d s L K τ (R₀ + 1) with hAdef
    have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg (sliceConst_nonneg hsd _) L.2) (Real.exp_pos _).le
    have hδc : Continuous (fun r => ω * Real.exp (A * r)) := by fun_prop
    have hdev : ∀ a c, 0 ≤ a → a ≤ c → c ≤ τ →
        Real.exp (K * (c - a)) * ∫ r in a..c, ω * Real.exp (A * r) ≤ 1 / 2 := by
      intro a c ha hac hc
      have hI : ∫ r in a..c, ω * Real.exp (A * r) ≤ (c - a) * (ω * Real.exp (A * c)) := by
        have := intervalIntegral.integral_mono_on hac (hδc.intervalIntegrable (μ := volume) a c)
          (intervalIntegrable_const (c := ω * Real.exp (A * c))) (fun r hr =>
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hr.2 hA0)) hω0)
        rwa [intervalIntegral.integral_const, smul_eq_mul] at this
      have hcb : c ≤ b := hc.trans hτ.2
      have h1 : Real.exp (K * (c - a)) ≤ Real.exp (K * b) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) K.2)
      have h2 : (c - a) * (ω * Real.exp (A * c)) ≤
          b * (ω * Real.exp (unifRate d s L K b (R₀ + 1) * b)) := by
        refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hω0)
          (mul_nonneg hω0 (Real.exp_pos _).le) hb.le
        exact mul_le_mul (hA τ hτ) hcb (by linarith) (le_trans hA0 (hA τ hτ))
      have hI0 : 0 ≤ ∫ r in a..c, ω * Real.exp (A * r) :=
        intervalIntegral.integral_nonneg hac fun r _ => mul_nonneg hω0 (Real.exp_pos _).le
      calc Real.exp (K * (c - a)) * ∫ r in a..c, ω * Real.exp (A * r)
          ≤ Real.exp (K * b) * (b * (ω * Real.exp (unifRate d s L K b (R₀ + 1) * b))) :=
            mul_le_mul h1 (hI.trans h2) hI0 (Real.exp_pos _).le
        _ ≤ 1 / 2 := hsmall
    have hgap : ∀ r ∈ Icc (0 : ℝ) τ, ∀ y : Phase d, ‖y‖ ≤ R₀ + 1 →
        ‖((y.2, rieszFieldSmooth s (g r) y.1) : Phase d) - (y.2, rieszFieldSmooth s (f r) y.1)‖ ≤
          ω * Real.exp (A * r) := by
      intro r hr y hy
      have e : ((y.2, rieszFieldSmooth s (g r) y.1) : Phase d) - (y.2, rieszFieldSmooth s (f r) y.1) =
          ((0 : Pos d), rieszFieldSmooth s (g r) y.1 - rieszFieldSmooth s (f r) y.1) := by
        ext <;> simp
      have hx := hU r hr y.1 ((norm_fst_le y).trans hy)
      rw [e, Prod.norm_def, norm_zero]
      exact max_le ((norm_nonneg _).trans hx) hx
    intro u v z' hp hpτ
    obtain ⟨hv0, hvu, hub', hz'⟩ := (hC u v z').1 hp
    have hub : u ∈ Icc (0 : ℝ) b := ⟨hv0.trans hvu, hub'⟩
    have hvb : v ∈ Icc (0 : ℝ) b := ⟨hv0, hvu.trans hub'⟩
    have hτv : v ≤ τ := hvu.trans hpτ
    rw [hH]
    refine max_le ?_ ?_
    · have key := traj_dist_int (V := fun r (y : Phase d) => (y.2, rieszFieldSmooth s (f r) y.1))
        (W := fun r (y : Phase d) => (y.2, rieszFieldSmooth s (g r) y.1)) (K := K) (T := v)
        (φ := fun r => Φ r z') (ψ := fun r => Ψ r z') (δ := fun r => ω * Real.exp (A * r)) hδc
        (fun r hr => hV r ⟨hr.1, hr.2.trans hvb.2⟩) (hder hΦ' v hvb z') (hder hΨ' v hvb z')
        (fun r hr => by
          have hrb : r ∈ Icc (0 : ℝ) b := ⟨hr.1, hr.2.trans hvb.2⟩
          refine hgap r ⟨hr.1, hr.2.trans hτv⟩ _ ?_
          have hp' := hgood r r z' ((hC r r z').2 ⟨hr.1, le_rfl, hrb.2, hz'⟩) (hr.2.trans hτv)
          rw [hH] at hp'
          rw [hΨZ r hrb]
          exact (le_max_left _ _).trans hp')
        (by simp only [hΦ'.1, hΨ'.1]) v ⟨hv0, le_rfl⟩
      have hd := hdev 0 v le_rfl hv0 hτv
      rw [sub_zero] at hd
      rw [← hΨZ v hvb]
      have hΦv := hR₀ v hvb z' hz'
      calc ‖Ψ v z'‖ = ‖(Ψ v z' - Φ v z') + Φ v z'‖ := by rw [sub_add_cancel]
        _ ≤ ‖Ψ v z' - Φ v z'‖ + ‖Φ v z'‖ := norm_add_le _ _
        _ ≤ 1 / 2 + R₀ := add_le_add (key.trans hd) hΦv
        _ = R₀ + 1 / 2 := by ring
    · have hmeet : Φ u z' = Ψ u (Zi u (Y u z')) := by
        rw [hΦY u hub, hΨZ u hub]; exact ((hZinv u).2 _).symm
      have key := traj_dist_int_mid (V := fun r (y : Phase d) => (y.2, rieszFieldSmooth s (f r) y.1))
        (W := fun r (y : Phase d) => (y.2, rieszFieldSmooth s (g r) y.1)) (K := K) (t := u) (v := v)
        (φ := fun r => Φ r z') (ψ := fun r => Ψ r (Zi u (Y u z')))
        (δ := fun r => ω * Real.exp (A * r)) ⟨hv0, hvu⟩ hδc
        (fun r hr => hV r ⟨hr.1, hr.2.trans hub.2⟩) (hder hΦ' u hub z') (hder hΨ' u hub _)
        (fun r hr => by
          have hrb : r ∈ Icc (0 : ℝ) b := ⟨hr.1, hr.2.trans hub.2⟩
          refine hgap r ⟨hr.1, hr.2.trans hpτ⟩ _ ?_
          have hp' := hgood u r z' ((hC u r z').2 ⟨hr.1, hr.2, hub.2, hz'⟩) hpτ
          rw [hH] at hp'
          rw [hΨZ r hrb]
          exact (le_max_right _ _).trans hp')
        hmeet
      have hd := hdev v u hv0 hvu hpτ
      rw [← hΨZ v hvb]
      have hΦv := hR₀ v hvb z' hz'
      calc ‖Ψ v (Zi u (Y u z'))‖ = ‖(Ψ v (Zi u (Y u z')) - Φ v z') + Φ v z'‖ := by
            rw [sub_add_cancel]
        _ ≤ ‖Ψ v (Zi u (Y u z')) - Φ v z'‖ + ‖Φ v z'‖ := norm_add_le _ _
        _ ≤ 1 / 2 + R₀ := add_le_add (key.trans hd) hΦv
        _ = R₀ + 1 / 2 := by ring
  -- extension by the uniform step `ρ / 2`
  have extend : ∀ τ, 0 ≤ τ →
      (∀ u v z', (u, v, z') ∈ C → u ≤ τ → H (u, v, z') ≤ R₀ + 1 / 2) →
      ∀ u v z', (u, v, z') ∈ C → u ≤ τ + ρ / 2 → H (u, v, z') ≤ R₀ + 1 := by
    intro τ hτ0 hgood u v z' hp hpτ
    obtain ⟨hv0, hvu, hub, hz'⟩ := (hC u v z').1 hp
    have hq : (min u τ, min v τ, z') ∈ C :=
      (hC _ _ _).2 ⟨le_min hv0 hτ0, min_le_min_right τ hvu, (min_le_left _ _).trans hub, hz'⟩
    have hd1 : ∀ x : ℝ, 0 ≤ x → x ≤ τ + ρ / 2 → dist x (min x τ) ≤ ρ / 2 := fun x hx0 hx => by
      rw [Real.dist_eq]
      rcases le_total x τ with h | h
      · rw [min_eq_left h, sub_self, abs_zero]; linarith
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; linarith
    have hdist : dist ((u, v, z') : ℝ × ℝ × Phase d) (min u τ, min v τ, z') < ρ := by
      rw [Prod.dist_eq, Prod.dist_eq, dist_self]
      exact max_lt (lt_of_le_of_lt (hd1 u (hv0.trans hvu) hpτ) (by linarith))
        (max_lt (lt_of_le_of_lt (hd1 v hv0 (hvu.trans hpτ)) (by linarith)) hρ)
    have h1 := hUC _ hp _ hq hdist
    rw [Real.dist_eq] at h1
    have h2 := hgood _ _ _ hq (min_le_right _ _)
    linarith [(abs_lt.1 h1).2]
  have hstep : ∀ τ ∈ Icc (0 : ℝ) b,
      (∀ u v z', (u, v, z') ∈ C → u ≤ τ → H (u, v, z') ≤ R₀ + 1 / 2) →
      ∀ u v z', (u, v, z') ∈ C → u ≤ min (τ + ρ / 2) b → H (u, v, z') ≤ R₀ + 1 / 2 := by
    intro τ hτ hgood
    have hm : min (τ + ρ / 2) b ∈ Icc (0 : ℝ) b :=
      ⟨le_min (by linarith [hτ.1]) hb.le, min_le_right _ _⟩
    exact improve _ hm fun u v z' hp hu => extend τ hτ.1 hgood u v z' hp (hu.trans (min_le_left _ _))
  have hbase : ∀ u v z', (u, v, z') ∈ C → u ≤ 0 → H (u, v, z') ≤ R₀ + 1 / 2 := by
    intro u v z' hp hu
    obtain ⟨hv0, hvu, -, hz'⟩ := (hC u v z').1 hp
    have hu0 : u = 0 := le_antisymm hu (hv0.trans hvu)
    have hv0' : v = 0 := le_antisymm (hvu.trans hu) hv0
    subst hu0 hv0'
    have hZ0 : ∀ z, Z 0 z = z := fun z => by rw [← hΨZ 0 hb0]; exact hΨ'.1 z
    have hY0 : Y 0 z' = z' := by rw [← hΦY 0 hb0]; exact hΦ'.1 z'
    have hZi0 : Zi 0 z' = z' := by
      have := (hZinv 0).1 z'; rwa [hZ0] at this
    rw [hH, hY0, hZi0, hZ0, max_self]
    have := hR₀ 0 hb0 z' hz'
    rw [hΦ'.1] at this
    linarith
  have hall : ∀ k : ℕ, ∀ u v z', (u, v, z') ∈ C → u ≤ min ((k : ℝ) * (ρ / 2)) b →
      H (u, v, z') ≤ R₀ + 1 / 2 := by
    intro k
    induction k with
    | zero =>
      intro u v z' hp hu
      refine hbase u v z' hp (hu.trans ?_)
      simp
    | succ k ih =>
      have hk : min ((k : ℝ) * (ρ / 2)) b ∈ Icc (0 : ℝ) b :=
        ⟨le_min (by positivity) hb.le, min_le_right _ _⟩
      have h := hstep _ hk ih
      intro u v z' hp hu
      refine h u v z' hp (hu.trans (le_min ?_ (min_le_right _ _)))
      push_cast
      rcases le_total ((k : ℝ) * (ρ / 2)) b with hkb | hkb
      · rw [min_eq_left hkb]
        exact (min_le_left _ _).trans (by linarith)
      · rw [min_eq_right hkb]
        exact (min_le_right _ _).trans (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_ge (b / (ρ / 2))
  have hkb : min ((k : ℝ) * (ρ / 2)) b = b :=
    min_eq_right (by rwa [div_le_iff₀ (by positivity)] at hk)
  have hGb : ∀ u v z', (u, v, z') ∈ C → u ≤ b → H (u, v, z') ≤ R₀ + 1 := fun u v z' hp hu => by
    have := hall k u v z' hp (by rw [hkb]; exact hu)
    linarith
  intro u hu v hv z z' hzz h
  exact hpathOf b ⟨hb.le, le_rfl⟩ hGb u hu v hv z z' hzz h

end KineticRiesz.Impl.LaneE.C4
