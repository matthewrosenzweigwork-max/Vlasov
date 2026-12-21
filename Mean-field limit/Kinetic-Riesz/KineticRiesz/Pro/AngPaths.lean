module
public import KineticRiesz.Pro.AngVisit
public import KineticRiesz.Pro.CutLife
public import KineticRiesz.Pro.CutMass

/-! Velocity and transversality along the cut flow. Compare to the uncut flow
via the exit, stability and displacement estimates for C4. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Set Metric
open scoped NNReal ENNReal
open KineticRiesz.Impl.LaneA.LemEst

namespace KineticRiesz.Impl.LaneE.C4

theorem ang_plane_paths {d q : ℕ} {s b c A : ℝ} (hq : 2*q ≤ d)
    {g : ℝ → Phase d → ℝ} {Ψ : ℝ → Phase d → Phase d} (hΨ : IsSmoothCharFlow s 1 g 0 b Ψ)
    {z : Phase d} {Φ : ℝ → Phase d → Phase d}
    (hclose : ∀ t ∈ Icc 0 b, ‖Ψ t z - Φ t z‖ ≤ c)
    (htr : ∀ t ∈ Icc 0 b, ∀ k, 4*c ≤ max ‖pvec hq k (Φ t z).1‖ ‖pvec hq k (Φ t z).2‖)
    (hacc : ∀ t ∈ Icc 0 b, ‖rieszFieldSmooth s (g t) (Ψ t z).1‖ ≤ A)
    {a : ℝ} (ha : a ≤ b) :
    PlanePaths hq a c (2*A) (fun t => (Ψ t z).1) (fun t => (Ψ t z).2) := by
  have hΨ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) g 0 b Ψ := hΨ
  have hsub : Icc (0 : ℝ) a ⊆ Icc 0 b := Icc_subset_Icc le_rfl ha
  have hd : ∀ t ∈ Icc 0 a, HasDerivWithinAt (fun r => Ψ r z)
      ((Ψ t z).2, rieszFieldSmooth s (g t) (Ψ t z).1) (Icc 0 a) t := by
    intro t ht
    simpa only [one_smul, add_zero] using (hΨ'.2 z t (hsub ht)).mono hsub
  intro k
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (ixA hq k)).hasFDerivAt.comp_hasDerivWithinAt
      t (hd t ht).fst
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (ixB hq k)).hasFDerivAt.comp_hasDerivWithinAt
      t (hd t ht).fst
    exact (h1.smul_const _).add (h2.smul_const _)
  · intro t ht u hu
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r => (Ψ r z).2) (f' := fun r => rieszFieldSmooth s (g r) (Ψ r z).1)
      (fun r hr => (hd r hr).snd) (fun r hr => hacc r (hsub hr)) (convex_Icc 0 a) hu ht
    rw [Real.norm_eq_abs] at hmv
    rw [← pvec_sub', mul_assoc]
    exact (norm_pvec_le _ _ _).trans (mul_le_mul_of_nonneg_left hmv zero_le_two)
  · intro t ht
    have h := hclose t (hsub ht)
    have hf := (norm_fst_le (Ψ t z - Φ t z)).trans h
    have hg := (norm_snd_le (Ψ t z - Φ t z)).trans h
    have htri (x y : Pos d) (hxy : ‖x - y‖ ≤ c) : ‖pvec hq k y‖ ≤ ‖pvec hq k x‖ + 2*c := by
      have h1 := (norm_pvec_le hq k _).trans (mul_le_mul_of_nonneg_left hxy zero_le_two)
      rw [pvec_sub'] at h1
      linarith [norm_sub_norm_le (pvec hq k y) (pvec hq k x),
        norm_sub_rev (pvec hq k x) (pvec hq k y)]
    rcases le_max_iff.mp (htr t (hsub ht) k) with h1|h1
    · exact le_max_of_le_left (by linarith [htri (Ψ t z).1 (Φ t z).1 hf])
    · exact le_max_of_le_right (by linarith [htri (Ψ t z).2 (Φ t z).2 hg])

theorem omega_small {d : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {M R : ℝ} (hM : 0 ≤ M)
    {ε : ℝ} (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ ∀ m : ℝ, 1/2 ≤ m → unifOmega d s m M R η ≤ ε := by
  have hd : (0 : ℝ) < d := by linarith
  set p : ℝ := 1 - (s + 1) / d with hp
  have hp0 : 0 < p := by
    rw [hp, sub_pos, div_lt_one hd]; exact hsd
  set W : ℝ := X5d.massConst d s (unifDens d (1 / 2) M R) with hW
  have hW0 : 0 ≤ W := X5d.massConst_nonneg hsd _
  set c : ℝ := ε / (W + 1) with hc
  have hc0 : 0 < c := by positivity
  let η := c ^ p⁻¹
  have hη : 0 < η := Real.rpow_pos_of_pos hc0 _
  have hηc : η ≤ c ^ p⁻¹ := le_rfl
  refine ⟨η, hη, fun m hm => ?_⟩
  have hm0 : 0 < m := by linarith
  -- monotonicity of unifOmega in m
  have hdens : unifDens d m M R ≤ unifDens d (1 / 2) M R := by
    unfold unifDens
    refine mul_le_mul_of_nonneg_right (Real.toNNReal_le_toNNReal ?_) (by positivity)
    have : m⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hm
    nlinarith
  have hmass : X5d.massConst d s (unifDens d m M R) ≤ W := by
    have hc1 : 0 ≤ LaneA.ballConst d * 3 ^ ((d : ℝ) - (s + 1)) / ((d : ℝ) - (s + 1)) := by
      have h1 : 0 < (d : ℝ) - (s + 1) := by linarith
      have h2 : 0 ≤ LaneA.ballConst d := LaneA.ballConst_nonneg d
      positivity
    have hle : ((unifDens d m M R : ℝ≥0) : ℝ) ≤ ((unifDens d (1 / 2) M R : ℝ≥0) : ℝ) := by exact_mod_cast hdens
    rw [hW]
    unfold X5d.massConst
    nlinarith [mul_le_mul_of_nonneg_right hle hc1]
  have hηp : η ^ p ≤ c := by
    calc η ^ p ≤ (c ^ p⁻¹) ^ p := Real.rpow_le_rpow hη.le hηc hp0.le
      _ = c := Real.rpow_inv_rpow hc0.le hp0.ne'
  have hηp0 : 0 ≤ η ^ p := Real.rpow_nonneg hη.le _
  have hΩ : unifOmega d s m M R η ≤ W * c := by
    unfold unifOmega
    rw [← hp]
    exact mul_le_mul hmass hηp hηp0 hW0
  apply hΩ.trans
  rw [hc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

theorem ang_compare {d : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d)
    {F₀ : Phase d → ℝ} (hF₀0 : ∀ z, 0 ≤ F₀ z) (hF₀c : HasCompactSupport F₀) {L : ℝ≥0}
    (hL : LipschitzWith L F₀) {M : ℝ} (hM : ∀ z, F₀ z ≤ M) {T : ℝ} (hT : 0 < T) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 F₀ 0 T f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 T Φ) {K : ℝ≥0}
    (hV : ∀ u ∈ Icc (0 : ℝ) T,
      LipschitzWith K (fun z : Phase d => (z.2, rieszFieldSmooth s (f u) z.1)))
    {R₀ : ℝ} (hR₀0 : 0 ≤ R₀) (hR₀ : ∀ v ∈ Icc (0 : ℝ) T, ∀ z ∈ tsupport F₀, ‖Φ v z‖ ≤ R₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ B : Phase d → ℝ, (∀ z, 0 ≤ B z) → (∀ z, B z ≤ 1) → ∀ m : ℝ, 1/2 ≤ m →
    (∫ z, |B z * F₀ z / m - F₀ z| ≤ η) →
    ∀ b : ℝ, 0 < b → b ≤ T → ∀ g : ℝ → Phase d → ℝ,
      IsSmoothRieszSol s 1 (fun z => B z * F₀ z / m) 0 b g → ∀ Ψ, IsSmoothCharFlow s 1 g 0 b Ψ →
      ∀ t ∈ Icc (0 : ℝ) b,
        (∀ z, F₀ z ≠ 0 → ‖Ψ t z - Φ t z‖ ≤ δ ∧
             ‖rieszFieldSmooth s (g t) (Ψ t z).1 - rieszFieldSmooth s (f t) (Ψ t z).1‖ ≤ 1) ∧
        ∀ z z', Ψ t z = Φ t z' → |F₀ z - F₀ z'| ≤ δ := by
  let R := R₀ + 1
  let E := Real.exp (K * T) * T
  let D := 1 + E + L * E
  let A := Real.exp (unifRate d s L K T R * T)
  have hE : 0 < E := by unfold E; positivity
  have hD : 0 < D := by unfold D; positivity
  have hA : 0 < A := Real.exp_pos _
  have hM0 := (hF₀0 0).trans (hM 0)
  obtain ⟨η,hη,hsmallη⟩ := omega_small hs0 hsd (R := R) hM0
    (show 0 < min δ (1/2) / (D * A) by positivity)
  refine ⟨η, hη, ?_⟩
  intro B hB0 hB1 m hm2 hηB b hb hbT g hg Ψ hΨ
  have hm : 0 < m := by linarith
  let X := unifOmega d s m M R η * A
  have hX : 0 ≤ X := mul_nonneg
    (mul_nonneg (X5d.massConst_nonneg hsd _) (Real.rpow_nonneg hη.le _)) hA.le
  have hXsmall : D * X ≤ min δ (1/2) := by
    refine le_trans (le_of_eq ?_) ((le_div_iff₀ (by positivity)).mp (hsmallη m hm2))
    unfold X
    ring
  have hEX : E * X ≤ min δ (1/2) :=
    (mul_le_mul_of_nonneg_right (show E ≤ D by unfold D; nlinarith [L.2]) hX).trans hXsmall
  have hLEX : L * (E * X) ≤ δ := by
    rw [← mul_assoc]
    exact ((mul_le_mul_of_nonneg_right (show L * E ≤ D by unfold D; linarith) hX).trans
      hXsmall).trans (min_le_left _ _)
  have hX1 : X ≤ 1 := by
    have h1 : 1 ≤ D := by unfold D; nlinarith [L.2]
    exact ((le_mul_of_one_le_left hX h1).trans hXsmall).trans
      ((min_le_right _ _).trans (by norm_num))
  have hsmall : Real.exp (K * T) * (T * (unifOmega d s m M (R₀ + 1) η *
      Real.exp (unifRate d s L K T (R₀ + 1) * T))) ≤ 1 / 2 := by
    rw [← mul_assoc]
    exact hEX.trans (min_le_right _ _)
  have hs := X5b.lemRange_of hs0 hsd
  have hfb := LaneH.G4b.IsSmoothRieszSol.restrict hf le_rfl hbT
  have hΦb := LaneH.G4b.IsSmoothCharFlow.restrict hΦ le_rfl hbT
  have hω0 : 0 ≤ unifOmega d s m M (R₀ + 1) η :=
    mul_nonneg (X5d.massConst_nonneg hsd _) (Real.rpow_nonneg hη.le _)
  have hsl0 : 0 ≤ sliceConst d s (R₀ + 1) := sliceConst_nonneg hsd _
  have hAb : unifRate d s L K b (R₀ + 1) ≤ unifRate d s L K T (R₀ + 1) := by
    unfold unifRate
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hbT K.2))
      (mul_nonneg hsl0 L.2)
  have hAb0 : 0 ≤ unifRate d s L K b (R₀ + 1) :=
    mul_nonneg (mul_nonneg hsl0 L.2) (Real.exp_pos _).le
  have hsmall_b : Real.exp (K * b) * (b * (unifOmega d s m M (R₀ + 1) η *
      Real.exp (unifRate d s L K b (R₀ + 1) * b))) ≤ 1 / 2 := by
    refine le_trans ?_ hsmall
    refine mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hbT K.2)) ?_
      (mul_nonneg hb.le (mul_nonneg hω0 (Real.exp_pos _).le)) (Real.exp_pos _).le
    refine mul_le_mul hbT (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hω0)
      (mul_nonneg hω0 (Real.exp_pos _).le) (hb.le.trans hbT)
    exact mul_le_mul hAb hbT hb.le (hAb0.trans hAb)
  have hpath := exit_excl hs0 hsd hF₀0 hF₀c hL hM hB0 hB1 hm hb hfb hg hΦb hΨ
    (fun u hu => hV u ⟨hu.1, hu.2.trans hbT⟩) hR₀0
    (fun v hv z hz => hR₀ v ⟨hv.1, hv.2.trans hbT⟩ z hz) hη hηB hsmall_b

  have hder : ∀ {h : ℝ → Phase d → ℝ} {Θ : ℝ → Phase d → Phase d},
      IsSmoothCharFlowExt s 1 (fun _ _ => 0) h 0 b Θ → ∀ c ∈ Icc (0 : ℝ) b, ∀ z, ∀ u ∈ Icc (0 : ℝ) c,
      HasDerivWithinAt (fun r => Θ r z)
        ((fun u (y : Phase d) => (y.2, rieszFieldSmooth s (h u) y.1)) u (Θ u z)) (Icc 0 c) u := by
    intro h Θ hΘ c hc z u hu
    have hsub : Icc (0 : ℝ) c ⊆ Icc 0 b := Icc_subset_Icc le_rfl hc.2
    have := (hΘ.2 z u (hsub hu)).mono hsub
    simpa only [one_smul, add_zero] using this

  have hVb : ∀ r ∈ Icc (0 : ℝ) b,
      LipschitzWith K (fun z : Phase d => (z.2, rieszFieldSmooth s (f r) z.1)) :=
    fun r hr => hV r ⟨hr.1, hr.2.trans hbT⟩
  have hU := unif_le hs0 hsd hF₀0 hF₀c hL hM hB0 hB1 hm hb hfb hg hΦb hΨ
    (show b ∈ Icc (0 : ℝ) b from ⟨hb.le, le_rfl⟩) hVb (show 0 ≤ R₀ + 1 by linarith) hpath hη hηB
  obtain ⟨Y, Yi, -, -, hYinv, hΦY, -, -, -⟩ := flow_rep hs hb hfb hΦb
  have hbase : ∀ r ∈ Icc (0 : ℝ) b, ∀ z, F₀ z ≠ 0 → ‖Ψ r z‖ ≤ R₀ + 1 := by
    intro r hr z hz
    exact hpath r hr r ⟨hr.1, le_rfl⟩ z (Yi r (Ψ r z))
      (by rw [hΦY r hr, (hYinv r).2]) (Or.inl hz)
  have homega : ∀ u ∈ Icc (0 : ℝ) b,
      unifOmega d s m M (R₀ + 1) η * Real.exp (unifRate d s L K b (R₀ + 1) * u) ≤ X := by
    intro u hu
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul hAb (hu.2.trans hbT) hu.1 (hAb0.trans hAb))) hω0
  have hfield : ∀ r ∈ Icc (0 : ℝ) b, ∀ z, F₀ z ≠ 0 →
      ‖rieszFieldSmooth s (g r) (Ψ r z).1 - rieszFieldSmooth s (f r) (Ψ r z).1‖ ≤ X :=
    fun r hr z hz => (hU.1 r hr _ ((norm_fst_le _).trans (hbase r hr z hz))).trans (homega r hr)
  intro t ht
  have htT := ht.2.trans hbT
  have he : Real.exp (K * t) * (t * X) ≤ E * X := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT K.2)) htT ht.1 (Real.exp_pos _).le) hX
  constructor
  · intro z hz
    refine ⟨?_, (hfield t ht z hz).trans hX1⟩
    have hΦ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) f 0 b Φ := hΦb
    have hΨ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) g 0 b Ψ := hΨ
    have key := traj_dist_int (V := fun r (y : Phase d) => (y.2, rieszFieldSmooth s (f r) y.1))
      (W := fun r (y : Phase d) => (y.2, rieszFieldSmooth s (g r) y.1)) (K := K) (T := b)
      (φ := fun r => Φ r z) (ψ := fun r => Ψ r z) (δ := fun _ => X) continuous_const
      hVb (hder hΦ' b ⟨hb.le, le_rfl⟩ z) (hder hΨ' b ⟨hb.le, le_rfl⟩ z)
      (fun r hr => by
        rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
        exact max_le hX (hfield r hr z hz))
      (by simp only [hΦ'.1, hΨ'.1]) t ht
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at key
    exact ((key.trans he).trans hEX).trans (min_le_left _ _)
  · intro z z' hzz'
    exact (hU.2 t ht z z' hzz').trans ((mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (homega t ht) ht.1)
        (Real.exp_pos _).le).trans he) L.2).trans hLEX)

#print axioms ang_plane_paths
#print axioms ang_compare
end KineticRiesz.Impl.LaneE.C4
