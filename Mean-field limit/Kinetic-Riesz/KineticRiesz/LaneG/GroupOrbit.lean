module

public import KineticRiesz.Frozen.LaneG.IsGroupOrbit
public import KineticRiesz.Frozen.LaneG.PairKappa
public import KineticRiesz.Frozen.LaneG.PairR0
public import KineticRiesz.Frozen.LaneG.PairV0
public import KineticRiesz.Frozen.LaneG.PairTau
public import KineticRiesz.Frozen.LaneG.PairParam
public import KineticRiesz.Frozen.LaneG.IsPairParamDomain
public import KineticRiesz.Frozen.LaneG.PairConfig
public import KineticRiesz.Frozen.LaneG.IsPairOrbit
public import KineticRiesz.Frozen.LaneG.TripleRef
public import KineticRiesz.Frozen.LaneG.IsMeanZero
public import KineticRiesz.Frozen.LaneG.IsTripleOrbit
public import KineticRiesz.Shared.Particles
public import KineticRiesz.ODE.Continuation
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.ODE.Gronwall

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.LaneG

open Set Metric Filter Topology

theorem contDiffAt_rieszForce {d : ℕ} (s : ℝ) {x : Pos d} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (rieszForce (d := d) s) x := by
  unfold rieszForce
  have hn : ContDiffAt ℝ 1 (fun y : Pos d => ‖y‖) x := contDiffAt_norm ℝ hx
  have hpos : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hp : ContDiffAt ℝ 1 (fun y : Pos d => ‖y‖ ^ (s + 2)) x := hn.rpow_const_of_ne hpos
  have hp0 : ‖x‖ ^ (s + 2) ≠ 0 := (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _).ne'
  exact (hp.inv hp0).smul contDiffAt_id

theorem isOpen_noCollision (d m : ℕ) : IsOpen {Z : Config d m | NoCollision Z} := by
  have : {Z : Config d m | NoCollision Z} =
      ⋂ i : Fin m, ⋂ j : Fin m, {Z | i ≠ j → (Z i).1 ≠ (Z j).1} := by
    ext Z; simp [NoCollision]
  rw [this]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ne_eq, not_false_eq_true, forall_const]
    exact isOpen_ne_fun (by fun_prop) (by fun_prop)

theorem contDiffOn_pairField_riesz {d m : ℕ} (c s : ℝ) :
    ContDiffOn ℝ 1 (pairField (d := d) (N := m) c (rieszForce s)) {Z | NoCollision Z} := by
  intro Z hZ
  apply ContDiffAt.contDiffWithinAt
  unfold pairField
  rw [contDiffAt_pi]
  intro i
  refine ContDiffAt.prodMk ?_ ?_
  · fun_prop
  · refine ContDiffAt.const_smul _ ?_
    refine ContDiffAt.sum fun j hj => ?_
    have hij : (Z i).1 - (Z j).1 ≠ 0 := sub_ne_zero.mpr (hZ i j (Finset.mem_filter.mp hj).2.symm)
    have hlin : ContDiffAt ℝ 1 (fun x : Config d m => (x i).1 - (x j).1) Z := by fun_prop
    exact ContDiffAt.comp (g := rieszForce s) Z (contDiffAt_rieszForce s hij) hlin


theorem rieszForce_neg {d : ℕ} (s : ℝ) (x : Pos d) : rieszForce s (-x) = -rieszForce s x := by
  simp [rieszForce, smul_neg]

/-- Chain rule for the Riesz potential along a curve avoiding `0`:
`d/dt g_s(y) = -⟪K_s(y), y'⟫`. -/
theorem HasDerivWithinAt.rieszPotential {d : ℕ} (s : ℝ) {y : ℝ → Pos d} {y' : Pos d} {S : Set ℝ}
    {t : ℝ} (hy : HasDerivWithinAt y y' S t) (h0 : y t ≠ 0) :
    HasDerivWithinAt (fun τ => KineticRiesz.rieszPotential s (y τ))
      (-inner ℝ (rieszForce s (y t)) y') S t := by
  have hq := hy.norm_sq
  have hn0 : 0 < ‖y t‖ := norm_pos_iff.mpr h0
  have hq0 : ‖y t‖ ^ 2 ≠ 0 := by positivity
  have hK : inner ℝ (rieszForce s (y t)) y' = (‖y t‖ ^ (s + 2))⁻¹ * inner ℝ (y t) y' := by
    simp [rieszForce, real_inner_smul_left]
  by_cases hs : s = 0
  · subst hs
    have hfun : (fun τ => KineticRiesz.rieszPotential 0 (y τ)) =
        fun τ => -(Real.log (‖y τ‖ ^ 2) / 2) := by
      funext τ
      simp [KineticRiesz.rieszPotential, Real.log_pow]
    rw [hfun]
    have := ((hq.log hq0).div_const 2).neg
    convert this using 1
    rw [hK]
    have : ‖y t‖ ^ ((0 : ℝ) + 2) = ‖y t‖ ^ 2 := by norm_num
    rw [this]
    field_simp
  · have hfun : (fun τ => KineticRiesz.rieszPotential s (y τ)) =
        fun τ => (‖y τ‖ ^ 2) ^ (-s / 2) / s := by
      funext τ
      simp only [KineticRiesz.rieszPotential, hs, ite_false]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; push_cast; ring
    rw [hfun]
    have := (hq.rpow_const (p := -s / 2) (Or.inl hq0)).div_const s
    convert this using 1
    rw [hK]
    have e1 : (‖y t‖ ^ 2) ^ (-s / 2 - 1) = (‖y t‖ ^ (s + 2))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _)]
      congr 1; push_cast; ring
    rw [e1]
    field_simp


/-- Energy of an isolated group with coupling `c` (kinetic plus pair potential). -/
@[expose] def groupEnergy {d m : ℕ} (s c : ℝ) (Z : Config d m) : ℝ :=
  (∑ i, ‖(Z i).2‖ ^ 2 / 2) +
    c / 2 * ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i), KineticRiesz.rieszPotential s ((Z i).1 - (Z j).1)

theorem sum_offdiag_swap {m : ℕ} {M : Type*} [AddCommMonoid M] (g : Fin m → Fin m → M) :
    ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i), g i j = ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i), g j i := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

/-- Energy conservation along the group dynamics (derivative form). -/
theorem hasDerivWithinAt_groupEnergy {d m : ℕ} (s c : ℝ) {γ : ℝ → Config d m} {S : Set ℝ} {t : ℝ}
    (hγ : HasDerivWithinAt γ (pairField c (rieszForce s) (γ t)) S t) (hnc : NoCollision (γ t)) :
    HasDerivWithinAt (fun τ => groupEnergy s c (γ τ)) 0 S t := by
  have hcomp : ∀ i, HasDerivWithinAt (fun τ => γ τ i) (pairField c (rieszForce s) (γ t) i) S t :=
    hasDerivWithinAt_pi.1 hγ
  have hx : ∀ i, HasDerivWithinAt (fun τ => (γ τ i).1) (γ t i).2 S t := fun i =>
    (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivWithinAt t (hcomp i)
  have hv : ∀ i, HasDerivWithinAt (fun τ => (γ τ i).2)
      (c • ∑ j ∈ Finset.univ.filter (· ≠ i), rieszForce s ((γ t i).1 - (γ t j).1)) S t := fun i =>
    (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivWithinAt t (hcomp i)
  have hkin := HasDerivWithinAt.sum (u := Finset.univ) fun i _ => ((hv i).norm_sq).div_const 2
  have hpot := (HasDerivWithinAt.sum (u := Finset.univ) fun i _ =>
    HasDerivWithinAt.sum (u := Finset.univ.filter (· ≠ i)) fun j hj =>
      HasDerivWithinAt.rieszPotential s ((hx i).sub (hx j))
        (sub_ne_zero.mpr (hnc i j (Finset.mem_filter.mp hj).2.symm))).const_mul (c / 2)
  have hsum := hkin.add hpot
  unfold groupEnergy
  convert hsum using 1
  · funext τ
    simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply]
  -- the derivative vanishes
  set K : Fin m → Fin m → Pos d := fun i j => rieszForce s ((γ t i).1 - (γ t j).1)
  set v : Fin m → Pos d := fun i => (γ t i).2
  have hodd : ∀ i j, K j i = -K i j := fun i j => by
    simp only [K]; rw [← rieszForce_neg, neg_sub]
  have hswap : ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i), inner ℝ (K i j) (v j) =
      -∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i), inner ℝ (K i j) (v i) := by
    rw [sum_offdiag_swap (fun i j => inner ℝ (K i j) (v j)), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    show inner ℝ (K j i) (v i) = -inner ℝ (K i j) (v i)
    rw [hodd i j, inner_neg_left]
  have hk : ∀ i, (2 : ℝ) * inner ℝ (v i) (c • ∑ j ∈ Finset.univ.filter (· ≠ i), K i j) / 2 =
      c * ∑ j ∈ Finset.univ.filter (· ≠ i), inner ℝ (K i j) (v i) := fun i => by
    rw [inner_smul_right, inner_sum]
    simp only [real_inner_comm (v i)]
    ring
  have hp : ∀ i, ∑ j ∈ Finset.univ.filter (· ≠ i), -inner ℝ (K i j) (v i - v j) =
      ∑ j ∈ Finset.univ.filter (· ≠ i), inner ℝ (K i j) (v j) -
        ∑ j ∈ Finset.univ.filter (· ≠ i), inner ℝ (K i j) (v i) := fun i => by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sub_right]; ring
  show (0 : ℝ) = (∑ i, 2 * inner ℝ (v i) (c • ∑ j ∈ Finset.univ.filter (· ≠ i), K i j) / 2) +
    c / 2 * ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i), -inner ℝ (K i j) (v i - v j)
  simp only [hk, hp, Finset.sum_sub_distrib]
  rw [hswap, ← Finset.mul_sum]
  ring


/-- Energy is constant along a collision-free solution on `[a,b]`. -/
theorem groupEnergy_eq {d m : ℕ} (s c : ℝ) {γ : ℝ → Config d m} {a b : ℝ}
    (hsol : ∀ t ∈ Icc a b, NoCollision (γ t) ∧
      HasDerivWithinAt γ (pairField c (rieszForce s) (γ t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, groupEnergy s c (γ t) = groupEnergy s c (γ a) := by
  intro t ht
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun τ => groupEnergy s c (γ τ))
    (f' := fun _ => 0) (C := 0)
    (fun x hx => hasDerivWithinAt_groupEnergy s c (hsol x hx).2 (hsol x hx).1)
    (fun _ _ => by simp) t ht
  simpa [sub_eq_zero] using this

theorem rieszPotential_nonneg_of_pos {d : ℕ} {s : ℝ} (hs : 0 < s) (x : Pos d) :
    0 ≤ KineticRiesz.rieszPotential s x := by
  simp only [KineticRiesz.rieszPotential, hs.ne', ite_false]
  positivity

/-- For `s > 0` and `c > 0`: kinetic energy and each pair potential are bounded by the energy. -/
theorem energy_bounds {d m : ℕ} {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (Z : Config d m) :
    (∀ i, ‖(Z i).2‖ ^ 2 / 2 ≤ groupEnergy s c Z) ∧
    (∀ i j, i ≠ j → c / 2 * KineticRiesz.rieszPotential s ((Z i).1 - (Z j).1) ≤ groupEnergy s c Z) := by
  have hP : 0 ≤ c / 2 * ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i),
      KineticRiesz.rieszPotential s ((Z i).1 - (Z j).1) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      rieszPotential_nonneg_of_pos hs _)
  have hK : 0 ≤ ∑ i, ‖(Z i).2‖ ^ 2 / 2 := Finset.sum_nonneg fun i _ => by positivity
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have : ‖(Z i).2‖ ^ 2 / 2 ≤ ∑ i, ‖(Z i).2‖ ^ 2 / 2 :=
      Finset.single_le_sum (f := fun i => ‖(Z i).2‖ ^ 2 / 2) (fun i _ => by positivity)
        (Finset.mem_univ i)
    unfold groupEnergy; linarith
  · have h1 : KineticRiesz.rieszPotential s ((Z i).1 - (Z j).1) ≤
        ∑ j ∈ Finset.univ.filter (· ≠ i), KineticRiesz.rieszPotential s ((Z i).1 - (Z j).1) :=
      Finset.single_le_sum (f := fun j => KineticRiesz.rieszPotential s ((Z i).1 - (Z j).1))
        (fun j _ => rieszPotential_nonneg_of_pos hs _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Ne.symm hij⟩)
    have h2 : ∑ j ∈ Finset.univ.filter (· ≠ i), KineticRiesz.rieszPotential s ((Z i).1 - (Z j).1) ≤
        ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i), KineticRiesz.rieszPotential s ((Z i).1 - (Z j).1) :=
      Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.univ.filter (· ≠ i),
        KineticRiesz.rieszPotential s ((Z i).1 - (Z j).1))
        (fun i _ => Finset.sum_nonneg fun j _ => rieszPotential_nonneg_of_pos hs _)
        (Finset.mem_univ i)
    unfold groupEnergy
    nlinarith

/-- A lower bound on the distance from a bound on the Riesz potential (`s > 0`). -/
theorem dist_lower_of_potential {d : ℕ} {s M : ℝ} (hs : 0 < s) (hM : 0 < M) {x : Pos d}
    (hx : x ≠ 0) (hP : KineticRiesz.rieszPotential s x ≤ M) :
    (s * M) ^ (-1 / s) ≤ ‖x‖ := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  simp only [KineticRiesz.rieszPotential, hs.ne', ite_false] at hP
  have h1 : ‖x‖ ^ (-s) ≤ s * M := by
    rw [div_le_iff₀ hs] at hP; linarith
  by_contra hlt
  rw [not_le] at hlt
  have h2 : ((s * M) ^ (-1 / s)) ^ (-s) < ‖x‖ ^ (-s) :=
    Real.rpow_lt_rpow_of_neg hn hlt (by linarith)
  rw [← Real.rpow_mul (by positivity)] at h2
  have : -1 / s * -s = 1 := by field_simp
  rw [this, Real.rpow_one] at h2
  linarith


theorem isClosed_noCollision_ge {d m : ℕ} (δ : ℝ) :
    IsClosed {Z : Config d m | ∀ i j, i ≠ j → δ ≤ ‖(Z i).1 - (Z j).1‖} := by
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
  have hc : Continuous fun Z : Config d m => ‖(Z i).1 - (Z j).1‖ := by fun_prop
  exact isClosed_iInter fun _ => isClosed_le continuous_const hc

/-- A priori compact bound for the repulsive group dynamics (`s > 0`, `c > 0`). -/
theorem apriori_group {d m : ℕ} {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (Z₀ : Config d m) (T : ℝ) :
    ∃ K : Set (Config d m), IsCompact K ∧ K ⊆ {Z | NoCollision Z} ∧
      ∀ (γ : ℝ → Config d m) (a b : ℝ), -T ≤ a → a ≤ 0 → 0 ≤ b → b ≤ T → γ 0 = Z₀ →
        (∀ t ∈ Icc a b, NoCollision (γ t) ∧
          HasDerivWithinAt γ (pairField c (rieszForce s) (γ t)) (Icc a b) t) →
        ∀ t ∈ Icc a b, γ t ∈ K := by
  set E₀ := max (groupEnergy s c Z₀) 0
  set V := Real.sqrt (2 * E₀)
  set R := ∑ i, ‖(Z₀ i).1‖ + 3 * V * T
  set M := 2 * (E₀ + 1) / c
  have hM : 0 < M := by positivity
  set δ := (s * M) ^ (-1 / s)
  have hδ : 0 < δ := by positivity
  set K : Set (Config d m) := {Z | ∀ i, ‖(Z i).1‖ ≤ R ∧ ‖(Z i).2‖ ≤ V} ∩
    {Z | ∀ i j, i ≠ j → δ ≤ ‖(Z i).1 - (Z j).1‖}
  refine ⟨K, ?_, ?_, ?_⟩
  · apply Metric.isCompact_of_isClosed_isBounded
    · refine IsClosed.inter ?_ (isClosed_noCollision_ge δ)
      simp only [Set.ofPred_forall, Set.ofPred_and]
      exact isClosed_iInter fun i =>
        (isClosed_le (by fun_prop) continuous_const).inter (isClosed_le (by fun_prop) continuous_const)
    · rw [isBounded_iff_forall_norm_le]
      refine ⟨max R V, fun Z hZ => ?_⟩
      refine (pi_norm_le_iff_of_nonneg (le_trans (Real.sqrt_nonneg _) (le_max_right _ _))).2
        fun i => ?_
      rw [Prod.norm_def]
      exact max_le_max (hZ.1 i).1 (hZ.1 i).2
  · intro Z hZ i j hij heq
    have := hZ.2 i j hij
    rw [heq, sub_self, norm_zero] at this
    linarith
  · intro γ a b hTa ha0 h0b hbT hγ0 hsol t ht
    have hab : a ≤ b := ha0.trans h0b
    have hE : ∀ τ ∈ Icc a b, groupEnergy s c (γ τ) = groupEnergy s c Z₀ := fun τ hτ => by
      rw [groupEnergy_eq s c hsol τ hτ, ← groupEnergy_eq s c hsol 0 ⟨ha0, h0b⟩, hγ0]
    have hEle : ∀ τ ∈ Icc a b, groupEnergy s c (γ τ) ≤ E₀ := fun τ hτ => by
      rw [hE τ hτ]; exact le_max_left _ _
    have hV : ∀ τ ∈ Icc a b, ∀ i, ‖(γ τ i).2‖ ≤ V := fun τ hτ i => by
      have h := (energy_bounds hs hc (γ τ)).1 i
      have h2 : ‖(γ τ i).2‖ ^ 2 ≤ 2 * E₀ := by linarith [hEle τ hτ]
      exact Real.le_sqrt_of_sq_le h2
    have hx : ∀ i, ∀ τ ∈ Icc a b,
        HasDerivWithinAt (fun σ => (γ σ i).1) (γ τ i).2 (Icc a b) τ := fun i τ hτ =>
      (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivWithinAt τ
        (hasDerivWithinAt_pi.1 (hsol τ hτ).2 i)
    have hpos : ∀ i, ‖(γ t i).1‖ ≤ R := fun i => by
      have h1 := norm_image_sub_le_of_norm_deriv_le_segment' (hx i)
        (fun τ hτ => hV τ (Ico_subset_Icc_self hτ) i) t ht
      have h2 := norm_image_sub_le_of_norm_deriv_le_segment' (hx i)
        (fun τ hτ => hV τ (Ico_subset_Icc_self hτ) i) 0 ⟨ha0, h0b⟩
      rw [hγ0] at h2
      have hVn : 0 ≤ V := Real.sqrt_nonneg _
      have hsum : ‖(Z₀ i).1‖ ≤ ∑ i, ‖(Z₀ i).1‖ :=
        Finset.single_le_sum (f := fun i => ‖(Z₀ i).1‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
      have e1 : ‖(γ t i).1‖ ≤ ‖(γ t i).1 - (γ a i).1‖ + ‖(γ a i).1 - (Z₀ i).1‖ + ‖(Z₀ i).1‖ := by
        calc ‖(γ t i).1‖ = ‖((γ t i).1 - (γ a i).1) + ((γ a i).1 - (Z₀ i).1) + (Z₀ i).1‖ := by
              congr 1; abel
          _ ≤ _ := norm_add₃_le
      have e2 : ‖(γ a i).1 - (Z₀ i).1‖ = ‖(Z₀ i).1 - (γ a i).1‖ := norm_sub_rev _ _
      have : V * (t - a) + V * (0 - a) ≤ 3 * V * T := by nlinarith [ht.2]
      simp only [R]; linarith
    refine ⟨fun i => ⟨hpos i, hV t ht i⟩, fun i j hij => ?_⟩
    have hnc := (hsol t ht).1
    have hne : (γ t i).1 - (γ t j).1 ≠ 0 := sub_ne_zero.mpr (hnc i j hij)
    apply dist_lower_of_potential hs hM hne
    have h := (energy_bounds hs hc (γ t)).2 i j hij
    have h3 : KineticRiesz.rieszPotential s ((γ t i).1 - (γ t j).1) ≤ 2 * E₀ / c := by
      rw [le_div_iff₀ hc]; nlinarith [hEle t ht]
    calc _ ≤ 2 * E₀ / c := h3
      _ ≤ M := by simp only [M]; gcongr; linarith



/-- Global existence of the isolated group motion (`s > 0`, coupling `c > 0`) from any collision-free
configuration. Uses the a priori bound `apriori_group` and the continuation helper. -/
theorem exists_groupOrbit {d m : ℕ} {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (Z₀ : Config d m)
    (hZ₀ : NoCollision Z₀) : ∃ w : ℝ → Config d m, w 0 = Z₀ ∧ IsGroupOrbit s c w := by
  obtain ⟨γ, h0, hγ⟩ := KineticRiesz.ODECont.exists_global_of_apriori (isOpen_noCollision d m)
    (contDiffOn_pairField_riesz c s) (x₀ := Z₀) hZ₀ (fun T _ => by
      obtain ⟨K, hK, hKU, hb⟩ := apriori_group hs hc Z₀ T
      exact ⟨K, hK, hKU, fun γ a b h1 h2 h3 h4 h5 hsol => hb γ a b h1 h2 h3 h4 h5 hsol⟩)
  exact ⟨γ, h0, fun t => (hγ t).1, fun t => (hγ t).2⟩

theorem IsGroupOrbit.comp_sub {d m : ℕ} {s c : ℝ} {w : ℝ → Config d m} (hw : IsGroupOrbit s c w)
    (τ : ℝ) : IsGroupOrbit s c (fun t => w (t - τ)) :=
  ⟨fun t => hw.1 (t - τ), fun t => (hw.2 (t - τ)).comp_sub_const t τ⟩

theorem pairKappa_pos {s lam : ℝ} {N : ℕ} (hlam : 0 < lam) (hN : 0 < N) : 0 < pairKappa s lam N := by
  unfold pairKappa
  have : (0 : ℝ) < N := by exact_mod_cast hN
  positivity

theorem pairR0_pos {s lam : ℝ} {N : ℕ} (hlam : 0 < lam) (hN : 0 < N) {p e : ℝ} (hp : 0 < p)
    (he : 0 < s → 0 < e) (hs : 0 ≤ s) : 0 < pairR0 s lam N p e := by
  unfold pairR0
  have hk := pairKappa_pos (s := s) hlam hN
  split_ifs with h0
  · exact Real.exp_pos _
  · have hs' : 0 < s := lt_of_le_of_ne hs (Ne.symm h0)
    have := he hs'
    positivity

/-- Existence of the isolated pair orbit with any parameter in the domain (`s > 0`). -/
theorem exists_isPairOrbit_of_pos {d : ℕ} {s lam : ℝ} {N : ℕ} (hs : 0 < s) (hlam : 0 < lam)
    (hN : 0 < N) (k : PairParam d) (hk : IsPairParamDomain s k) : ∃ w, IsPairOrbit s lam N k w := by
  have hr := pairR0_pos (s := s) hlam hN hk.1 (fun h => (hk.2.1 h).1) hs.le
  set y : Pos d := pairR0 s lam N k.1 k.2.1 • k.2.2.1
  have hy : y ≠ 0 := by
    have hA : k.2.2.1 ≠ 0 := by
      intro h; have := hk.2.2.2.1; rw [h, norm_zero] at this; norm_num at this
    exact smul_ne_zero hr.ne' hA
  set Z : Config d 2 := pairConfig y (pairV0 s lam N k.1 k.2.1 • k.2.2.2.1)
  have hZ : NoCollision Z := by
    intro i j hij
    have hy2 : y ≠ -y := by
      intro h
      have : (2 : ℝ) • y = 0 := by rw [two_smul]; nth_rw 1 [h]; exact neg_add_cancel y
      exact hy ((smul_eq_zero.mp this).resolve_left two_ne_zero)
    fin_cases i <;> fin_cases j <;> simp_all [Z, pairConfig]
    all_goals exact fun h => hy2 h.symm
  have hc : 0 < lam / N := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  obtain ⟨w₀, hw0, hw⟩ := exists_groupOrbit (m := 2) hs hc Z hZ
  refine ⟨fun t => w₀ (t - pairTau s lam N k.1 k.2.1 k.2.2.2.2), hw.comp_sub _, ?_⟩
  simp only [sub_self, hw0]
  rfl

/-- Existence of the isolated triple orbit from any collision-free internal phase (`s > 0`). -/
theorem exists_isTripleOrbit_of_pos {d : ℕ} {s lam : ℝ} {N : ℕ} (hs : 0 < s) (hlam : 0 < lam)
    (hN : 0 < N) (X : Config d 3) (hX : NoCollision X) : ∃ w, IsTripleOrbit s lam N X w := by
  have hc : 0 < lam / N := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  have hL : (lam / N) ^ (1 / s) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  set Z : Config d 3 := fun a => ((lam / N) ^ (1 / s) • (X a).1, (X a).2)
  have hZ : NoCollision Z := by
    intro i j hij h
    exact hX i j hij (smul_right_injective _ hL h)
  obtain ⟨w, hw0, hw⟩ := exists_groupOrbit hs hc Z hZ
  exact ⟨w, hw, hw0⟩

theorem gronwallBound_le {δ β α x T : ℝ} (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hβ : 0 < β)
    (hxT : x ≤ T) : gronwallBound δ β α x ≤ (δ + α / β) * Real.exp (β * T) := by
  rw [gronwallBound_of_K_ne_0 hβ.ne']
  have h1 : Real.exp (β * x) ≤ Real.exp (β * T) := Real.exp_le_exp.mpr (by nlinarith)
  have h0 : 0 ≤ α / β := div_nonneg hα hβ.le
  have : δ * Real.exp (β * x) + α / β * (Real.exp (β * x) - 1) ≤ (δ + α / β) * Real.exp (β * x) := by
    nlinarith
  exact this.trans (mul_le_mul_of_nonneg_left h1 (by positivity))

/-- Linear-growth (Gronwall) bound on a two-sided interval `[a,b] ∋ 0` inside `[-T,T]`. -/
theorem norm_le_of_linear_growth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u u' : ℝ → F} {a b T α β : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hTa : -T ≤ a) (hbT : b ≤ T)
    (hα : 0 ≤ α) (hβ : 0 < β)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (u' t) (Icc a b) t)
    (hbd : ∀ t ∈ Icc a b, ‖u' t‖ ≤ α + β * ‖u t‖) :
    ∀ t ∈ Icc a b, ‖u t‖ ≤ (‖u 0‖ + α / β) * Real.exp (β * T) := by
  intro t ht
  rcases le_total 0 t with h0t | ht0
  · -- forward on [0, b]
    have hsub : Icc 0 b ⊆ Icc a b := Icc_subset_Icc ha le_rfl
    have hc : ContinuousOn u (Icc 0 b) := fun x hx => ((hu x (hsub hx)).continuousWithinAt).mono hsub
    have hd : ∀ x ∈ Ico 0 b, HasDerivWithinAt u (u' x) (Ici x) x := fun x hx =>
      ((hu x (hsub (Ico_subset_Icc_self hx))).mono hsub).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hx)
    have := norm_le_gronwallBound_of_norm_deriv_right_le (K := β) (ε := α) hc hd le_rfl
      (fun x hx => by have := hbd x (hsub (Ico_subset_Icc_self hx)); linarith) t ⟨h0t, ht.2⟩
    rw [sub_zero] at this
    exact this.trans (gronwallBound_le (norm_nonneg _) hα hβ (ht.2.trans hbT))
  · -- backward: `g τ = u (-τ)` on `[0, -a]`
    set g : ℝ → F := fun τ => u (-τ)
    have hmaps : MapsTo (fun τ : ℝ => -τ) (Icc 0 (-a)) (Icc a b) := fun τ hτ =>
      ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hg : ∀ τ ∈ Icc 0 (-a), HasDerivWithinAt g (-u' (-τ)) (Icc 0 (-a)) τ := fun τ hτ => by
      have := (hu (-τ) (hmaps hτ)).scomp τ ((hasDerivAt_neg τ).hasDerivWithinAt) hmaps
      simpa [g, Function.comp_def] using this
    have hc : ContinuousOn g (Icc 0 (-a)) := fun x hx => (hg x hx).continuousWithinAt
    have hd : ∀ x ∈ Ico 0 (-a), HasDerivWithinAt g (-u' (-x)) (Ici x) x := fun x hx =>
      (hg x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx)
    have := norm_le_gronwallBound_of_norm_deriv_right_le (K := β) (ε := α) hc hd le_rfl
      (fun x hx => by
        have := hbd (-x) (hmaps (Ico_subset_Icc_self hx))
        simp only [norm_neg, g]; linarith) (-t) ⟨by linarith, by linarith [ht.1]⟩
    simp only [g, neg_neg, sub_zero, neg_zero] at this
    exact this.trans (gronwallBound_le (norm_nonneg _) hα hβ (by linarith [ht.1]))

/-- Energy of a pair with logarithmic interaction (`s = 0`). -/
theorem groupEnergy_pair_log {d : ℕ} (c : ℝ) (Z : Config d 2) :
    groupEnergy 0 c Z = (‖(Z 0).2‖ ^ 2 / 2 + ‖(Z 1).2‖ ^ 2 / 2) +
      c * -Real.log ‖(Z 0).1 - (Z 1).1‖ := by
  unfold groupEnergy
  simp [Fin.sum_univ_two, Finset.sum_filter, KineticRiesz.rieszPotential,
    norm_sub_rev (Z 1).1 (Z 0).1]
  ring

theorem norm_rieszForce_zero {d : ℕ} (x : Pos d) : ‖rieszForce 0 x‖ = ‖x‖⁻¹ := by
  unfold rieszForce
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), zero_add, Real.rpow_two]
  rcases eq_or_ne ‖x‖ 0 with h | h
  · simp [h]
  · rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ h, mul_one]

/-- A priori compact bound for an attracting-free logarithmic pair (`s = 0`, `c > 0`):
the energy gives the separation lower bound `r ≥ exp(-E₀/c)` and `|v|² ≲ E₀ + c r`; a linear-growth
Gronwall estimate then bounds the whole configuration on `[-T,T]`. -/
theorem apriori_pair_log {d : ℕ} {c : ℝ} (hc : 0 < c) (Z₀ : Config d 2) (T : ℝ) :
    ∃ K : Set (Config d 2), IsCompact K ∧ K ⊆ {Z | NoCollision Z} ∧
      ∀ (γ : ℝ → Config d 2) (a b : ℝ), -T ≤ a → a ≤ 0 → 0 ≤ b → b ≤ T → γ 0 = Z₀ →
        (∀ t ∈ Icc a b, NoCollision (γ t) ∧
          HasDerivWithinAt γ (pairField c (rieszForce 0) (γ t)) (Icc a b) t) →
        ∀ t ∈ Icc a b, γ t ∈ K := by
  set E₀ := max (groupEnergy 0 c Z₀) 0
  have hE0 : 0 ≤ E₀ := le_max_right _ _
  set δ := Real.exp (-(E₀ / c))
  have hδ : 0 < δ := Real.exp_pos _
  set α := 1 + 2 * E₀ + 2 * c / δ
  set β := 4 * c
  have hcδ : 0 < 2 * c / δ := by positivity
  have hα : 0 ≤ α := by simp only [α]; linarith
  have hβ : 0 < β := by simp only [β]; linarith
  set R := (‖Z₀‖ + α / β) * Real.exp (β * T)
  set K : Set (Config d 2) :=
    Metric.closedBall 0 R ∩ {Z | ∀ i j, i ≠ j → δ ≤ ‖(Z i).1 - (Z j).1‖}
  refine ⟨K, (isCompact_closedBall 0 R).inter_right (isClosed_noCollision_ge δ), ?_, ?_⟩
  · intro Z hZ i j hij heq
    have := hZ.2 i j hij
    rw [heq, sub_self, norm_zero] at this
    linarith
  intro γ a b hTa ha0 h0b hbT hγ0 hsol
  have hE : ∀ τ ∈ Icc a b, groupEnergy 0 c (γ τ) ≤ E₀ := fun τ hτ => by
    rw [groupEnergy_eq 0 c hsol τ hτ, ← groupEnergy_eq 0 c hsol 0 ⟨ha0, h0b⟩, hγ0]
    exact le_max_left _ _
  have hrpos : ∀ τ ∈ Icc a b, 0 < ‖(γ τ 0).1 - (γ τ 1).1‖ := fun τ hτ =>
    norm_pos_iff.mpr (sub_ne_zero.mpr ((hsol τ hτ).1 0 1 (by decide)))
  have hdist : ∀ τ ∈ Icc a b, δ ≤ ‖(γ τ 0).1 - (γ τ 1).1‖ := fun τ hτ => by
    have h := hE τ hτ
    rw [groupEnergy_pair_log] at h
    have hk : 0 ≤ ‖(γ τ 0).2‖ ^ 2 / 2 + ‖(γ τ 1).2‖ ^ 2 / 2 := by positivity
    have hlog : -(E₀ / c) ≤ Real.log ‖(γ τ 0).1 - (γ τ 1).1‖ := by
      rw [neg_le, le_div_iff₀ hc]; nlinarith
    exact (Real.le_log_iff_exp_le (hrpos τ hτ)).1 hlog
  have hdist' : ∀ τ ∈ Icc a b, ∀ i j, i ≠ j → δ ≤ ‖(γ τ i).1 - (γ τ j).1‖ := by
    intro τ hτ i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact hdist τ hτ
      | (rw [norm_sub_rev]; exact hdist τ hτ)
  have hcomp : ∀ (Z : Config d 2) (i : Fin 2), ‖(Z i).1‖ ≤ ‖Z‖ ∧ ‖(Z i).2‖ ≤ ‖Z‖ := fun Z i =>
    ⟨(norm_fst_le (Z i)).trans (norm_le_pi_norm Z i),
      (norm_snd_le (Z i)).trans (norm_le_pi_norm Z i)⟩
  have hvel : ∀ τ ∈ Icc a b, ∀ i, ‖(γ τ i).2‖ ≤ 1 + 2 * E₀ + 4 * c * ‖γ τ‖ := by
    intro τ hτ i
    have h := hE τ hτ
    rw [groupEnergy_pair_log] at h
    have hr := hrpos τ hτ
    have hlog : Real.log ‖(γ τ 0).1 - (γ τ 1).1‖ ≤ ‖(γ τ 0).1 - (γ τ 1).1‖ :=
      (Real.log_le_sub_one_of_pos hr).trans (by linarith)
    have hr2 : ‖(γ τ 0).1 - (γ τ 1).1‖ ≤ 2 * ‖γ τ‖ := by
      have := norm_sub_le (γ τ 0).1 (γ τ 1).1
      linarith [(hcomp (γ τ) 0).1, (hcomp (γ τ) 1).1]
    have hkin : ‖(γ τ 0).2‖ ^ 2 / 2 + ‖(γ τ 1).2‖ ^ 2 / 2 ≤ E₀ + 2 * c * ‖γ τ‖ := by
      nlinarith
    have h0 : ‖(γ τ 0).2‖ ^ 2 ≤ 2 * E₀ + 4 * c * ‖γ τ‖ := by
      nlinarith [sq_nonneg ‖(γ τ 1).2‖]
    have h1 : ‖(γ τ 1).2‖ ^ 2 ≤ 2 * E₀ + 4 * c * ‖γ τ‖ := by
      nlinarith [sq_nonneg ‖(γ τ 0).2‖]
    have hsq : ‖(γ τ i).2‖ ^ 2 ≤ 2 * E₀ + 4 * c * ‖γ τ‖ :=
      (Fin.forall_fin_two (p := fun i => ‖(γ τ i).2‖ ^ 2 ≤ 2 * E₀ + 4 * c * ‖γ τ‖)).2 ⟨h0, h1⟩ i
    nlinarith [sq_nonneg (‖(γ τ i).2‖ - 1 / 2)]
  have hforce : ∀ τ ∈ Icc a b, ∀ i,
      ‖c • ∑ j ∈ Finset.univ.filter (· ≠ i), rieszForce 0 ((γ τ i).1 - (γ τ j).1)‖ ≤
        2 * c / δ := by
    intro τ hτ i
    have hterm : ∀ j ∈ Finset.univ.filter (· ≠ i),
        ‖rieszForce 0 ((γ τ i).1 - (γ τ j).1)‖ ≤ δ⁻¹ := fun j hj => by
      rw [norm_rieszForce_zero]
      exact inv_anti₀ hδ (hdist' τ hτ i j (Finset.mem_filter.mp hj).2.symm)
    calc ‖c • ∑ j ∈ Finset.univ.filter (· ≠ i), rieszForce 0 ((γ τ i).1 - (γ τ j).1)‖
        ≤ c * ∑ j ∈ Finset.univ.filter (· ≠ i), ‖rieszForce 0 ((γ τ i).1 - (γ τ j).1)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hc.le]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hc.le
      _ ≤ c * ∑ _j : Fin 2, δ⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ hc.le
          exact (Finset.sum_le_sum hterm).trans (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun _ _ _ => inv_nonneg.2 hδ.le)
      _ = 2 * c / δ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hder : ∀ τ ∈ Icc a b, ‖pairField c (rieszForce 0) (γ τ)‖ ≤ α + β * ‖γ τ‖ := by
    intro τ hτ
    have hn : 0 ≤ α + β * ‖γ τ‖ := by positivity
    refine (pi_norm_le_iff_of_nonneg hn).2 fun i => ?_
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · show ‖(γ τ i).2‖ ≤ _
      have := hvel τ hτ i
      simp only [α, β]; nlinarith [norm_nonneg (γ τ)]
    · show ‖c • ∑ j ∈ Finset.univ.filter (· ≠ i), rieszForce 0 ((γ τ i).1 - (γ τ j).1)‖ ≤ _
      have := hforce τ hτ i
      simp only [α, β]; nlinarith [norm_nonneg (γ τ)]
  have hG := norm_le_of_linear_growth ha0 h0b hTa hbT hα hβ (fun t ht => (hsol t ht).2) hder
  intro t ht
  refine ⟨mem_closedBall_zero_iff.2 ?_, hdist' t ht⟩
  have := hG t ht
  rwa [hγ0] at this

/-- Isolated logarithmic pair motion (`s = 0`, `c > 0`): global collision-free solution. -/
theorem exists_groupOrbit_pair_log {d : ℕ} {c : ℝ} (hc : 0 < c) (Z₀ : Config d 2)
    (hZ₀ : NoCollision Z₀) : ∃ w : ℝ → Config d 2, w 0 = Z₀ ∧ IsGroupOrbit 0 c w := by
  obtain ⟨γ, h0, hγ⟩ := KineticRiesz.ODECont.exists_global_of_apriori (isOpen_noCollision d 2)
    (contDiffOn_pairField_riesz c 0) (x₀ := Z₀) hZ₀ (fun T _ => by
      obtain ⟨K, hK, hKU, hb⟩ := apriori_pair_log hc Z₀ T
      exact ⟨K, hK, hKU, fun γ a b h1 h2 h3 h4 h5 hsol => hb γ a b h1 h2 h3 h4 h5 hsol⟩)
  exact ⟨γ, h0, fun t => (hγ t).1, fun t => (hγ t).2⟩

/-- Existence of the isolated pair orbit with any parameter in the domain (`s = 0`). -/
theorem exists_isPairOrbit_of_zero {d : ℕ} {lam : ℝ} {N : ℕ} (hlam : 0 < lam)
    (hN : 0 < N) (k : PairParam d) (hk : IsPairParamDomain 0 k) : ∃ w, IsPairOrbit 0 lam N k w := by
  have hr := pairR0_pos (s := 0) hlam hN hk.1 (fun h => (hk.2.1 h).1) le_rfl
  set y : Pos d := pairR0 0 lam N k.1 k.2.1 • k.2.2.1
  have hy : y ≠ 0 := by
    have hA : k.2.2.1 ≠ 0 := by
      intro h; have := hk.2.2.2.1; rw [h, norm_zero] at this; norm_num at this
    exact smul_ne_zero hr.ne' hA
  set Z : Config d 2 := pairConfig y (pairV0 0 lam N k.1 k.2.1 • k.2.2.2.1)
  have hZ : NoCollision Z := by
    intro i j hij
    have hy2 : y ≠ -y := by
      intro h
      have : (2 : ℝ) • y = 0 := by rw [two_smul]; nth_rw 1 [h]; exact neg_add_cancel y
      exact hy ((smul_eq_zero.mp this).resolve_left two_ne_zero)
    fin_cases i <;> fin_cases j <;> simp_all [Z, pairConfig]
    all_goals exact fun h => hy2 h.symm
  have hc : 0 < lam / N := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  obtain ⟨w₀, hw0, hw⟩ := exists_groupOrbit_pair_log hc Z hZ
  refine ⟨fun t => w₀ (t - pairTau 0 lam N k.1 k.2.1 k.2.2.2.2), hw.comp_sub _, ?_⟩
  simp only [sub_self, hw0]
  rfl

/-- Existence of the isolated pair orbit for every `0 ≤ s` (R-7 standing range). -/
theorem exists_isPairOrbit {d : ℕ} {s lam : ℝ} {N : ℕ} (hs : 0 ≤ s) (hlam : 0 < lam)
    (hN : 0 < N) (k : PairParam d) (hk : IsPairParamDomain s k) : ∃ w, IsPairOrbit s lam N k w := by
  rcases hs.lt_or_eq with h | h
  · exact exists_isPairOrbit_of_pos h hlam hN k hk
  · subst h; exact exists_isPairOrbit_of_zero hlam hN k hk

end KineticRiesz.LaneG
