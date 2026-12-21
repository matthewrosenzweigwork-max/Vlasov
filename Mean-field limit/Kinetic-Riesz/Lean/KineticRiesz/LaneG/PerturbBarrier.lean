module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# lem:perturb provider, piece P4: second-order comparison, group by group

Consumer: `lem_perturb` proof (l.6238-6280: "Use the individual `r₀` of each pair. In one group let
`E(t)` be the maximum position error over its members", the bound `E(t) ≤ C A_N t²`,
`|e'| ≤ C A_N t`) and the Lipschitz step (l.6300-6312). One error pair `(e_i, ε_i)` per group, a
joint first exit (the external force needs every group near its center), and per group the explicit
barrier `2A t² e^{Φ_i}`, `2A t e^{Φ_i}`, `Φ_i(t) = (K/2) t²/(τ_i²+t²)` in place of the source's
integral Gronwall. Coupling through the other groups enters as `L · max_k ‖e_k‖`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Perturb

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasDerivWithinAt_Ici_of_Icc {f : ℝ → E} {f' : E} {T x : ℝ} (hx : x ∈ Ico 0 T)
    (h : HasDerivWithinAt f f' (Icc 0 T) x) : HasDerivWithinAt f f' (Ici x) x :=
  h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx)

/-- Joint first-crossing comparison for a finite family with general barriers `(P_i, Q_i)`. -/
theorem barrier_family {ι : Type*} [Fintype ι] {e ε ε' : ι → ℝ → E} {T A L Mmax η : ℝ}
    {M P Q P' Q' : ι → ℝ → ℝ} {Pb : ℝ → ℝ}
    (he : ∀ i, ∀ t ∈ Icc 0 T, HasDerivWithinAt (e i) (ε i t) (Icc 0 T) t)
    (hε : ∀ i, ∀ t ∈ Icc 0 T, HasDerivWithinAt (ε i) (ε' i t) (Icc 0 T) t)
    (he0 : ∀ i, e i 0 = 0) (hε0 : ∀ i, ε i 0 = 0)
    (hP : ∀ i t, HasDerivAt (P i) (P' i t) t) (hQ : ∀ i t, HasDerivAt (Q i) (Q' i t) t)
    (hP0 : ∀ i, 0 ≤ P i 0) (hQ0 : ∀ i, 0 ≤ Q i 0)
    (hPQ : ∀ i, ∀ t ∈ Icc 0 T, Q i t ≤ P' i t) (hPb : ∀ i, ∀ t ∈ Icc 0 T, P i t ≤ Pb t)
    (hQM : ∀ i, ∀ t ∈ Icc 0 T, A + M i t * P i t + L * Pb t ≤ Q' i t)
    (hM0 : ∀ i, ∀ t ∈ Icc 0 T, 0 ≤ M i t) (hMmax : ∀ i, ∀ t ∈ Icc 0 T, M i t ≤ Mmax)
    (hη : 0 < η)
    (hboot : ∀ t ∈ Ico 0 T, (∀ k, ‖e k t‖ ≤ P k t + η) → ∀ i (R : ℝ), (∀ k, ‖e k t‖ ≤ R) →
      ‖ε' i t‖ ≤ A + M i t * ‖e i t‖ + L * R) :
    ∀ i, ∀ t ∈ Icc 0 T, ‖e i t‖ ≤ P i t ∧ ‖ε i t‖ ≤ Q i t := by
  set β : ℝ := Real.sqrt (max (Mmax + L) 0) + 1 with hβdef
  have hβ0 : 0 < β := by positivity
  have hβ2 : Mmax + L ≤ β ^ 2 := by
    have h1 := Real.sq_sqrt (le_max_right (Mmax + L) 0)
    have h2 := Real.sqrt_nonneg (max (Mmax + L) 0)
    nlinarith [le_max_left (Mmax + L) 0]
  have hcont_e : ∀ i, ContinuousOn (e i) (Icc 0 T) := fun i t ht => (he i t ht).continuousWithinAt
  have hcont_ε : ∀ i, ContinuousOn (ε i) (Icc 0 T) := fun i t ht => (hε i t ht).continuousWithinAt
  have hexpD : ∀ t, HasDerivAt (fun t => Real.exp (β * t)) (β * Real.exp (β * t)) t := by
    intro t
    have := ((hasDerivAt_id t).const_mul β).exp
    simp only [id, mul_one] at this
    exact this.congr_deriv (by ring)
  have key : ∀ δ > 0, δ * Real.exp (β * T) ≤ η →
      ∀ i, ∀ t ∈ Icc 0 T, ‖e i t‖ < P i t + δ * Real.exp (β * t) ∧
        ‖ε i t‖ < Q i t + δ * β * Real.exp (β * t) := by
    intro δ hδ hδη
    set Pδ : ι → ℝ → ℝ := fun i t => P i t + δ * Real.exp (β * t)
    set Qδ : ι → ℝ → ℝ := fun i t => Q i t + δ * β * Real.exp (β * t)
    have hPδ : ∀ i t, HasDerivAt (Pδ i) (P' i t + δ * (β * Real.exp (β * t))) t :=
      fun i t => (hP i t).add ((hexpD t).const_mul δ)
    have hQδ : ∀ i t, HasDerivAt (Qδ i) (Q' i t + δ * β * (β * Real.exp (β * t))) t :=
      fun i t => (hQ i t).add ((hexpD t).const_mul (δ * β))
    by_contra hcon
    push Not at hcon
    obtain ⟨i₀, t₀, ht₀, hbad⟩ := hcon
    set S : Set ℝ := {t ∈ Icc 0 T | ∃ i, Pδ i t ≤ ‖e i t‖ ∨ Qδ i t ≤ ‖ε i t‖}
    have hSne : S.Nonempty := by
      refine ⟨t₀, ht₀, i₀, ?_⟩
      by_cases h1 : ‖e i₀ t₀‖ < Pδ i₀ t₀
      · exact Or.inr (le_of_not_gt fun h2 => (hbad h1).not_gt h2)
      · exact Or.inl (le_of_not_gt h1)
    have hScl : IsClosed S := by
      have h1 : ∀ i, IsClosed {t ∈ Icc 0 T | Pδ i t ≤ ‖e i t‖} := fun i =>
        ContinuousOn.preimage_isClosed_of_isClosed (f := fun t => (Pδ i t, ‖e i t‖))
          ((continuous_iff_continuousAt.2 fun t => (hPδ i t).continuousAt).continuousOn.prodMk
            (hcont_e i).norm) isClosed_Icc isClosed_le_prod
      have h2 : ∀ i, IsClosed {t ∈ Icc 0 T | Qδ i t ≤ ‖ε i t‖} := fun i =>
        ContinuousOn.preimage_isClosed_of_isClosed (f := fun t => (Qδ i t, ‖ε i t‖))
          ((continuous_iff_continuousAt.2 fun t => (hQδ i t).continuousAt).continuousOn.prodMk
            (hcont_ε i).norm) isClosed_Icc isClosed_le_prod
      have : S = ⋃ i, ({t ∈ Icc 0 T | Pδ i t ≤ ‖e i t‖} ∪ {t ∈ Icc 0 T | Qδ i t ≤ ‖ε i t‖}) := by
        ext t
        simp only [S, mem_ofPred_eq, mem_iUnion, mem_union]
        constructor
        · rintro ⟨ht, i, h | h⟩
          · exact ⟨i, Or.inl ⟨ht, h⟩⟩
          · exact ⟨i, Or.inr ⟨ht, h⟩⟩
        · rintro ⟨i, ⟨ht, h⟩ | ⟨ht, h⟩⟩
          · exact ⟨ht, i, Or.inl h⟩
          · exact ⟨ht, i, Or.inr h⟩
      rw [this]
      exact isClosed_iUnion_of_finite fun i => (h1 i).union (h2 i)
    have hSbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
    set τ := sInf S
    have hτS : τ ∈ S := hScl.csInf_mem hSne hSbdd
    have hτ0 : 0 ≤ τ := hτS.1.1
    have hτT : τ ≤ T := hτS.1.2
    have below : ∀ x ∈ Ico 0 τ, ∀ i, ‖e i x‖ < Pδ i x ∧ ‖ε i x‖ < Qδ i x := by
      intro x hx i
      have hxS : x ∉ S := fun h => (csInf_le hSbdd h).not_gt hx.2
      have hxI : x ∈ Icc 0 T := ⟨hx.1, hx.2.le.trans hτT⟩
      by_contra hne
      apply hxS
      refine ⟨hxI, i, ?_⟩
      by_cases h1 : ‖e i x‖ < Pδ i x
      · exact Or.inr (le_of_not_gt fun h2 => hne ⟨h1, h2⟩)
      · exact Or.inl (le_of_not_gt h1)
    have hsub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hτT
    have hIco : ∀ x ∈ Ico 0 τ, x ∈ Ico 0 T := fun x hx => ⟨hx.1, hx.2.trans_le hτT⟩
    have hexp : ∀ x ∈ Icc 0 T, δ * Real.exp (β * x) ≤ η := fun x hx =>
      le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left hx.2 hβ0.le)) hδ.le) hδη
    have strict : ∀ i, ‖e i τ‖ < Pδ i τ ∧ ‖ε i τ‖ < Qδ i τ := by
      intro i
      have hvel : ‖ε i τ‖ ≤ Qδ i τ - Qδ i 0 := by
        refine image_norm_le_of_norm_deriv_right_le_deriv_boundary ((hcont_ε i).mono hsub)
          (fun x hx => hasDerivWithinAt_Ici_of_Icc (hIco x hx) (hε i x ⟨hx.1, (hIco x hx).2.le⟩))
          (B := fun t => Qδ i t - Qδ i 0) (by simp [hε0 i])
          (fun t => (hQδ i t).sub_const (Qδ i 0)) ?_ ⟨hτ0, le_rfl⟩
        intro x hx
        have hxT := hIco x hx
        have hxI : x ∈ Icc 0 T := ⟨hxT.1, hxT.2.le⟩
        have hE : 0 < Real.exp (β * x) := Real.exp_pos _
        have hall : ∀ k, ‖e k x‖ ≤ Pb x + δ * Real.exp (β * x) := fun k =>
          ((below x hx k).1.le).trans (by simp only [Pδ]; linarith [hPb k x hxI])
        have hb := hboot x hxT (fun k => ((below x hx k).1.le).trans (by
          simp only [Pδ]; linarith [hexp x hxI])) i _ hall
        have hM := hM0 i x hxI
        have h1 : M i x * ‖e i x‖ ≤ M i x * Pδ i x :=
          mul_le_mul_of_nonneg_left (below x hx i).1.le hM
        have h2 : (M i x + L) * (δ * Real.exp (β * x)) ≤ β ^ 2 * (δ * Real.exp (β * x)) :=
          mul_le_mul_of_nonneg_right (by linarith [hMmax i x hxI]) (by positivity)
        have h3 := hQM i x hxI
        calc ‖ε' i x‖ ≤ A + M i x * ‖e i x‖ + L * (Pb x + δ * Real.exp (β * x)) := hb
          _ ≤ A + M i x * Pδ i x + L * (Pb x + δ * Real.exp (β * x)) := by linarith
          _ = (A + M i x * P i x + L * Pb x) + (M i x + L) * (δ * Real.exp (β * x)) := by
              simp only [Pδ]; ring
          _ ≤ Q' i x + β ^ 2 * (δ * Real.exp (β * x)) := by linarith
          _ = Q' i x + δ * β * (β * Real.exp (β * x)) := by ring
      have hpos : ‖e i τ‖ ≤ Pδ i τ - Pδ i 0 := by
        refine image_norm_le_of_norm_deriv_right_le_deriv_boundary ((hcont_e i).mono hsub)
          (fun x hx => hasDerivWithinAt_Ici_of_Icc (hIco x hx) (he i x ⟨hx.1, (hIco x hx).2.le⟩))
          (B := fun t => Pδ i t - Pδ i 0) (by simp [he0 i])
          (fun t => (hPδ i t).sub_const (Pδ i 0)) ?_ ⟨hτ0, le_rfl⟩
        intro x hx
        have hxT := hIco x hx
        have hxI : x ∈ Icc 0 T := ⟨hxT.1, hxT.2.le⟩
        calc ‖ε i x‖ ≤ Qδ i x := (below x hx i).2.le
          _ = Q i x + δ * β * Real.exp (β * x) := rfl
          _ ≤ P' i x + δ * (β * Real.exp (β * x)) := by
            have := hPQ i x hxI; nlinarith
      have hPδ0 : 0 < Pδ i 0 := by simp only [Pδ]; have := hP0 i; positivity
      have hQδ0 : 0 < Qδ i 0 := by simp only [Qδ]; have := hQ0 i; positivity
      exact ⟨by linarith, by linarith⟩
    obtain ⟨i, hi⟩ := hτS.2
    rcases hi with h | h
    · linarith [(strict i).1]
    · linarith [(strict i).2]
  intro i t ht
  have hET : 0 < Real.exp (β * T) := Real.exp_pos _
  have lim : ∀ δ > 0, δ * Real.exp (β * T) ≤ η →
      ‖e i t‖ ≤ P i t + δ * Real.exp (β * T) ∧ ‖ε i t‖ ≤ Q i t + δ * β * Real.exp (β * T) := by
    intro δ hδ hδη
    obtain ⟨h1, h2⟩ := key δ hδ hδη i t ht
    have hle : Real.exp (β * t) ≤ Real.exp (β * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hβ0.le)
    constructor
    · nlinarith
    · have : δ * β * Real.exp (β * t) ≤ δ * β * Real.exp (β * T) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      linarith
  constructor
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    set δ := min (ε / 2 / Real.exp (β * T)) (η / Real.exp (β * T))
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ1 : δ * Real.exp (β * T) ≤ ε / 2 := by
      rw [← le_div_iff₀ hET]; exact min_le_left _ _
    have hδ2 : δ * Real.exp (β * T) ≤ η := by
      rw [← le_div_iff₀ hET]; exact min_le_right _ _
    linarith [(lim δ hδ hδ2).1]
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    set δ := min (ε / 2 / (β * Real.exp (β * T))) (η / Real.exp (β * T))
    have hβE : 0 < β * Real.exp (β * T) := by positivity
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ1 : δ * β * Real.exp (β * T) ≤ ε / 2 := by
      rw [mul_assoc, ← le_div_iff₀ hβE]; exact min_le_left _ _
    have hδ2 : δ * Real.exp (β * T) ≤ η := by
      rw [← le_div_iff₀ hET]; exact min_le_right _ _
    linarith [(lim δ hδ hδ2).2]

/-- The barrier exponent `Φ(t) = (K/2) t²/(τ₀²+t²)`. -/
@[expose] def barrierPhi (K τ₀ t : ℝ) : ℝ := K / 2 * (t ^ 2 / (τ₀ ^ 2 + t ^ 2))

theorem hasDerivAt_barrierPhi {K τ₀ : ℝ} (hτ₀ : 0 < τ₀) (t : ℝ) :
    HasDerivAt (barrierPhi K τ₀) (K * t * τ₀ ^ 2 / (τ₀ ^ 2 + t ^ 2) ^ 2) t := by
  have hden : τ₀ ^ 2 + t ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t :=
    (hasDerivAt_pow 2 t).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun t : ℝ => τ₀ ^ 2 + t ^ 2) (2 * t) t := h1.const_add _
  have h3 := (h1.div h2 hden).const_mul (K / 2)
  unfold barrierPhi
  convert h3 using 1
  field_simp
  ring

theorem barrierPhi_nonneg {K τ₀ : ℝ} (hK : 0 ≤ K) (t : ℝ) : 0 ≤ barrierPhi K τ₀ t := by
  unfold barrierPhi; positivity

theorem barrierPhi_le {K τ₀ : ℝ} (hK : 0 ≤ K) (hτ₀ : 0 < τ₀) (t : ℝ) : barrierPhi K τ₀ t ≤ K / 2 := by
  unfold barrierPhi
  have : t ^ 2 / (τ₀ ^ 2 + t ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [sq_nonneg τ₀]
  nlinarith

/-- **P4.** Group-by-group second-order comparison with explicit barriers. -/
theorem second_order_family {ι : Type*} [Fintype ι] {e ε ε' : ι → ℝ → E} {T A L K Mmax η : ℝ}
    {M : ι → ℝ → ℝ} {τ : ι → ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hL : 0 ≤ L) (hτ : ∀ i, 0 < τ i) (hη : 0 < η)
    (he : ∀ i, ∀ t ∈ Icc 0 T, HasDerivWithinAt (e i) (ε i t) (Icc 0 T) t)
    (hε : ∀ i, ∀ t ∈ Icc 0 T, HasDerivWithinAt (ε i) (ε' i t) (Icc 0 T) t)
    (he0 : ∀ i, e i 0 = 0) (hε0 : ∀ i, ε i 0 = 0)
    (hM0 : ∀ i, ∀ t ∈ Icc 0 T, 0 ≤ M i t) (hMmax : ∀ i, ∀ t ∈ Icc 0 T, M i t ≤ Mmax)
    (hMt : ∀ i, ∀ t ∈ Icc 0 T,
      t ^ 2 * M i t ≤ 1 / 4 + K * t ^ 2 * τ i ^ 2 / (τ i ^ 2 + t ^ 2) ^ 2)
    (hLT : L * T ^ 2 * Real.exp (K / 2) ≤ 1 / 4)
    (hboot : ∀ t ∈ Ico 0 T, (∀ k, ‖e k t‖ ≤ 2 * A * Real.exp (K / 2) * t ^ 2 + η) →
      ∀ i (R : ℝ), (∀ k, ‖e k t‖ ≤ R) → ‖ε' i t‖ ≤ A + M i t * ‖e i t‖ + L * R) :
    ∀ i, ∀ t ∈ Icc 0 T, ‖e i t‖ ≤ 2 * A * Real.exp (K / 2) * t ^ 2 ∧
      ‖ε i t‖ ≤ 2 * A * Real.exp (K / 2) * t := by
  set Φ : ι → ℝ → ℝ := fun i => barrierPhi K (τ i)
  set Φ' : ι → ℝ → ℝ := fun i t => K * t * τ i ^ 2 / (τ i ^ 2 + t ^ 2) ^ 2
  have hΦ : ∀ i t, HasDerivAt (Φ i) (Φ' i t) t := fun i => hasDerivAt_barrierPhi (hτ i)
  have hexpΦ : ∀ i t, HasDerivAt (fun t => Real.exp (Φ i t)) (Real.exp (Φ i t) * Φ' i t) t :=
    fun i t => (hΦ i t).exp
  have hP : ∀ i t, HasDerivAt (fun t => 2 * A * t ^ 2 * Real.exp (Φ i t))
      (2 * A * (2 * t) * Real.exp (Φ i t) + 2 * A * t ^ 2 * (Real.exp (Φ i t) * Φ' i t)) t := by
    intro i t
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t :=
      (hasDerivAt_pow 2 t).congr_deriv (by norm_num)
    exact ((h1.const_mul (2 * A)).mul (hexpΦ i t)).congr_deriv (by ring)
  have hQ : ∀ i t, HasDerivAt (fun t => 2 * A * t * Real.exp (Φ i t))
      (2 * A * Real.exp (Φ i t) + 2 * A * t * (Real.exp (Φ i t) * Φ' i t)) t := by
    intro i t
    exact ((((hasDerivAt_id t).const_mul (2 * A))).mul (hexpΦ i t)).congr_deriv (by simp)
  have hΦ'0 : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ Φ' i t := fun i t ht => by
    simp only [Φ']; have := ht.1; positivity
  have hEΦ : ∀ i t, 1 ≤ Real.exp (Φ i t) := fun i t => Real.one_le_exp (barrierPhi_nonneg hK t)
  have hEΦle : ∀ i t, Real.exp (Φ i t) ≤ Real.exp (K / 2) := fun i t =>
    Real.exp_le_exp.2 (barrierPhi_le hK (hτ i) t)
  have hPle : ∀ i, ∀ t ∈ Icc (0 : ℝ) T,
      2 * A * t ^ 2 * Real.exp (Φ i t) ≤ 2 * A * Real.exp (K / 2) * t ^ 2 := fun i t _ => by
    have := hEΦle i t
    have h2 : 0 ≤ 2 * A * t ^ 2 := by positivity
    nlinarith
  have core := barrier_family (M := M) (Mmax := Mmax) (A := A) (L := L)
    (Pb := fun t => 2 * A * Real.exp (K / 2) * t ^ 2) he hε he0 hε0 hP hQ
    (fun i => by simp) (fun i => by simp)
    (fun i t ht => by
      have := hΦ'0 i t ht; have h0 := ht.1; have := hEΦ i t
      have : 0 ≤ 2 * A * t ^ 2 * (Real.exp (Φ i t) * Φ' i t) := by positivity
      nlinarith [mul_nonneg (mul_nonneg hA h0) (Real.exp_pos (Φ i t)).le])
    hPle
    (fun i t ht => by
      have hm := hMt i t ht
      have h0 := ht.1
      have hE := hEΦ i t
      have htΦ : t * Φ' i t = K * t ^ 2 * τ i ^ 2 / (τ i ^ 2 + t ^ 2) ^ 2 := by
        simp only [Φ']; ring
      have hX : 0 ≤ A * Real.exp (Φ i t) := by positivity
      have h1 : M i t * (2 * A * t ^ 2 * Real.exp (Φ i t)) ≤
          2 * (A * Real.exp (Φ i t)) * (1 / 4 + K * t ^ 2 * τ i ^ 2 / (τ i ^ 2 + t ^ 2) ^ 2) := by
        have := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 2 * (A * Real.exp (Φ i t)))
        linarith
      have ht2 : t ^ 2 ≤ T ^ 2 := by have := ht.2; nlinarith
      have h2 : L * (2 * A * Real.exp (K / 2) * t ^ 2) ≤ A / 2 := by
        have : L * t ^ 2 * Real.exp (K / 2) ≤ 1 / 4 :=
          le_trans (by gcongr) hLT
        nlinarith
      have hAe : A ≤ A * Real.exp (Φ i t) := le_mul_of_one_le_right hA hE
      calc A + M i t * (2 * A * t ^ 2 * Real.exp (Φ i t)) + L * (2 * A * Real.exp (K / 2) * t ^ 2)
          ≤ 3 / 2 * (A * Real.exp (Φ i t)) + 2 * (A * Real.exp (Φ i t)) *
              (1 / 4 + K * t ^ 2 * τ i ^ 2 / (τ i ^ 2 + t ^ 2) ^ 2) := by linarith
        _ = 2 * A * Real.exp (Φ i t) + 2 * A * t * (Real.exp (Φ i t) * Φ' i t) := by
          rw [← htΦ]; ring)
    hM0 hMmax hη (fun t ht hle i R hR => hboot t ht (fun k => le_trans (hle k) (by
      linarith [hPle k t (Ico_subset_Icc_self ht)])) i R hR)
  intro i t ht
  obtain ⟨h1, h2⟩ := core i t ht
  have := hEΦle i t
  have h0 := ht.1
  refine ⟨h1.trans (hPle i t ht), h2.trans ?_⟩
  have h2 : 0 ≤ 2 * A * t := by positivity
  nlinarith

end KineticRiesz.Impl.LaneG.Perturb
