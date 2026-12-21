module

public import KineticRiesz.LaneG.PerturbFixed
public import KineticRiesz.LaneG.PerturbP2
public import KineticRiesz.Frozen.LaneG.StepH

/-!
# lem:perturb provider, piece P6c: the assembly for one group size `m`

Consumer: `lem_perturb` (pairs with `m = 2` and triples with `m = 3`). From the per-orbit facts on
`[-h, h]` (P3), the external bounds (P2, `extForce_bound` and `extForce_lip`) and two scale limits,
this gives the two `∃ Cst, ∃ N₀` conclusions of the statement for the orbit class `Orb`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Perturb

open Set Filter Topology KineticRiesz.LaneG

theorem sepB_pos {D : ℝ} {N : ℕ} (hN : 0 < N) : 0 < sepB D N := by
  unfold sepB; exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _

theorem stepH_pos {H : ℝ} {N : ℕ} (hN : 0 < N) : 0 < stepH H N := by
  unfold stepH; exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _

theorem accelA_nonneg {d : ℕ} {s D : ℝ} (N : ℕ) : 0 ≤ accelA d s D N := by
  unfold accelA sepB; split_ifs <;> positivity

theorem lipL_nonneg {d : ℕ} {s D : ℝ} (N : ℕ) : 0 ≤ lipL d s D N := by
  unfold lipL; split_ifs
  · positivity
  · exact div_nonneg (accelA_nonneg N) (by unfold sepB; positivity)

/-- The per-orbit package that P3 supplies for every orbit of the class, at sample size `N = m n`. -/
@[expose] def OrbitPkg {d m : ℕ} (s lam D H ρP K A₀ : ℝ) (N : ℕ) (w : ℝ → Config d m) : Prop :=
  ∃ ρw : ℝ → ℝ, ∃ τw : ℝ, 0 < τw ∧ ∃ ρmin : ℝ, 0 < ρmin ∧
    IsGroupOrbit s (lam / (N : ℝ)) w ∧
    (∀ t ∈ Icc (-stepH H N) (stepH H N), ρmin ≤ ρw t) ∧
    (∀ t ∈ Icc (-stepH H N) (stepH H N), ∀ a b : Fin m, a ≠ b → ρw t ≤ ‖(w t a).1 - (w t b).1‖) ∧
    (∀ t ∈ Icc (-stepH H N) (stepH H N), t ^ 2 * Mint s lam m N (ρw t) ≤
      1 / 4 + K * t ^ 2 * τw ^ 2 / (τw ^ 2 + t ^ 2) ^ 2) ∧
    (∀ t ∈ Icc (-stepH H N) (stepH H N),
      2 * (A₀ * accelA d s D N) * Real.exp (K / 2) * t ^ 2 ≤ ρw t / 8) ∧
    (∀ p : Pos d, ‖p‖ ≤ ρP → ∀ t ∈ Icc (-stepH H N) (stepH H N), ∀ a : Fin m,
      ‖t • p + (w t a).1‖ ≤ sepB D N / 2)

theorem eventually_le_of_tendsto_zero {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) : ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → f N ≤ ε :=
  eventually_atTop.1 (hf.eventually (ge_mem_nhds hε))

/-- The common assembly. `Orb N w` is the orbit class (`IsPairOrbit` or `IsTripleOrbit` with a
parameter in the compact set); `hOrb` is P3, `hLip` and `hsmB` are the scale limits (P6b). -/
theorem assemble {d m : ℕ} (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hm : 1 ≤ m)
    {lam : ℝ} (hlam : 0 < lam) {D H : ℝ} (hD : (0 < s → 1 / (d : ℝ) < D) ∧ (s = 0 → D = 3))
    {ρC ρP C₀ R₀ r ρ₄ c : ℝ} (hρC : 0 < ρC) (hC₀ : 0 < C₀) (hR₀ : 2 * ρC < R₀)
    (Orb : ℕ → (ℝ → Config d m) → Prop)
    (hOrb : ∃ K, 0 ≤ K ∧ ∀ A₀ : ℝ, 0 < A₀ → ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ m * n →
      ∀ w, Orb (m * n) w → OrbitPkg (m := m) s lam D H ρP K A₀ (m * n) w)
    (hLip : Tendsto (fun N : ℕ => lipL d s D N * stepH H N ^ 2) atTop (𝓝 0))
    (hsmB : Tendsto (fun N : ℕ => accelA d s D N * stepH H N ^ 2 / sepB D N) atTop (𝓝 0)) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ m * n →
      (∀ (C P : Fin n → Pos d) (w : Fin n → ℝ → Config d m),
        IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c m n C P →
        (∀ i, Orb (m * n) (w i)) →
        ∃ x : ℝ → Config d (m * n),
          IsCFSolutionIcc (odeField s lam) (-stepH H (m * n)) (stepH H (m * n)) (grpConfig C P w 0) x ∧
          (∀ x', IsCFSolutionIcc (odeField s lam) (-stepH H (m * n)) (stepH H (m * n))
              (grpConfig C P w 0) x' → ∀ t ∈ Icc (-stepH H (m * n)) (stepH H (m * n)), x' t = x t) ∧
          ∀ t ∈ Icc (-stepH H (m * n)) (stepH H (m * n)), ∀ j,
            ‖(x t j).1 - (grpConfig C P w t j).1‖ ≤ Cst * t ^ 2 * accelA d s D (m * n) ∧
            ‖(x t j).2 - (grpConfig C P w t j).2‖ ≤ Cst * |t| * accelA d s D (m * n)) ∧
      ∀ (C P C' P' : Fin n → Pos d) (w : Fin n → ℝ → Config d m),
        IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c m n C P →
        IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c m n C' P' →
        (∀ i, Orb (m * n) (w i)) →
        ∀ x x' : ℝ → Config d (m * n),
          IsCFSolutionIcc (odeField s lam) (-stepH H (m * n)) (stepH H (m * n)) (grpConfig C P w 0) x →
          IsCFSolutionIcc (odeField s lam) (-stepH H (m * n)) (stepH H (m * n)) (grpConfig C' P' w 0) x' →
          ∀ t ∈ Icc (-stepH H (m * n)) (stepH H (m * n)), ∀ j,
            max (‖((x t j).1 - (grpConfig C P w t j).1) - ((x' t j).1 - (grpConfig C' P' w t j).1)‖ /
                  stepH H (m * n))
                ‖((x t j).2 - (grpConfig C P w t j).2) - ((x' t j).2 - (grpConfig C' P' w t j).2)‖ ≤
              Cst * stepH H (m * n) ^ 2 * lipL d s D (m * n) *
                ⨆ i, max (‖C i - C' i‖ / stepH H (m * n)) ‖P i - P' i‖ := by
  have hs0 : 0 ≤ s := by rcases hs with h | h <;> linarith [h.1]
  obtain ⟨Cst₂, hCst₂, N₂, hN₂⟩ := extForce_bound d s hs m hm D hD ρC ρP C₀ R₀ r ρ₄ c hρC hC₀ hR₀
  obtain ⟨Cst₃, hCst₃, N₃, hN₃⟩ := extForce_lip d s hs m hm D hD ρC ρP C₀ R₀ r ρ₄ c hρC hC₀ hR₀
  obtain ⟨K, hK, hOrbK⟩ := hOrb
  obtain ⟨N₁, hN₁⟩ := hOrbK (lam * Cst₂) (by positivity)
  set E := Real.exp (K / 2) with hE
  have hEpos : 0 < E := Real.exp_pos _
  obtain ⟨N₄, hN₄⟩ := eventually_le_of_tendsto_zero hLip
    (ε := 1 / (4 * (lam * Cst₃) * E)) (by positivity)
  obtain ⟨N₅, hN₅⟩ := eventually_le_of_tendsto_zero hsmB
    (ε := 1 / (8 * (lam * Cst₂) * E)) (by positivity)
  refine ⟨max (2 * (lam * Cst₂) * E) (4 * (lam * Cst₃) * E), by positivity,
    max 1 (max N₁ (max N₂ (max N₃ (max N₄ N₅)))), ?_⟩
  intro n hn
  simp only [max_le_iff] at hn
  obtain ⟨hn1, hnN₁, hnN₂, hnN₃, hnN₄, hnN₅⟩ := hn
  have hNpos : 0 < m * n := by omega
  have hnpos : 0 < n := Nat.pos_of_mul_pos_left hNpos
  set N := m * n with hNdef
  set T := stepH H N with hTdef
  set B := sepB D N with hBdef
  set A := lam * Cst₂ * accelA d s D N with hAdef
  set Lc := lam * Cst₃ * lipL d s D N with hLcdef
  have hT : 0 < T := stepH_pos hNpos
  have hB : 0 < B := sepB_pos hNpos
  have hA : 0 ≤ A := by have := accelA_nonneg (d := d) (s := s) (D := D) N; positivity
  have hLc : 0 ≤ Lc := by have := lipL_nonneg (d := d) (s := s) (D := D) N; positivity
  have hLT : Lc * T ^ 2 * E ≤ 1 / 4 := by
    have h4 := hN₄ N hnN₄
    have hc : 0 < 4 * (lam * Cst₃) * E := by positivity
    rw [le_div_iff₀ hc] at h4
    calc Lc * T ^ 2 * E = lipL d s D N * stepH H N ^ 2 * (4 * (lam * Cst₃) * E) / 4 := by
          rw [hLcdef, hTdef]; ring
      _ ≤ 1 / 4 := by linarith
  have hsmB' : 2 * A * E * T ^ 2 ≤ B / 4 := by
    have h5 := hN₅ N hnN₅
    have hc : 0 < 8 * (lam * Cst₂) * E := by positivity
    rw [le_div_iff₀ hc, div_mul_eq_mul_div, div_le_iff₀ hB] at h5
    calc 2 * A * E * T ^ 2 = accelA d s D N * stepH H N ^ 2 * (8 * (lam * Cst₂) * E) / 4 := by
          rw [hAdef, hTdef]; ring
      _ ≤ 1 * B / 4 := by gcongr
      _ = B / 4 := by ring
  have hsepC : ∀ (C P : Fin n → Pos d), IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c m n C P →
      ∀ i l, i ≠ l → 4 * B ≤ ‖C i - C l‖ := fun C P hC i l hil => by
    have := hC.2.1 i l hil; rw [← hBdef] at this; linarith
  have hext : ∀ (C P : Fin n → Pos d), IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c m n C P →
      ∀ X : Config d N, (∀ j, ‖(X j).1 - C (grpOf j)‖ ≤ B) →
      ∀ j, ‖(lam / (N : ℕ)) • extForce s X j‖ ≤ A := fun C P hC X hX j => by
    have := hN₂ n hnN₂ C P hC X hX j
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_eq_mul_inv, mul_assoc, hAdef,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left this hlam.le
  have hextL : ∀ (C P C' P' : Fin n → Pos d), IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c m n C P →
      IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c m n C' P' →
      ∀ X X' : Config d N, (∀ j, ‖(X j).1 - C (grpOf j)‖ ≤ B) →
      (∀ j, ‖(X' j).1 - C' (grpOf j)‖ ≤ B) →
      ∀ j, ‖(lam / (N : ℕ)) • (extForce s X j - extForce s X' j)‖ ≤
        Lc * ⨆ k, ‖(X k).1 - (X' k).1‖ := fun C P C' P' hC hC' X X' hX hX' j => by
    have := hN₃ n hnN₃ C P C' P' hC hC' X X' hX hX' j
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_eq_mul_inv, mul_assoc, hLcdef,
      mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hlam.le
    simpa only [mul_assoc] using this
  -- choose the per-group orbit data
  have hpkg : ∀ (w : Fin n → ℝ → Config d m), (∀ i, Orb N (w i)) →
      ∃ ρ : Fin n → ℝ → ℝ, ∃ τ₀ : Fin n → ℝ, ∃ ρmin : ℝ, 0 < ρmin ∧
        (∀ (C P : Fin n → Pos d), IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c m n C P →
          CoreHyp s lam T A K B ρmin τ₀ C (grpConfig C P w) ρ) := by
    intro w hw
    have hW := fun i => hN₁ n hnN₁ (w i) (hw i)
    choose ρ τ₀ hτ₀ ρm hρm hgo hρ hint hMt hsm hdisp using hW
    have : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
    refine ⟨ρ, τ₀, Finset.univ.inf' Finset.univ_nonempty ρm,
      (Finset.lt_inf'_iff _).2 fun i _ => hρm i, fun C P hC => ?_⟩
    refine grpConfig_coreHyp hτ₀ hgo (fun i t ht =>
      (Finset.inf'_le _ (Finset.mem_univ i)).trans (hρ i t ht)) hint hMt
      (fun i t ht => by simpa only [hAdef, mul_assoc] using hsm i t ht) hsmB'
      (fun i t ht a => hdisp i (P i) (hC.1 i).2 t ht a) (hext C P hC)
  refine ⟨fun C P w hC hw => ?_, fun C P C' P' w hC hC' hw x x' hx hx' => ?_⟩
  · obtain ⟨ρ, τ₀, ρmin, hρmin, hH⟩ := hpkg w hw
    obtain ⟨x, hx, hu, hb⟩ := fixed_motion hs0 hlam hA hK hB hρmin hT.le (hH C P hC) (hsepC C P hC)
      hLc hLT (hextL C P C P hC hC)
    refine ⟨x, hx, hu, fun t ht j => ?_⟩
    obtain ⟨h1, h2⟩ := hb t ht j
    have hacc := accelA_nonneg (d := d) (s := s) (D := D) N
    have hc : 2 * A * E = 2 * (lam * Cst₂) * E * accelA d s D N := by rw [hAdef]; ring
    constructor
    · refine h1.trans ?_
      rw [hc]
      have : 2 * (lam * Cst₂) * E ≤ max (2 * (lam * Cst₂) * E) (4 * (lam * Cst₃) * E) :=
        le_max_left _ _
      calc 2 * (lam * Cst₂) * E * accelA d s D N * t ^ 2
          = (2 * (lam * Cst₂) * E) * (t ^ 2 * accelA d s D N) := by ring
        _ ≤ max (2 * (lam * Cst₂) * E) (4 * (lam * Cst₃) * E) * (t ^ 2 * accelA d s D N) := by
          gcongr
        _ = _ := by ring
    · refine h2.trans ?_
      rw [hc]
      have : 2 * (lam * Cst₂) * E ≤ max (2 * (lam * Cst₂) * E) (4 * (lam * Cst₃) * E) :=
        le_max_left _ _
      calc 2 * (lam * Cst₂) * E * accelA d s D N * |t|
          = (2 * (lam * Cst₂) * E) * (|t| * accelA d s D N) := by ring
        _ ≤ max (2 * (lam * Cst₂) * E) (4 * (lam * Cst₃) * E) * (|t| * accelA d s D N) := by
          gcongr
        _ = _ := by ring
  · obtain ⟨ρ, τ₀, ρmin, hρmin, hH⟩ := hpkg w hw
    intro t ht j
    refine (fixed_lip hs0 hlam hA hK hB hρmin hT (hH C P hC) (hH C' P' hC') hLc hLT
      (hextL C P C' P' hC hC') hx hx' t ht j).trans ?_
    set D₀ := ⨆ i, max (‖C i - C' i‖ / T) ‖P i - P' i‖
    have hD₀ : 0 ≤ D₀ := Real.iSup_nonneg fun i => le_max_of_le_right (norm_nonneg _)
    have hl := lipL_nonneg (d := d) (s := s) (D := D) N
    have : 4 * (lam * Cst₃) * E ≤ max (2 * (lam * Cst₂) * E) (4 * (lam * Cst₃) * E) :=
      le_max_right _ _
    calc 4 * Lc * E * T ^ 2 * D₀ = (4 * (lam * Cst₃) * E) * (T ^ 2 * lipL d s D N * D₀) := by
          rw [hLcdef]; ring
      _ ≤ max (2 * (lam * Cst₂) * E) (4 * (lam * Cst₃) * E) * (T ^ 2 * lipL d s D N * D₀) := by
          gcongr
      _ = _ := by ring

end KineticRiesz.Impl.LaneG.Perturb
