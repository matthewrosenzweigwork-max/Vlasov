module

public import KineticRiesz.Pro.ClassTC15

/-! TC-15. The reference flow is the actual solution in the frozen
statement. The residual acceleration is measured relative to the
centered kernel, with the self and quadrature biases kept deterministic. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneF

variable {d q n N : ℕ} {hq : 2 * q ≤ d} {s c T : ℝ}
variable {μ h : Phase d → ℝ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
variable {Φ : ℝ → Phase d → Phase d}

lemma exists_fluct_r (hp : 2 ≤ d - q) (he : orbitExcess d q s < 1 / 4) :
    ∃ r : ℝ, 1 < r ∧ r ≤ 2 ∧
      (((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s) * r < ((d - q : ℕ) : ℝ) := by
  let p := ((d - q : ℕ) : ℝ)
  let a := p / 2 + orbitExcess d q s
  have hp' : 2 ≤ p := by unfold p; exact_mod_cast hp
  have he0 : 0 ≤ orbitExcess d q s := le_max_right _ _
  have ha : 0 < a := by unfold a; linarith
  have hlt : 1 < p / a := (lt_div_iff₀ ha).mpr (by unfold a; linarith)
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min (by norm_num : (1 : ℝ) < 2) hlt)
  exact ⟨r, hr, hr'.le.trans (min_le_left _ _),
    (mul_comm a r).trans_lt ((lt_div_iff₀ ha).mp (hr'.trans_le (min_le_right _ _)))⟩

lemma pathFluct_marginal (s : ℝ) (hq : 2 * q ≤ d) (N : ℕ) (side : Fin n → Fin q → ℕ)
    (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {Y : ℝ → (Fin n → Phase d) → Fin n → Phase d}
    (hY : Measurable (fun p : (Fin n → Phase d) × ℝ => Y p.2 p.1))
    {ν : Measure (Fin n → Phase d)} {w : ℝ≥0∞}
    (hp : ∀ j, IsProbabilityMeasure (densMeas (compDens μ Ψ j t)))
    (hlaw : ν.map (Y t) ≤ w • Measure.pi (fun j => densMeas (compDens μ Ψ j t)))
    (i : Fin n) :
    ∫⁻ x, ENNReal.ofReal (pathFluct s hq N side μ Ψ hT Y i x t) ∂ν ≤
      w * ∫⁻ Z, ‖fluct s hq N side μ Ψ t i (Z i) Z‖ₑ ∂(Measure.pi fun j => densMeas (compDens μ Ψ j t)) := by
  have hyt : Measurable (Y t) := hY.comp (show Measurable (fun z : Fin n → Phase d => (z, t)) by fun_prop)
  simp only [pathFluct, projIcc_of_mem hT ht, ofReal_norm]
  exact dominated_integral hyt hlaw (fluct_measurable s hq N side μ Ψ t hp i).enorm

lemma measurable_time_slice {X : Type*} [MeasurableSpace X] {g : X → ℝ → ℝ}
    (h : Measurable (Function.uncurry g)) (x : X) : Measurable (g x) :=
  h.comp (show Measurable (fun t : ℝ => (x, t)) by fun_prop)

theorem tc15 (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1)
    (hp : 2 ≤ d - q) (he : orbitExcess d q s < 1 / 4)
    (hb : BumpWith q hq c h μ) (hT : 0 ≤ T) (hT' : ENNReal.ofReal T < rieszTMax s μ)
    (hΦ : IsRieszCharSol s μ T Φ) {K : Set (Pos d)} (hK : IsCompact K)
    {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (V W : ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ C D : ℝ≥0∞, C ≠ ⊤ ∧ D ≠ ⊤ ∧
      ∀ (l : ℝ) (n N : ℕ) (side : Fin n → Fin q → ℕ)
      (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (ν : Measure (Fin n → Phase d)) [SFinite ν]
      (Y : ℝ → (Fin n → Phase d) → Fin n → Phase d) (S : Set (Fin n → Phase d))
      (A : ℝ → (Fin n → Phase d) → Fin n → Pos d) (e : ℝ) (τ ε : ℝ≥0∞),
      0 < n → (∑ i, ∏ k, side i k) = N → 0 ≤ e → τ ≠ 0 → τ ≠ ⊤ →
      (ENNReal.ofReal (e*T) + τ) * D < ε →
      (∀ j, ContinuousOn (fun p : ℝ × Phase d => h (Ψ j p.1 0 p.2)) (Icc (0 : ℝ) T ×ˢ univ)) →
      Measurable (fun p : (Fin n → Phase d) × ℝ => Y p.2 p.1) →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ j, Measurable (compDens μ Ψ j t)) →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ j, IsProbabilityMeasure (densMeas (compDens μ Ψ j t))) →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ j y, compDens μ Ψ j t y ≤ M) →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ j y, compDens μ Ψ j t y ≠ 0 → ‖y.2‖ ≤ V) →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ j y, compDens μ Ψ j t y ≠ 0 → y.1 ∈ K ∧ ∀ k, δ ≤ planeRadius q hq k y.1) →
      (∀ j, (n : ℝ) * gridWeight N side j ≤ W) →
      (∀ t ∈ Icc (0 : ℝ) T, (ν.restrict S).map (Y t) ≤ (n : ℝ≥0∞) ^ (3 * l) •
        Measure.pi (fun j => densMeas (compDens μ Ψ j t))) →
      (∀ x ∈ S, ∀ i, ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun u => Y u x i)
        ((Y t x i).2, A t x i) (Icc 0 T) t) →
      (∀ x ∈ S, ∀ i, ∀ t ∈ Icc (0 : ℝ) T,
        ‖A t x i - rieszField s ((pushDensity μ Φ t).map Prod.fst) (Y t x i).1‖ ≤
          e + ‖fluct s hq N side μ Ψ t i (Y t x i) (Y t x)‖) →
      ν {x | x ∈ S ∧ ε ≤ repError N side T Φ (fun t => Y t x)} ≤
        ENNReal.ofReal T * ((n : ℝ≥0∞) ^ (3 * l - γ) * C) / τ := by
  obtain ⟨r, hr, hr2, har⟩ := exists_fluct_r hp he
  obtain ⟨C, _, hC⟩ := fluct_moment d q s hs0 hq hp K hK δ hδ V M W r hM hr.le hr2 har
  obtain ⟨_, L, _, _, _, _, hLip, -⟩ := LemEstCloseRef.ref_data hd hs0 hsd hb hT' hΦ
  let L' := max 1 (L : ℝ)
  have hγ : 0 < 1 - 1 / r := sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < r)).mpr (by linarith))
  refine ⟨1 - 1 / r, hγ, 1 + ENNReal.ofReal C, ENNReal.ofReal (Real.exp (L' * T)),
    ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩, ENNReal.ofReal_ne_top, ?_⟩
  intro l n N side Ψ ν _ Y S A e τ ε hn hcard he' hτ hτ' hgap hΨ hY hm hp' hfm hfV hfK hW hlaw hdY hA
  have hsize : Fintype.card (Σ i, GridIdx (side i)) = N := by
    simp only [Fintype.card_sigma, ThClassAliasOp.card_gridIdx, hcard]
  let G (b : Σ i, GridIdx (side i)) x t := ENNReal.ofReal (pathFluct s hq N side μ Ψ hT Y b.1 x t)
  let E (b : Σ i, GridIdx (side i)) (x : Fin n → Phase d) :=
    ⨆ t : Icc (0 : ℝ) T, edist (Y t x b.1) (Φ t (Y 0 x b.1))
  have hmG := pathFluct_meas s N side hT hb hΨ hY
  refine average_deviation hsize ν S hT G (fun b => (hmG b.1).ennreal_ofReal) ?_ hτ hτ' hgap E ?_
  · intro t ht b
    have hi := pathFluct_marginal s hq N side hT ht hY (hp' t ht) (hlaw t ht) b.1
    have hj := fluct_first b.1 (hp' t ht) hn hr.le
      (hC n N side μ Ψ t b.1 (hm t ht) (hp' t ht) (hfm t ht) (hfV t ht) (hfK t ht) hW)
    refine hi.trans ((mul_le_mul_right hj _).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.rpow_add _ _ (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n),
      show 3 * l + (1 / r - 1) = 3 * l - (1 - 1 / r) by ring]
  · intro x hx b
    let F := fun t => rieszField s ((pushDensity μ Φ t).map Prod.fst)
    have h0 : Y 0 x b.1 = Φ 0 (Y 0 x b.1) := by
      simpa using (hΦ.flow_eq (Y 0 x b.1) 0 ⟨le_rfl, hT⟩).symm
    have hgm : Measurable (pathFluct s hq N side μ Ψ hT Y b.1 x) :=
      measurable_time_slice (hmG b.1) x
    refine compare_path (Z := fun t => Y t x b.1) (Φ := fun t => Φ t (Y 0 x b.1))
      (F := F) (A := fun t => A t x b.1) hT (le_max_left _ (L : ℝ)) he' hgm
      (fun _ => norm_nonneg _) h0 (hdY x hx b.1)
      (LemEstCloseRef.ref_hasDeriv hd hs0 hsd hb hΦ _) ?_ ?_
    · exact fun t ht x y => ((hLip t ht).norm_sub_le x y).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    · intro t ht
      simpa only [pathFluct, projIcc_of_mem hT ht] using hA x hx b.1 t ht

end KineticRiesz.Pro.Class
