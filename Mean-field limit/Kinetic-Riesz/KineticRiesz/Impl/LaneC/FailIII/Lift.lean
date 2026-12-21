module

public import KineticRiesz.Impl.LaneC.FailIII.PosCore
public import KineticRiesz.Impl.LaneC.FailIII.Endpoint
public import KineticRiesz.Impl.LaneG.FailEntUpper
public import KineticRiesz.Impl.LaneG.FailEntPairCast
public import KineticRiesz.Impl.LaneG.FailEntInternal
public import KineticRiesz.Impl.LaneD.PairI1M0
public import KineticRiesz.Impl.LaneD.PairCompact
public import KineticRiesz.Impl.LaneD.PairCentralSpec
public import KineticRiesz.LaneG.FailureE1

/-!
# th:failure (iii), node Fiii4 (part 4c): Fiii4-pos for pairs (`d ≥ 2`)

Source l.6372-6378 (positivity compact set at each stage), consumed at l.6455-6460 (`b_N`).

* `ae_centralLaw_map` (generic): an almost-sure property of the central law whose internal law is a
  push-forward `ν.map φ` (`φ` only a.e.-measurable) follows from the same property at parameter level.
  In pinned Mathlib a push-forward along a non-a.e.-measurable map is an arbitrary Dirac mass, so the
  a.e.-measurability of `φ` is used (I1-M, D's staged `PairI1M0.i1m`).
* `endpoint_pair_m`: `endpoint_pair` (part 4b) at a group size `m = 2` read through `castCfg`.
* `fiii4_pos_two_le`: the Fiii4-pos conclusion for `2 ≤ d` (extra premise `2 ≤ d`, distinct name; it
  is NOT the interface export and is not counted until the `d = 1` branch is settled, plan FINDING F-III-1).

Inputs (staged, unconditional): `pairCentral_compact` (I1-K, D), `i1m` (I1-M, D), `measurable_exactFlowAt`
(F, from G's I2), `measurableSet_allowed_fst` (G), `isProbabilityMeasure_cpLaw`, `isProbabilityMeasure_pairParamLaw`
(G), `ae_capLaw`, `ae_capLaw_srcS`, `ae_pos_of_tsupport` (D). Author C, reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory Set Filter Topology Metric ProbabilityTheory KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Impl.LaneD
open scoped ENNReal

variable {d : ℕ}

/-- Almost-sure properties of the central law with a pushed-forward internal law. -/
theorem ae_centralLaw_map {m n : ℕ} {Q : Type*} [MeasurableSpace Q]
    (cp : Measure (Pos d × Pos d)) [IsFiniteMeasure cp] (ν : Measure Q) [IsFiniteMeasure ν]
    {φ : Q → Config d m} (hφ : AEMeasurable φ ν)
    (allowed : (Fin n → Pos d) → (Fin n → Pos d) → Prop)
    (hA : MeasurableSet {ω : Fin n → (Pos d × Pos d) × Config d m |
      allowed (fun i => (ω i).1.1) (fun i => (ω i).1.2)})
    (W : Config d m → ℝ → Config d m) (hW0 : ∀ X, W X 0 = X)
    (p : Config d (m * n) → Prop) (hp : MeasurableSet {Z | p Z})
    (hdet : ∀ᵐ ω ∂(Measure.pi fun _ : Fin n => cp.prod ν),
      allowed (fun i => (ω i).1.1) (fun i => (ω i).1.2) →
        p (grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2) (fun i => W (φ (ω i).2)) 0)) :
    ∀ᵐ Z ∂(centralLaw cp (ν.map φ) allowed W), p Z := by
  set g := fun ω : Fin n → (Pos d × Pos d) × Config d m =>
    grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2) (fun i => W (ω i).2) 0 with hgdef
  have hg_eq : g = fun ω k => ((ω (finProdFinEquiv.symm k).2).1.1 +
      (0 : ℝ) • (ω (finProdFinEquiv.symm k).2).1.2 +
      ((ω (finProdFinEquiv.symm k).2).2 (finProdFinEquiv.symm k).1).1,
      (ω (finProdFinEquiv.symm k).2).1.2 +
        ((ω (finProdFinEquiv.symm k).2).2 (finProdFinEquiv.symm k).1).2) := by
    funext ω k
    simp [g, grpConfig, hW0]
  have hgm : Measurable g := by
    rw [hg_eq]
    refine Measurable.of_eval fun k => ?_
    refine Measurable.prodMk ?_ ?_
    · fun_prop
    · fun_prop
  set A := {ω : Fin n → (Pos d × Pos d) × Config d m |
    allowed (fun i => (ω i).1.1) (fun i => (ω i).1.2)} with hAdef
  set F := fun ω : Fin n → (Pos d × Pos d) × Q => fun i => ((ω i).1, φ (ω i).2) with hFdef
  have hfa : AEMeasurable (fun x : (Pos d × Pos d) × Q => (x.1, φ x.2)) (cp.prod ν) :=
    measurable_fst.aemeasurable.prodMk
      (hφ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hfac : (cp.prod ν).map (fun x : (Pos d × Pos d) × Q => (x.1, φ x.2)) =
      cp.prod (ν.map φ) := by
    have := Measure.map_prod_map_of_aemeasurable cp ν aemeasurable_id hφ
    rw [Measure.map_id] at this
    exact this.symm
  have : ∀ _ : Fin n,
      SigmaFinite ((cp.prod ν).map (fun x : (Pos d × Pos d) × Q => (x.1, φ x.2))) :=
    fun _ => by rw [hfac]; infer_instance
  have hpi : (Measure.pi fun _ : Fin n => cp.prod ν).map F =
      Measure.pi fun _ : Fin n => cp.prod (ν.map φ) := by
    rw [Measure.pi_map_pi (fun _ => hfa)]
    simp only [hfac]
  have hFa : AEMeasurable F (Measure.pi fun _ : Fin n => cp.prod ν) := by
    refine AEMeasurable.of_eval fun i => ?_
    exact hfa.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ i)
  have key : ∀ᵐ ω ∂(Measure.pi fun _ : Fin n => cp.prod (ν.map φ)), ω ∈ A → p (g ω) := by
    have hmeas : MeasurableSet {ω | ω ∈ A → p (g ω)} := hA.imp (hgm hp)
    rw [← hpi]
    exact (ae_map_iff hFa hmeas).2 hdet
  unfold centralLaw
  rw [ae_map_iff hgm.aemeasurable hp]
  filter_upwards [cond_absolutelyContinuous.ae_le key, ae_cond_mem hA] with ω h1 h2 using h1 h2

theorem neg_mem_pairUGood {δ : FailData d} {u : Pos d} (hu : u ∈ pairUGood δ) :
    -u ∈ pairUGood δ := by
  obtain ⟨p, n, hp, hπ, hn, hg, h⟩ := hu
  refine ⟨p, n, hp, hπ, hn, hg, ?_⟩
  rcases h with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (neg_neg _)

/-- Part 4b at a group size `m = 2`, read through `castCfg`, as membership in the level-`j`
positivity set. -/
theorem endpoint_pair_m {m : ℕ} (hm : m = 2) (hd : 2 ≤ d) {s : ℝ} (hsr : (0 < s ∧ s < d) ∨ s = 0)
    {δ : FailData d} (hδ : IsFailData d s δ) {lam : ℝ} (hlam : 0 < lam) {K : Set (PairParam d)}
    (hK : IsCompact K) (hKdom : ∀ k ∈ K, IsPairParamDomain s k) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (Cc P : Fin n → Pos d) (Y : Fin n → Config d 2),
      IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ m n Cc P →
      (∀ i, ‖Cc i‖ ≤ radIn j δ.ρC ∧ ‖P i‖ ≤ radIn j δ.ρP) →
      (∀ i, ∃ k ∈ K, k.1 • pairNMinus s k ∈ pairUGood δ ∧
        k.1 • srcS d (pairNPlus s k) ∈ pairUGood δ ∧
        ∃ w, IsPairOrbit s lam (m * n) k w ∧ w 0 = Y i) →
      ∀ jj : Fin (m * n),
        exactFlowAt (odeField s lam) (-stepH δ.H (m * n)) (stepH δ.H (m * n)) (-stepH δ.H (m * n))
            (grpConfig Cc P (fun i => groupOrbitOf s (lam / (m * n : ℕ)) (castCfg hm.symm (Y i))) 0)
            jj ∈ closedBall (0 : Pos d) (radOut j δ.ρC) ×ˢ
              cthickening (radOut j δ.ρP) (closure (pairUGood δ)) ∧
        ((srcS d (exactFlowAt (odeField s lam) (-stepH δ.H (m * n)) (stepH δ.H (m * n))
            (stepH δ.H (m * n))
            (grpConfig Cc P (fun i => groupOrbitOf s (lam / (m * n : ℕ)) (castCfg hm.symm (Y i))) 0)
            jj).1,
          srcS d (exactFlowAt (odeField s lam) (-stepH δ.H (m * n)) (stepH δ.H (m * n))
            (stepH δ.H (m * n))
            (grpConfig Cc P (fun i => groupOrbitOf s (lam / (m * n : ℕ)) (castCfg hm.symm (Y i))) 0)
            jj).2) : Phase d) ∈ closedBall (0 : Pos d) (radOut j δ.ρC) ×ˢ
              cthickening (radOut j δ.ρP) (closure (pairUGood δ)) := by
  subst hm
  filter_upwards [endpoint_pair hd hsr hδ hlam hK hKdom j (pairUGood δ)
    (fun u hu => neg_mem_pairUGood hu)] with n hn
  intro Cc P Y hall hCP hY jj
  simp only [castCfg_rfl]
  obtain ⟨⟨h1, u, hu, h2⟩, ⟨h3, u', hu', h4⟩⟩ := hn Cc P Y hall hCP hY jj
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [mem_closedBall, dist_zero_right]; exact h1
  · exact mem_cthickening_of_dist_le _ u _ _ (subset_closure hu) (by rw [dist_eq_norm]; exact h2)
  · rw [mem_closedBall, dist_zero_right]; exact h3
  · exact mem_cthickening_of_dist_le _ u' _ _ (subset_closure hu') (by rw [dist_eq_norm]; exact h4)

/-- Parameter-level a.e. facts of the pair law: `p > 0`, `π p > 0`, unit caps with positive density. -/
theorem ae_pairParamLaw_good (hd : 2 ≤ d) {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ) :
    ∀ᵐ q ∂(pairParamLaw δ.π δ.ϑ δ.g), 0 < q.1 ∧ 0 < δ.π q.1 ∧ ‖q.2.1‖ = 1 ∧ 0 < δ.g q.2.1 ∧
      ‖srcS d q.2.2.1‖ = 1 ∧ 0 < δ.g (srcS d q.2.2.1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpair, -⟩ := hδ
  obtain ⟨hπs, hπ0, -, -, hπI, -, -, -, -, ε₀, hcapd⟩ := hpair hd
  obtain ⟨hSinv, -, -, hgs, hg0, -⟩ := hcapd
  have hg : Continuous δ.g := hgs.continuous
  have hπm : Measurable fun x : ℝ => ENNReal.ofReal (δ.π x) :=
    ENNReal.measurable_ofReal.comp hπs.continuous.measurable
  have h1 : ∀ᵐ q ∂(pairParamLaw δ.π δ.ϑ δ.g), 0 < q.1 ∧ δ.π q.1 ≠ 0 := by
    have h1' : ∀ᵐ x ∂((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (δ.π x)),
        0 < x ∧ δ.π x ≠ 0 := by
      filter_upwards [PairCentralSpec.ae_pos_of_tsupport hπs.continuous hπI,
        (ae_withDensity_iff (p := fun x => δ.π x ≠ 0) hπm).2 (Eventually.of_forall fun x hx => by
          intro h; exact hx (by simp [h]))] with x hx1 hx2 using ⟨hx1, hx2⟩
    unfold pairParamLaw
    exact Measure.quasiMeasurePreserving_fst.ae h1'
  have h2 : ∀ᵐ q ∂(pairParamLaw δ.π δ.ϑ δ.g), ‖q.2.1‖ = 1 ∧ δ.g q.2.1 ≠ 0 := by
    unfold pairParamLaw
    exact Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (PairCentralSpec.ae_capLaw hg))
  have h3 : ∀ᵐ q ∂(pairParamLaw δ.π δ.ϑ δ.g),
      ‖(srcS d).symm q.2.2.1‖ = 1 ∧ δ.g ((srcS d).symm q.2.2.1) ≠ 0 := by
    unfold pairParamLaw
    exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (PairCentralSpec.ae_capLaw_srcS hg)))
  have hsymm : ∀ y : Pos d, (srcS d).symm y = srcS d y := fun y => by
    conv_lhs => rw [← hSinv y]
    exact (srcS d).symm_apply_apply _
  filter_upwards [h1, h2, h3] with q hq1 hq2 hq3
  rw [hsymm] at hq3
  exact ⟨hq1.1, lt_of_le_of_ne (hπ0 _) (Ne.symm hq1.2), hq2.1,
    lt_of_le_of_ne (hg0 _) (Ne.symm hq2.2), hq3.1, lt_of_le_of_ne (hg0 _) (Ne.symm hq3.2)⟩

/-- `cpLaw δ j` is carried by the level-`j` balls. -/
theorem ae_cpLaw_ball (δ : FailData d) (j : ℕ) :
    ∀ᵐ x ∂(cpLaw δ j), ‖x.1‖ ≤ radIn j δ.ρC ∧ ‖x.2‖ ≤ radIn j δ.ρP := by
  have hm : MeasurableSet (closedBall (0 : Pos d) ((1 - 1 / ((j : ℝ) + 2)) * δ.ρC) ×ˢ
      closedBall (0 : Pos d) ((1 - 1 / ((j : ℝ) + 2)) * δ.ρP)) :=
    measurableSet_closedBall.prod measurableSet_closedBall
  filter_upwards [ae_cond_mem hm] with x hx
  obtain ⟨h1, h2⟩ := hx
  rw [mem_closedBall, dist_zero_right] at h1 h2
  exact ⟨h1, h2⟩

/-- Fiii4-pos for `2 ≤ d` (pairs). Same conclusion as the (iii)↔(iv) interface, with the extra
premise `2 ≤ d`; distinct name, not the export. -/
theorem fiii4_pos_two_le (d : ℕ) (s : ℝ) (δ : FailData d) (hd : 2 ≤ d) :
    (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) → IsFailData d s δ →
    ∀ j : ℕ, ∀ lam : ℝ, 0 < lam → ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      ∀ᵐ Z ∂(failLaw δ s j lam n), ∀ i, b ≤ failF δ s (Z i) := by
  intro hs hδ j lam hlam
  have hsr : (0 < s ∧ s < d) ∨ s = 0 := hs.imp id And.left
  have hm : grpSize d = 2 := grpSize_two hd
  have hρC : 0 < δ.ρC := hδ.1
  have hρP : 0 < δ.ρP := hδ.2.1
  obtain ⟨K, hK, hKdom, hspec⟩ := PairCompact.pairCentral_compact d s δ hd hsr hδ
  set G : Set (Phase d) := closedBall (0 : Pos d) (radOut j δ.ρC) ×ˢ
    cthickening (radOut j δ.ρP) (closure (pairUGood δ)) with hGdef
  have hr₂ : 0 ≤ radOut j δ.ρP := by
    unfold radOut
    have : 1 / (2 * ((j : ℝ) + 2)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    exact mul_nonneg (by linarith) hρP.le
  obtain ⟨b, hb, hlow⟩ := exists_failF_lower_pair hd hδ (radOut_lt hρC) hr₂ (radOut_lt hρP)
  have hKU := isCompact_closure_pairUGood hd hδ
  have hGb : ∀ z ∈ G, b ≤ failF δ s z := by
    rintro ⟨x, v⟩ ⟨hx, hv⟩
    rw [hKU.cthickening_eq_biUnion_closedBall hr₂] at hv
    obtain ⟨u, hu, hvu⟩ := mem_iUnion₂.1 hv
    rw [mem_closedBall, dist_zero_right] at hx
    rw [mem_closedBall, dist_eq_norm] at hvu
    exact hlow x v u hx hu hvu
  have hGc : IsClosed G := isClosed_closedBall.prod isClosed_cthickening
  refine ⟨b, hb, ?_⟩
  filter_upwards [endpoint_pair_m hm hd hsr hδ hlam hK hKdom j, eventually_ge_atTop 1]
    with n hn hn1
  set N := grpSize d * n with hNdef
  have hN1 : 1 ≤ N := by rw [hNdef, hm]; omega
  set T : Set (Config d N) := {Z | ∀ i, Z i ∈ G} with hTdef
  have hT : MeasurableSet T := by
    have : T = ⋂ i, (fun Z : Config d N => Z i) ⁻¹' G := by ext Z; simp [hTdef]
    rw [this]
    exact (isClosed_iInter fun i => hGc.preimage (continuous_apply i)).measurableSet
  suffices hae : ∀ᵐ Z ∂(failLaw δ s j lam n), Z ∈ T by
    filter_upwards [hae] with Z hZ i using hGb _ (hZ i)
  have hh : 0 ≤ stepH δ.H N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hEm := measurable_exactFlowAt (N := N) hs hlam hh (left_mem_Icc.2 (by linarith))
  have hEp := measurable_exactFlowAt (N := N) hs hlam hh (right_mem_Icc.2 (by linarith))
  have hSEp : Measurable (fun Z : Config d N => fun i =>
      (srcS d (exactFlowAt (odeField s lam) (-stepH δ.H N) (stepH δ.H N) (stepH δ.H N) Z i).1,
        srcS d (exactFlowAt (odeField s lam) (-stepH δ.H N) (stepH δ.H N) (stepH δ.H N) Z i).2)) :=
    (measurable_phaseMap (N := N) (srcS d)).comp hEp
  -- the central law: both endpoint images lie in `T` almost surely
  have hπ1 : IsProbabilityMeasure (pairParamLaw δ.π δ.ϑ δ.g) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hpair, -⟩ := hδ
    obtain ⟨-, hπ0, hπ1, -, -, -, hϑ0, hϑ1, -, ε, hcap⟩ := hpair hd
    obtain ⟨-, -, -, -, hg0, -, hg1, -⟩ := hcap
    exact isProbabilityMeasure_pairParamLaw δ.π δ.ϑ δ.g hπ0 hπ1 hϑ0 hϑ1 hg0 hg1
  have hcp1 : IsProbabilityMeasure (cpLaw δ j) := isProbabilityMeasure_cpLaw hδ j
  have hint : internalLaw δ s lam N = (pairParamLaw δ.π δ.ϑ δ.g).map
      (fun q => castCfg hm.symm (pairCentral s lam N q)) := by
    simp only [internalLaw, hd, dite_true]
  have hcent : ∀ᵐ Z ∂(centralLaw (cpLaw δ j) (internalLaw δ s lam N)
      (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
      (fun X => groupOrbitOf s (lam / (grpSize d * n : ℕ)) X)),
      exactFlowAt (odeField s lam) (-stepH δ.H N) (stepH δ.H N) (-stepH δ.H N) Z ∈ T ∧
      (fun i => (srcS d (exactFlowAt (odeField s lam) (-stepH δ.H N) (stepH δ.H N) (stepH δ.H N) Z i).1,
        srcS d (exactFlowAt (odeField s lam) (-stepH δ.H N) (stepH δ.H N) (stepH δ.H N) Z i).2)) ∈ T := by
    rw [hint]
    refine ae_centralLaw_map (cpLaw δ j) (pairParamLaw δ.π δ.ϑ δ.g)
      ((measurable_castCfg hm.symm).comp_aemeasurable
        (PairI1M0.i1m d s δ hd hsr hδ lam hlam N hN1)) _
      (measurableSet_allowed_fst hsr _ _ _ _ _ _ _ _ _ n) _ (fun X => groupOrbitOf_zero s _ X) _
      ((hEm hT).inter (hSEp hT)) ?_
    have hcoord : ∀ᵐ ω ∂(Measure.pi fun _ : Fin n => (cpLaw δ j).prod (pairParamLaw δ.π δ.ϑ δ.g)),
        ∀ i, (‖(ω i).1.1‖ ≤ radIn j δ.ρC ∧ ‖(ω i).1.2‖ ≤ radIn j δ.ρP) ∧
          ((0 < (ω i).2.1 ∧ 0 < δ.π (ω i).2.1 ∧ ‖(ω i).2.2.1‖ = 1 ∧ 0 < δ.g (ω i).2.2.1 ∧
            ‖srcS d (ω i).2.2.2.1‖ = 1 ∧ 0 < δ.g (srcS d (ω i).2.2.2.1)) ∧
          ∃ k ∈ K, k.1 = (ω i).2.1 ∧ pairNMinus s k = (ω i).2.2.1 ∧
            pairNPlus s k = (ω i).2.2.2.1 ∧ k.2.2.2.2 = (ω i).2.2.2.2 ∧
            ∃ w, IsPairOrbit s lam N k w ∧ w 0 = pairCentral s lam N (ω i).2) := by
      rw [ae_all_iff]
      intro i
      have hf : ∀ᵐ x ∂((cpLaw δ j).prod (pairParamLaw δ.π δ.ϑ δ.g)),
          (‖x.1.1‖ ≤ radIn j δ.ρC ∧ ‖x.1.2‖ ≤ radIn j δ.ρP) ∧
          ((0 < x.2.1 ∧ 0 < δ.π x.2.1 ∧ ‖x.2.2.1‖ = 1 ∧ 0 < δ.g x.2.2.1 ∧
            ‖srcS d x.2.2.2.1‖ = 1 ∧ 0 < δ.g (srcS d x.2.2.2.1)) ∧
          ∃ k ∈ K, k.1 = x.2.1 ∧ pairNMinus s k = x.2.2.1 ∧
            pairNPlus s k = x.2.2.2.1 ∧ k.2.2.2.2 = x.2.2.2.2 ∧
            ∃ w, IsPairOrbit s lam N k w ∧ w 0 = pairCentral s lam N x.2) := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_cpLaw_ball δ j),
          Measure.quasiMeasurePreserving_snd.ae (ae_pairParamLaw_good hd hδ),
          Measure.quasiMeasurePreserving_snd.ae (hspec lam hlam N hN1)] with x h1 h2 h3
        exact ⟨h1, h2, h3⟩
      exact (Measure.tendsto_eval_ae_ae
        (μ := fun _ : Fin n => (cpLaw δ j).prod (pairParamLaw δ.π δ.ϑ δ.g)) (i := i)).eventually hf
    filter_upwards [hcoord] with ω hω hall
    have hgood : ∀ i, ∃ k ∈ K, k.1 • pairNMinus s k ∈ pairUGood δ ∧
        k.1 • srcS d (pairNPlus s k) ∈ pairUGood δ ∧
        ∃ w, IsPairOrbit s lam (grpSize d * n) k w ∧ w 0 = pairCentral s lam N (ω i).2 := by
      intro i
      obtain ⟨-, ⟨hq1, hπq, hn1, hgn1, hn2, hgn2⟩, k, hk, hk1, hk2, hk3, -, hw⟩ := hω i
      refine ⟨k, hk, ?_, ?_, hw⟩
      · rw [hk1, hk2]; exact ⟨_, _, hq1, hπq, hn1, hgn1, Or.inl rfl⟩
      · rw [hk1, hk3]; exact ⟨_, _, hq1, hπq, hn2, hgn2, Or.inl rfl⟩
    have := hn (fun i => (ω i).1.1) (fun i => (ω i).1.2) (fun i => pairCentral s lam N (ω i).2)
      hall (fun i => (hω i).1) hgood
    exact ⟨fun jj => (this jj).1, fun jj => (this jj).2⟩
  -- the endpoint mixture, then the label average
  have hmixae : ∀ᵐ Z ∂(failMix δ s j lam n), Z ∈ T := by
    unfold failMix mixLaw
    refine Measure.ae_smul_measure ?_ _
    rw [ae_add_measure_iff]
    exact ⟨(ae_map_iff hEm.aemeasurable hT).2 (hcent.mono fun Z hZ => hZ.1),
      (ae_map_iff hSEp.aemeasurable hT).2 (hcent.mono fun Z hZ => hZ.2)⟩
  have hmix : failMix δ s j lam n Tᶜ = 0 := ae_iff.1 hmixae
  rw [ae_iff, failLaw_eq_symmLaw_failMix]
  change symmLaw (failMix δ s j lam n) Tᶜ = 0
  rw [symmLaw_apply _ hT.compl]
  have hperm : ∀ σ : Equiv.Perm (Fin N), (fun Z : Config d N => Z ∘ σ) ⁻¹' Tᶜ = Tᶜ := by
    intro σ
    ext Z
    simp only [mem_preimage, mem_compl_iff, hTdef, mem_ofPred_eq, Function.comp_apply]
    constructor
    · intro h hZ; exact h fun i => hZ (σ i)
    · intro h hZ; exact h fun i => by simpa using hZ (σ.symm i)
  simp only [hperm, hmix, Finset.sum_const_zero, mul_zero]

end KineticRiesz.Impl.LaneC.FailIII
