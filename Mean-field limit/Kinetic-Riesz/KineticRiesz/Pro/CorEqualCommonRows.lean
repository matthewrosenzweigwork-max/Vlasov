module
public import KineticRiesz.Pro.CorEqualGridEnergy
public import KineticRiesz.Pro.ThMainGridRow
public import KineticRiesz.Pro.ThMainIIDRows
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.EqualGrid
open MeasureTheory Set Filter Topology Metric InformationTheory
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Pro.Class
open KineticRiesz.Pro.ThMain KineticRiesz.Impl.LaneG.Failure KineticRiesz.LaneG
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassPathMeas
variable {d q k : ℕ} {hq : 2*q ≤ d} {s T : ℝ} {f : Phase d → ℝ}
variable {Φ : ℝ → Phase d → Phase d} {I : ℕ → ℕ}


variable {β θ A R : ℝ} {Ξ : (n : ℕ) → Measure (DataSp d q n (side β n q))}
theorem admissible_common (hd : 1 ≤ d) (hq0 : 0 < q) (hp : ∀ N, IsProbabilityMeasure (Ξ N))
    {b : ℕ → ℝ} (hraw : ∀ᶠ N in atTop, rawQ f (1-b N) (arrayLaw hq (count β q N) (Ξ N)))
    (hnoise : ∀ᶠ N in atTop, ∀ᵐ ξ ∂Ξ N, NoiseOK θ ξ.2.1 ξ.2.2) :
    ∃ Ξ', AdmData hq θ id (fun n => side β n q) Ξ' ∧ ∀ᶠ N in atTop, Ξ' N = Ξ N := by
  classical
  choose x hx using fun N => dummy hd hq (side β N q)
  let Ξ' (N) := if rawQ f (1-b N) (arrayLaw hq (count β q N) (Ξ N)) then Ξ N else Measure.dirac (x N)
  have he : ∀ᶠ N in atTop, Ξ' N = Ξ N := hraw.mono fun N h => ite_eq_left h
  refine ⟨Ξ',⟨?_,?_,?_, fun h => False.elim (hq0.ne' h)⟩,he⟩
  · intro N
    unfold Ξ'
    split <;> infer_instance
  · intro N
    unfold Ξ'
    split
    · rename_i h
      exact raw_inj hd h
    · have hm : MeasurableSet {ξ : DataSp d q N (side β N q) |
          Function.Injective (fun a => (arrayMap hq ξ a).1)} := by
        simp only [Function.Injective,Set.ofPred_forall]
        refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
        by_cases hab : a = b
        · simp [hab]
        · simp only [hab,imp_false]
          exact (measurableSet_eq_fun (array_vertex_meas hq a).fst (array_vertex_meas hq b).fst).compl
      exact (ae_dirac_iff hm).mpr (hx N)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [he,hnoise] with N heN hn
    rw [heN]
    exact (ae_iff.mp hn).symm


def CommonRow (s : ℝ) (u : Phase d → ℝ) (T : ℝ)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsRieszCharSol s u T Φ)
    (Q : (n : ℕ) → Config d (I n) → ℝ) : Prop :=
  (∀ n, niceQ (Q n)) ∧ InitAlong I u (fun n => configMeas (Q n)) ∧
  Tendsto (fun n => error s (vlasovEnergy s u) (configMeas (Q n))) atTop (𝓝 0) ∧
  Tendsto (fun n => risk s (charPathOf hΦ.flow_continuous) (configMeas (Q n))) atTop (𝓝 0) ∧
  Tracking I (fun _ => odeField s 1) T (fun n => configMeas (Q n)) (fun t => Φ t)

def CommonRows (s : ℝ) (q : ℕ) (hq : 2*q ≤ d) (I : ℕ → ℕ) : Prop :=
  ∀ u : Phase d → ℝ, BumpForm q hq u → ∀ T : ℝ, 0 < T → ENNReal.ofReal T < rieszTMax s u →
    ∃ (Φ : ℝ → Phase d → Phase d) (hΦ : IsRieszCharSol s u T Φ), ∃ Q, CommonRow (I:=I) s u T hΦ Q

theorem ordinary_row_from_full {c : ℝ} {h : Phase d → ℝ}
    (hd : 2 ≤ d) (hs : 0 < s) (hsd : s < (d:ℝ)-1)
    (hq0 : 0 < q) (hp : 2 ≤ d-q) (horb : orbitExcess d q s < 1/4) (hβ : 0 < β)
    (hrate : β*max (s-q) 0 < 1) (hA : 2 / (((d-q:ℕ):ℝ)-1) < A) (hAβ : A < β)
    (hR : 0 < R) (hRθ : R < θ) (hθ : θ < 1)
    (h2 : d-q = 2 → (1+A*orbitExcess d q s)/2 < R)
    (h3 : 3 ≤ d-q → (1+orbitExcess d q s)/((d-q:ℕ):ℝ) < R)
    (hbump : BumpWith q hq c h f) (hT : 0 < T) (hmax : ENNReal.ofReal T < rieszTMax s f)
    (hΦ : IsRieszCharSol s f T Φ) :
    ∃ Q, CommonRow (I:=count β q) s f T hΦ Q := by
  obtain ⟨κ,hκ,hpaths⟩ :=
    exact_equal_paths_tracking hd hs.le hsd hp horb hq0 hβ hrate hA hAβ hR hRθ h2 h3 hbump hT hmax Φ hΦ
  obtain ⟨Ξ,b,hb,hb1,ht,hpΞ,hraw,hi,ho,hrep,hnoise⟩ := common_prepared hbump hβ.le (hR.trans hRθ) hθ
  have hbum : BumpForm q hq f := ⟨c,h,hbump⟩
  have hrot := bump_isRotationAdmissible hbump s
  obtain ⟨hf,hfs,hfc⟩ := bump_props hbum
  let I := count β q
  have hI : Tendsto I atTop atTop := count_tendsto
  obtain ⟨Q,w,hQ,hiQ,hw,hr,hdom⟩ := correct_common hrot hfs hfc hb hb1 ht hraw hi
  obtain ⟨δ,hδ,hradius⟩ := radius_data (nG := id) (side := fun n => side β n q) hbum hrep
  obtain ⟨Ξ',ha,he⟩ := admissible_common (hq:=hq) (by omega) hq0 hpΞ hraw hnoise
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlike : LikeCond f κ id (fun n => side β n q) Ξ' :=
    likelihood ha.1 hn (by filter_upwards [he,hrep] with N heN hN; rwa [heN]) hκ
  have htrack := (hpaths Ξ' ha hlike).1
  have ht' : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto
      (fun n => arrayLaw hq (I n) (Ξ n) {Z | ε ≤ avgPath s T Φ Z}) atTop (𝓝 0) := by
    intro ε hε
    refine (htrack ε hε).congr' ?_
    filter_upwards [he] with n hn
    rw [hn]
    rfl
  let P := fun n => configMeas (Q n)
  have hprob n := (hQ n).2.1
  have hsym n := (hQ n).2.2.1
  have hnc (n : ℕ) : ∀ᵐ Z ∂P n, NoCollision Z := by
    rw [ae_iff]
    exact withDensity_absolutelyContinuous _ _ (volume_collision (by omega : 1 ≤ d))
  have herror := energy_of_small_along hI hd hs hsd hf hfs.continuous hfc hiQ hsym hnc
    (grid_small_common hd hs hsd hq0 hrot hβ.le hrate (hR.trans hRθ) hδ hpΞ
      (hnoise.and hradius |>.mono fun _ h => h.1.and h.2)
      hf hfs.continuous hfc (by norm_num : (4:ℝ≥0∞) ≠ ⊤) ho hb ht hr ENNReal.one_ne_top hdom)
  have hbad : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n => P n {Z | ε ≤ avgPath s T Φ Z}) atTop (𝓝 0) := by
    intro ε hε
    have h := (ht' ε hε).add (ENNReal.tendsto_ofReal ht)
    simp only [ENNReal.ofReal_zero,add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hdom] with n hn
    refine le_trans (hn _) ?_
    rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,one_mul,smul_eq_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_right zero_le prob_le_one)
  exact ⟨Q,hQ,hiQ,herror,risk_of_tracking_prob_along (hI:=hI) hs.le (char_meas hΦ.flow_continuous) P hbad,
    tracking_upgrade_along hI hd hs.le hsd hf hfs.continuous hfc hT hΦ hiQ hsym hnc herror hbad
      (bump_energy hd hs hsd hbum hT hΦ)⟩

theorem along_from_all (hI : Tendsto I atTop atTop) {u : Phase d → ℝ} {T : ℝ}
    {Φ : ℝ → Phase d → Phase d} {hΦ : IsRieszCharSol s u T Φ} {Q : (n : ℕ) → Config d n → ℝ}
    (hr : row s q u T hΦ Q) : CommonRow (I:=I) s u T hΦ (fun n => Q (I n)) := by
  refine ⟨fun n => hr.1 (I n),⟨?_,?_⟩,hr.2.2.1.comp hI,hr.2.2.2.1.comp hI,hr.2.2.2.2.1.comp hI⟩
  · intro n hn
    have hfinite (M : ℕ) (hM : 1 ≤ M) :
        margLE 1 hM (configMeas (Q M)) = prodLaw u 1 := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hM
      rw [KineticRiesz.Impl.LaneG.Failure.margLE_add_eq_marg]
      exact hr.2.1.1 m
    exact hfinite (I n) hn
  · intro k hk ε hε
    filter_upwards [hI.eventually (ENNReal.tendsto_nhds_zero.1
      (KLerr_limit hr.2.1 hk) ε hε)] with n hn
    intro hkn
    exact (le_iSup _ hkn).trans hn

theorem rows_common (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ)-1)
    (hq0 : 0 < q) (hp : 2 ≤ d-q) (horb : orbitExcess d q s < 1/4) (hβ : 0 < β)
    (hrate : β*max (s-q) 0 < 1) (hA : 2 / (((d-q:ℕ):ℝ)-1) < A) (hAβ : A < β)
    (hR : 0 < R) (hRθ : R < θ) (hθ : θ < 1)
    (h2 : d-q = 2 → (1+A*orbitExcess d q s)/2 < R)
    (h3 : 3 ≤ d-q → (1+orbitExcess d q s)/((d-q:ℕ):ℝ) < R) :
    CommonRows s q hq (count β q) := by
  intro f hf T hT hmax
  rcases hs0.eq_or_lt with hzero|hpos
  · have hdim : (3:ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
    obtain ⟨Φ,hΦ,Q,hQ⟩ := rows_subcritical hd hs0 hs (by linarith) f hf T hT hmax
    exact ⟨Φ,hΦ,_,along_from_all count_tendsto hQ⟩
  · obtain ⟨c,h,hb⟩ := hf
    obtain ⟨Φ,hΦ⟩ := Impl.LaneE.TMax.exists_of_lt_rieszTMax hmax
    obtain ⟨Q,hQ⟩ := ordinary_row_from_full hd hpos hs hq0 hp horb hβ hrate hA hAβ
      hR hRθ hθ h2 h3 hb hT hmax hΦ
    exact ⟨Φ,hΦ,Q,hQ⟩

end KineticRiesz.Pro.EqualGrid
