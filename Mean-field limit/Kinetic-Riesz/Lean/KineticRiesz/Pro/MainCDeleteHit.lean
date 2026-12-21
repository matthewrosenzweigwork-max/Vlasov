module
public import KineticRiesz.Pro.MainCDeleteCount
public import KineticRiesz.Impl.LaneC.PropGradientInterPair2

/-! Reduction of the weighted difference to one- and two-shared pair estimates. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneM.Grad KineticRiesz.Impl.LaneB.Vacuum

variable {d N : ℕ}

def orderedField (V : Config d N → Fin N → Fin N → ℝ)
    (A : Finset (Fin N)) (Z : Config d N) :=
  ∑ i ∈ A, ∑ j ∈ A.filter (fun j => j ≠ i), V Z i j

lemma orderedField_meas {V : Config d N → Fin N → Fin N → ℝ}
    (hm : ∀ i j, Measurable (fun Z => V Z i j)) (A : Finset (Fin N)) :
    Measurable (orderedField V A) := by
  exact Finset.measurable_fun_sum _ (fun i _ => Finset.measurable_fun_sum _ (fun j _ => hm i j))

theorem weighted_difference (P : Measure (Config d N)) (p : Tag N)
    {w : Config d N → ℝ≥0∞} (hw : Measurable w) (V : Config d N → Fin N → Fin N → ℝ)
    (hm : ∀ i j, Measurable (fun Z => V Z i j)) {B₁ B₂ : ℝ≥0∞}
    (h₁ : ∀ q ∈ contacts p, q ≠ p → q ≠ p.swap →
      (∫⁻ Z, w Z * ‖V Z q.1 q.2‖ₑ ∂P) ≤ B₁)
    (h₂ : ∀ q ∈ contacts p, (q = p ∨ q = p.swap) →
      (∫⁻ Z, w Z * ‖V Z q.1 q.2‖ₑ ∂P) ≤ B₂) :
    ∫⁻ Z, w Z * ‖orderedField V Finset.univ Z - orderedField V (afterTag p) Z‖ₑ ∂P ≤
      4*(N:ℝ≥0∞)*B₁+2*B₂ := by
  refine le_trans ?_ (sum_contact_le p (fun q => ∫⁻ Z, w Z * ‖V Z q.1 q.2‖ₑ ∂P)
    (contacts p) (fun _ hq => (contacts_spec hq).2) h₁ h₂)
  rw [← lintegral_finsetSum _ (fun (q : Tag N) _ => show Measurable (fun Z => w Z * ‖V Z q.1 q.2‖ₑ) from hw.mul (hm q.1 q.2).enorm)]
  refine lintegral_mono fun Z => ?_
  rw [orderedField,orderedField,ordered_delete p,← Finset.mul_sum]
  exact mul_le_mul_right (enorm_sum_le _ _) _

section generic
variable {t : ℝ}
variable {X : Type*} [MeasurableSpace X] {P : Measure X} [SFinite P]

def hitMoment (P : Measure X) (σ : X → ℝ) (U V : X → ℝ≥0∞) :=
  ∫⁻ x, ENNReal.ofReal (σ x ^ 2) * (U x * V x) ∂P

lemma tag_mul_le {σ τ : X → ℝ} (hσ : Measurable σ)
    {U V : X → ℝ≥0∞} (hU : Measurable U) (hV : Measurable V)
    {B : ℝ≥0∞} (h₁ : hitMoment P σ U V ≤ B) (h₂ : hitMoment P τ V U ≤ B) :
    ∫⁻ x, ENNReal.ofReal (σ x) * U x * (ENNReal.ofReal (τ x) * V x) ∂P ≤ 2*B := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add h₁ h₂)
  unfold hitMoment
  rw [← lintegral_add_left (show Measurable (fun x => ENNReal.ofReal (σ x ^ 2) * (U x * V x)) from
    (hσ.pow_const 2).ennreal_ofReal.mul (hU.mul hV))]
  refine lintegral_mono fun x => ?_
  rw [mul_comm (V x) (U x), ← add_mul,mul_mul_mul_comm]
  refine mul_le_mul_left ?_ _
  have hsq (a : ℝ) : ENNReal.ofReal a ^ 2 ≤ ENNReal.ofReal (a^2) := by
    rcases le_total 0 a with h|h
    · exact (ENNReal.ofReal_pow h _).symm.le
    · rw [ENNReal.ofReal_of_nonpos h,zero_pow (by norm_num)]; exact bot_le
  rcases le_total (ENNReal.ofReal (σ x)) (ENNReal.ofReal (τ x)) with h|h
  · refine le_add_left ?_
    exact (mul_le_mul_left h _).trans (by rw [← sq];exact hsq _)
  · refine le_add_right ?_
    exact (mul_le_mul_right h _).trans (by rw [← sq];exact hsq _)

lemma integrated_hit {σ τ : X → ℝ} (hσ : Measurable σ) (hτ : Measurable τ)
    {U : X → ℝ≥0∞} {V : X → ℝ → ℝ≥0∞}
    (hU : Measurable U) (hV : Measurable (Function.uncurry V))
    {W : Set ℝ} (hW : MeasurableSet W) {F : ℝ → ℝ≥0∞}
    (h₁ : ∀ u ∈ W, u ≠ t → hitMoment P σ U (fun x => V x u) ≤ F u)
    (h₂ : ∀ u ∈ W, u ≠ t → hitMoment P τ (fun x => V x u) U ≤ F u) :
    ∫⁻ x, (ENNReal.ofReal (σ x) * U x) *
      (∫⁻ u in W, ENNReal.ofReal (τ x) * V x u) ∂P ≤ 2 * ∫⁻ u in W, F u := by
  let G := fun p : X × ℝ => (ENNReal.ofReal (σ p.1) * U p.1) *
    (ENNReal.ofReal (τ p.1) * V p.1 p.2)
  have hG : Measurable G :=
    ((hσ.ennreal_ofReal.mul hU).comp measurable_fst).mul
      ((hτ.ennreal_ofReal.comp measurable_fst).mul hV)
  have he (x) : (ENNReal.ofReal (σ x)*U x) * (∫⁻ u in W, ENNReal.ofReal (τ x)*V x u) =
      ∫⁻ u in W, G (x,u) := by
    exact (lintegral_const_mul _ (show Measurable (fun u => ENNReal.ofReal (τ x)*V x u) from
      measurable_const.mul (hV.comp (measurable_const.prodMk measurable_id)))).symm
  simp_rw [he]
  rw [← lintegral_prod _ hG.aemeasurable,lintegral_prod_symm _ hG.aemeasurable,
    ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono_ae ?_
  have ht : ∀ᵐ u : ℝ, u ≠ t := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem hW,ae_restrict_of_ae ht] with u hu hne
  exact tag_mul_le hσ hU (hV.comp (measurable_id.prodMk measurable_const)) (h₁ u hu hne) (h₂ u hu hne)

end generic
variable {r t : ℝ}
open KineticRiesz.Impl.LaneC.ShiftsAux
variable {P : Measure (Config d N)} [SFinite P]
    {σ : Tag N → Config d N → ℝ}
    {I : Tag N → ℝ → Config d N → ℝ≥0∞} {u₀ : ℝ}
    {A B : ℝ} {D : ℝ≥0∞}

structure ContactEstimate (P : Measure (Config d N)) (σ : Tag N → Config d N → ℝ)
    (I : Tag N → ℝ → Config d N → ℝ≥0∞) (d₀ : ℕ) (u₀ t A B r : ℝ) (D : ℝ≥0∞) : Prop where
  score : ∀ p, Measurable (σ p)
  live : ∀ p, ∃ G : Config d N → ℝ → ℝ≥0∞, Measurable (Function.uncurry G) ∧
    ∀ u ∈ Icc u₀ t, ∀ Z, G Z u = I p u Z
  one : ∀ p q, p.1 ≠ p.2 → q.1 ≠ q.2 → ¬ Disjoint (pairSet p) (pairSet q) →
    q ≠ p → q ≠ p.swap → ∀ v ∈ Icc u₀ t, ∀ v' ∈ Icc u₀ t,
    hitMoment P (σ p) (I p v) (I q v') ≤ ENNReal.ofReal (A*r^(2*d₀)) + D
  two : ∀ p q, p.1 ≠ p.2 → q.1 ≠ q.2 → q = p ∨ q = p.swap →
    ∀ v ∈ Icc u₀ t, ∀ v' ∈ Icc u₀ t, v ≠ v' →
    hitMoment P (σ p) (I p v) (I q v') ≤
      ENNReal.ofReal (min (B*r^d₀) (B*r^d₀*r^d₀ / |v'-v|^d₀)) + D

lemma pair_integrated (h : ContactEstimate P σ I d u₀ t A B r D)
    (ht : u₀ ≤ t) (p q : Tag N) {F : ℝ → ℝ≥0∞}
    (h₁ : ∀ u ∈ Icc u₀ t, u ≠ t → hitMoment P (σ p) (I p t) (I q u) ≤ F u)
    (h₂ : ∀ u ∈ Icc u₀ t, u ≠ t → hitMoment P (σ q) (I q u) (I p t) ≤ F u) :
    ∫⁻ Z, (ENNReal.ofReal (σ p Z)*I p t Z) *
      (∫⁻ u in Ioc u₀ t, ENNReal.ofReal (σ q Z)*I q u Z) ∂P ≤ 2 * ∫⁻ u in Ioc u₀ t, F u := by
  obtain ⟨G,hG,hGe⟩ := h.live q
  obtain ⟨H,hH,hHe⟩ := h.live p
  have hm : Measurable (I p t) := by
    rw [← funext (hHe t (right_mem_Icc.mpr ht))]
    exact hH.comp (measurable_id.prodMk measurable_const)
  have he (u) (hu : u ∈ Ioc u₀ t) := funext (hGe u (Ioc_subset_Icc_self hu))
  refine le_trans ?_ (integrated_hit (P := P) (t := t) (F := F) (h.score p) (h.score q) hm hG
    measurableSet_Ioc (fun u hu hne => ?_) (fun u hu hne => ?_))
  · refine lintegral_mono fun Z => mul_le_mul_right ?_ _
    exact le_of_eq (setLIntegral_congr_fun measurableSet_Ioc fun u hu => by
      rw [hGe u (Ioc_subset_Icc_self hu)])
  · rw [he u hu]; exact h₁ u (Ioc_subset_Icc_self hu) hne
  · rw [he u hu]; exact h₂ u (Ioc_subset_Icc_self hu) hne

def singleCost (d : ℕ) (A r h : ℝ) (D : ℝ≥0∞) :=
  2 * ((ENNReal.ofReal (A*r^(2*d)) + D)*ENNReal.ofReal h)

def doubleCost (d : ℕ) (B r h : ℝ) (D : ℝ≥0∞) :=
  2 * (ENNReal.ofReal (B*r^d*(2*Real.pi*r)) + D*ENNReal.ofReal h)

lemma integrated_single (h : ContactEstimate P σ I d u₀ t A B r D)
    (ht : u₀ ≤ t) (p q : Tag N) (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2)
    (hc : ¬ Disjoint (pairSet p) (pairSet q)) (he : q ≠ p) (he' : q ≠ p.swap) :
    ∫⁻ Z, (ENNReal.ofReal (σ p Z)*I p t Z) *
      (∫⁻ u in Ioc u₀ t, ENNReal.ofReal (σ q Z)*I q u Z) ∂P ≤ singleCost d A r (t-u₀) D := by
  have ht' := right_mem_Icc.mpr ht
  have he'' : p ≠ q.swap := fun ha => he' (by rw [ha,Prod.swap_swap])
  refine le_trans (pair_integrated h ht p q (F := fun _ => ENNReal.ofReal (A*r^(2*d))+D)
    (fun u hu _ => h.one p q hp hq hc he he' _ ht' _ hu)
    (fun u hu _ => h.one q p hq hp (fun h => hc h.symm) he.symm he'' _ hu _ ht')) ?_
  rw [setLIntegral_const,Real.volume_Ioc,singleCost]

lemma integrated_double (h : ContactEstimate P σ I d u₀ t A B r D)
    (ht : u₀ ≤ t) (p q : Tag N) (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2)
    (he : q = p ∨ q = p.swap) (hd : 2 ≤ d) (hr : 0 < r) (hB : 0 ≤ B) :
    ∫⁻ Z, (ENNReal.ofReal (σ p Z)*I p t Z) *
      (∫⁻ u in Ioc u₀ t, ENNReal.ofReal (σ q Z)*I q u Z) ∂P ≤ doubleCost d B r (t-u₀) D := by
  have ht' := right_mem_Icc.mpr ht
  have he' : p = q ∨ p = q.swap := by rcases he with rfl|rfl <;> simp
  let F := fun u => ENNReal.ofReal (min (B*r^d) (B*r^d*r^d / |u-t|^d)) + D
  refine le_trans (pair_integrated h ht p q (F := F)
    (fun u hu hu' => h.two p q hp hq he _ ht' _ hu hu'.symm)
    (fun u hu hu' => by
      unfold F;rw [abs_sub_comm]; exact h.two q p hq hp he' _ hu _ ht' hu')) ?_
  unfold F doubleCost
  rw [lintegral_add_right _ measurable_const,setLIntegral_const,Real.volume_Ioc]
  exact mul_le_mul_right (add_le_add ((setLIntegral_le_lintegral _ _).trans
    (lintegral_time_kernel_le hd (by positivity) hr t)) le_rfl) _

end KineticRiesz.Pro.MainC
