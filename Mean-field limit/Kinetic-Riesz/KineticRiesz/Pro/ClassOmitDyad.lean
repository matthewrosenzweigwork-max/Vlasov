module
public import KineticRiesz.Pro.ClassHeight
public import KineticRiesz.Pro.ClassDyadicSum
public import KineticRiesz.Impl.LaneP.LemEst.LE10f
public import KineticRiesz.Frozen.LaneF.IsDyadicPartition
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassStab
variable {d n q N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}

open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneA.ThClass
variable {T Tst s c₀ b r L : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} {Q : ℝ → Config d n → ℝ}

open KineticRiesz.Impl.LaneP.LemEst KineticRiesz.Impl.LaneA
variable {φ φf χ : ℝ → ℝ} {bst t H : ℝ}

theorem omit_grid_pos (hq : 2*q ≤ d) (hp : 2 ≤ d - q)
    {Rr M V : ℝ} (hR : 0 ≤ Rr) (hM : 0 ≤ M)
    {f : Phase d → ℝ} (hf : Measurable f) (hfm : ∀ z, f z ≤ M)
    (hfR : ∀ z, f z ≠ 0 → ‖z.2‖ ≤ V)
    {x : Pos d} (hx : ∀ j, planeRadius q hq j x ≤ Rr) :
    ∀ᵐ z ∂densMeas f, 0 < gridDist q hq x z.1 := by
  have hS : MeasurableSet {z : Phase d | gridDist q hq x z.1 ≤ 0} :=
    measurableSet_le (((continuous_gridDist q hq).comp (Continuous.prodMk_right x)).comp
      (continuous_fst : Continuous (Prod.fst : Pos d × Pos d → Pos d))).measurable measurable_const
  have hh := lintegral_norm_densMeas_le (E := ℝ) q hq x hR hx le_rfl zero_le_one zero_le_one
    hM hf hfm hfR (fun z => if gridDist q hq x z.1 ≤ 0 then 1 else 0)
    (fun z _ => by split_ifs <;> simp)
  rw [ae_iff]
  simp only [not_lt]
  rw [← lintegral_indicator_one hS]
  refine le_bot_iff.mp (le_trans (le_of_eq (lintegral_congr ?_)) (le_trans hh ?_))
  · intro z
    by_cases hz : gridDist q hq x z.1 ≤ 0 <;> simp [hz]
  · simp [zero_pow (show d-q ≠ 0 by omega)]

theorem omit_sum_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} (hs : ∀ r, φ r ≠ 0 → r ∈ Icc (1/2:ℝ) 2) (hb : 0 < bst)
    {D : ℝ} (hD : 0 < D) {u : ℝ} (hu : u + ∑' k : ℕ, φ (D / (bst/2^k)) = 1)
    (S : Finset ℕ) (y : E) :
    ENNReal.ofReal ‖y - u • y - ∑ k ∈ S, φ (D / (bst/2^k)) • y‖ ≤
      ∑' k : ℕ, if k ∈ S then 0 else ENNReal.ofReal ‖φ (D/(bst/2^k)) • y‖ := by
  let g := fun k : ℕ => φ (D / (bst / 2^k))
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (2*bst/D) (one_lt_two : (1:ℝ) < 2)
  let V := Finset.range K ∪ S
  have hv (k) (hk : k ∉ V) : g k = 0 := by
    by_contra h
    have h1 := (hs _ h).2
    have h2 : K ≤ k := Nat.le_of_not_gt fun h => hk (Finset.mem_union_left _ (Finset.mem_range.mpr h))
    have h3 := hK.trans_le (pow_le_pow_right₀ (one_le_two : (1:ℝ) ≤ 2) h2)
    rw [div_le_iff₀ (by positivity : 0 < bst/2^k)] at h1
    rw [div_lt_iff₀ hD] at h3
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at h1
    linarith
  have hsub : S ⊆ V := Finset.subset_union_right
  have he : y - u • y - ∑ k ∈ S, g k • y = ∑ k ∈ V \ S, g k • y := by
    rw [← Finset.sum_smul,← Finset.sum_smul,Finset.sum_sdiff_eq_sub hsub]
    change u + ∑' k, g k = 1 at hu
    rw [tsum_eq_sum hv] at hu
    rw [show ∑ k ∈ V, g k = 1-u by linarith,sub_smul,sub_smul,one_smul]
  change ENNReal.ofReal ‖y - u • y - ∑ k ∈ S, g k • y‖ ≤ _
  rw [he]
  refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  refine le_trans ?_ (ENNReal.sum_le_tsum (V \ S))
  exact Finset.sum_le_sum fun k hk => by rw [ite_eq_right (Finset.mem_sdiff.mp hk).2]

theorem omit_lintegral {p a : ℝ} (hb : 0 < bst) (ha : 0 < a) (hp : a < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : Type} [MeasurableSpace X] (μ : Measure X)
      (F : ℕ → X → ℝ≥0∞) (M r : ℝ) (S : Finset ℕ),
      0 ≤ M → 0 < r → (∀ k, k ∉ S → bst / 2^k ≤ r) →
      (∀ k, Measurable (F k)) →
      (∀ k, ∫⁻ x, F k x ∂μ ≤ ENNReal.ofReal (M * (bst / 2^k)^p)) →
      ∫⁻ x, ∑' k : ℕ, (if k ∈ S then 0 else F k x) ∂μ ≤ ENNReal.ofReal (M * C * r^a) := by
  obtain ⟨C,hC,hs⟩ := dyad_mass hb (sub_pos.mpr hp)
  refine ⟨C,hC.le,?_⟩
  intro X _ μ F M r S hM hr hS hm hf
  have hm' (k : ℕ) : AEMeasurable (fun x => if k ∈ S then (0:ℝ≥0∞) else F k x) μ := by
    by_cases hk : k ∈ S
    · simp only [hk, ↓reduceIte]; exact aemeasurable_const
    · simp only [hk, ↓reduceIte]; exact (hm k).aemeasurable
  rw [lintegral_tsum hm']
  refine ENNReal.tsum_le_of_sum_range_le fun m => ?_
  have hbound := ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hs (Finset.range m)) hM)
      (by positivity : 0 ≤ r^a))
  rw [Finset.mul_sum,Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)] at hbound
  refine (Finset.sum_le_sum ?_).trans hbound
  intro k _
  by_cases hk : k ∈ S
  · simp [hk]
  simp only [hk,↓reduceIte]
  refine (hf k).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hM
  rw [Real.rpow_sub (by positivity : 0 < bst / 2^k)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (hS k hk) ha.le) (by positivity))
  rw [div_mul_cancel₀ _ (by positivity : (bst / 2^k)^a ≠ 0)]

theorem omit_raw (hq : 2*q ≤ d) (hs0 : 0 ≤ s) (hp : 2 ≤ d - q)
    {K : Set (Pos d)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) {R M : ℝ}
    (hM : 0 ≤ M) (hbst : 0 < bst) (hbst' : bst ≤ 1/2)
    (hφ : Continuous φ) (hφs : ∀ r, φ r ≠ 0 → r ∈ Icc (1/2:ℝ) 2)
    {a : ℝ} (ha : 0 < a) (ha' : a < ((d-q:ℕ):ℝ) - (((d-q:ℕ):ℝ)/2 + orbitExcess d q s)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : Phase d → ℝ}, Measurable f → (∀ z, f z ≤ M) →
      (∀ z, f z ≠ 0 → z.1 ∈ K ∧ (∀ j, δ ≤ planeRadius q hq j z.1) ∧ ‖z.2‖ ≤ R) →
      ∀ x ∈ K, (∀ j, δ ≤ planeRadius q hq j x) →
      ∀ (ψ : ℝ → ℝ) (S : Finset ℕ) (r : ℝ), 0 < r →
      ∀ (U : Finset ℕ), Disjoint U S → (∀ k, k ∉ U ∪ S → bst/2^k ≤ r) →
      (∀ z, 0 < z → ψ z + ∑' k : ℕ, φ (z/(bst/2^k)) = 1 + ∑ k ∈ U, φ (z/(bst/2^k))) →
      ∫⁻ y, ENNReal.ofReal ‖angAvgForce s q hq x y.1 - dyadicPiece s q hq ψ 1 x y.1 -
        ∑ k ∈ S, dyadicPiece s q hq φ (bst/2^k) x y.1‖ ∂densMeas f ≤ ENNReal.ofReal (C * r^a) := by
  obtain ⟨C0,hC0,hJ⟩ := dyadicPiece_bound d q s hs0 hq hp K hK δ hδ hφ hφs
  obtain ⟨Rr,hRr,hRr'⟩ := exists_radius_bound q hq hK
  let p := ((d-q:ℕ):ℝ)
  let e := p/2 + orbitExcess d q s
  let VB := (volume (Metric.closedBall (0 : Pos d) R)).toReal
  let Kc := (4 * Real.pi * (Rr + 1)) ^ q * 2 ^ (d - 2 * q)
  let C := C0 * Kc * 2 ^ (d - q) * VB * M
  have hC : 0 ≤ C := by unfold C Kc VB; positivity
  obtain ⟨B,hB,hbi⟩ := omit_lintegral hbst ha ha'
  refine ⟨C * B,by positivity,?_⟩
  intro f hf hfM hfS x hx hrx ψ S r hr U hdis hS hψ
  let F (k : ℕ) (y : Phase d) := ENNReal.ofReal ‖dyadicPiece s q hq φ (bst/2^k) x y.1‖
  have hm (k) : Measurable (F k) :=
    ((measurable_dyadicPiece s q hq hφ _).comp
      (measurable_const.prodMk measurable_fst)).norm.ennreal_ofReal
  have hf' (k) : ∫⁻ y, F k y ∂densMeas f ≤ ENNReal.ofReal (C * (bst/2^k)^(p-e)) := by
    let b := bst/2^k
    have hb : 0 < b := by unfold b; positivity
    have hb2 : b ≤ 1/2 := (div_le_self hbst.le (one_le_pow₀ one_le_two)).trans hbst'
    have hbd : ∀ z, f z ≠ 0 → ‖dyadicPiece s q hq φ b x z.1‖ ≤
        C0 * b ^ (-e) * (if gridDist q hq x z.1 ≤ 2 * b then 1 else 0) :=
      fun z hz => hJ b hb x hx z.1 (hfS z hz).1 hrx (hfS z hz).2.1
    refine (lintegral_norm_densMeas_le q hq x hRr (hRr' x hx) (by linarith) (by linarith)
      (by positivity : 0 ≤ C0 * b ^ (-e)) hM hf hfM (fun z hz => (hfS z hz).2.2) _ hbd).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    unfold C p Kc VB
    rw [Real.rpow_sub hb,Real.rpow_natCast,Real.rpow_neg hb.le,mul_pow 2 b]
    field_simp
    <;> ring
  refine le_trans (lintegral_mono_ae ?_) (hbi (densMeas f) F C r (U ∪ S) hC hr hS hm hf')
  filter_upwards [omit_grid_pos hq hp hRr hM hf hfM (fun z hz => (hfS z hz).2.2) (hRr' x hx)]
    with y hy
  let D := gridDist q hq x y.1
  let v := angAvgForce s q hq x y.1
  let g (k : ℕ) := φ (D / (bst/2^k))
  have he : (ψ D - ∑ k ∈ U, g k) + ∑' k : ℕ, g k = 1 := by
    have hu : ψ D + ∑' k : ℕ, g k = 1 + ∑ k ∈ U, g k := hψ D hy
    linarith
  have hpt := omit_sum_point hφs hbst hy he (U ∪ S) v
  rw [Finset.sum_union hdis,sub_smul, Finset.sum_smul] at hpt
  simp only [F,dyadicPiece,div_one]
  refine le_trans (le_of_eq ?_) hpt
  congr 2
  unfold D v g
  abel

#print axioms omit_raw
end KineticRiesz.Pro.Class
