module
public import KineticRiesz.Pro.CorEqualClassMain
public import KineticRiesz.Pro.ClassInit
public import KineticRiesz.Frozen.LaneF.InitAlong
public import KineticRiesz.Frozen.LaneF.EnergyAlong

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.EqualGrid
open MeasureTheory Set Filter Topology Metric InformationTheory
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Pro.Class
open KineticRiesz.Pro.ThMain KineticRiesz.Impl.LaneG.Failure
open KineticRiesz.Impl.LaneA.ThClassFbAsym
variable {d q : ℕ} {hq : 2*q ≤ d} {β θ c : ℝ} {μ h : Phase d → ℝ}

theorem count_ge {n : ℕ} (hn : 0 < n) : n ≤ count β q n := by
  have hm : 1 ≤ ⌈(n:ℝ)^β⌉₊ := Nat.ceil_pos.2
    (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
  unfold count
  calc n = n*1 := by simp
    _ ≤ n*⌈(n:ℝ)^β⌉₊^q := Nat.mul_le_mul_left n (one_le_pow₀ hm)

theorem count_tendsto : Tendsto (count β q) atTop atTop :=
  tendsto_atTop.2 fun k => by
    filter_upwards [eventually_ge_atTop (max k 1)] with n hn
    exact (le_max_left _ _).trans (hn.trans (count_ge (β := β) (q := q)
      (zero_lt_one.trans_le ((le_max_right _ _).trans hn))))

theorem count_poly (hβ : 0 ≤ β) : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
    (count β q n:ℝ) ≤ (n:ℝ)^B := by
  refine ⟨1+(β+1)*q,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hm := (ceil_window hβ (show 1 ≤ n by omega)).2
  have hs : (⌈(n:ℝ)^β⌉₊:ℝ) ≤ (n:ℝ)^(β+1) := by
    rw [Real.rpow_add_one hn0.ne']
    exact hm.trans (by nlinarith [show 0 ≤ (n:ℝ)^β by positivity])
  unfold count
  push_cast
  rw [Real.rpow_add hn0,Real.rpow_one,Real.rpow_mul_natCast hn0.le]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs _) hn0.le

lemma exact_width_rate {B : ℝ} (hB : 0 < B) 
    (hN : ∀ᶠ N : ℕ in atTop, (count β q N:ℝ) ≤ (N:ℝ)^B) (hθ : 0 < θ) (d k : ℕ) :
    ∀ᶠ N in atTop, (width d N (count β q N) k (count β q N) (jitScale N θ))⁻¹ ≤
      Real.exp (2*(N:ℝ)^θ) := by
  have hn : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hN, hn.eventually_ge_atTop 1, hn.eventually (ev_mul_rpow_le_exp hθ one_pos
    (2*((d:ℝ)+d+1)*(1+2*k*(1+Real.exp 2)^k)) (B + (1+(B*2)*k)))] with N hN' hn' hx
  rw [one_mul] at hx
  have h := (poly_width hB hn' hN' d k).trans hx
  rw [two_mul,Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
  rw [width,pad,jitScale,Real.exp_neg]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  exact le_of_eq (by ring)


theorem exact_noisy_rate {B : ℝ} (hB : 0 < B) 
    (hN : ∀ᶠ N : ℕ in atTop, (count β q N:ℝ) ≤ (N:ℝ)^B) (hθ : 0 < θ) (d k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N in atTop,
      ENNReal.ofReal (Real.log (noisyRatio d N (count β q N) k θ).toReal) ≤
      ENNReal.ofReal (D * (N:ℝ)^θ) := by
  have hn : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  let D : ℕ := Module.finrank ℝ (Config d k)
  refine ⟨1+D*2, by positivity, ?_⟩
  filter_upwards [exact_width_rate hB hN hθ d k,hn.eventually
    (ev_mul_rpow_le_exp hθ one_pos (ratioConst d k) (2*k))] with N hW hL
  apply ENNReal.ofReal_le_ofReal
  rcases (ENNReal.toReal_nonneg (a := noisyRatio d N (count β q N) k θ)).eq_or_lt with hz|hz
  · rw [← hz,Real.log_zero]; positivity
  refine (Real.log_le_iff_le_exp hz).2 ?_
  rw [ratio_eq,add_mul,Real.exp_add,mul_assoc (D:ℝ),Real.exp_nat_mul]
  have hw : 0 < width d N (count β q N) k (count β q N) (jitScale N θ) :=
    width_pos (by unfold jitScale; positivity)
  exact mul_le_mul hL (pow_le_pow_left₀ (by positivity) hW D)
    (by positivity) (Real.exp_pos _).le


def CommonPrepared (μ : Phase d → ℝ) (hq : 2*q ≤ d) (β θ : ℝ) : Prop :=
  ∃ (Ξ : (n : ℕ) → Measure (DataSp d q n (side β n q))) (b : ℕ → ℝ),
    (∀ n, 0 < b n) ∧ (∀ n, b n < 1) ∧ Tendsto b atTop (𝓝 0) ∧
    (∀ n, IsProbabilityMeasure (Ξ n)) ∧
    (∀ᶠ n in atTop, rawQ μ (1-b n) (arrayLaw hq (count β q n) (Ξ n))) ∧
    (∀ k, 1 ≤ k → ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ hk : k ≤ count β q n,
      klDiv (margLE k hk (arrayLaw hq (count β q n) (Ξ n))) (prodLaw μ k) ≤ ε) ∧
    (∀ᶠ n in atTop, between_cap hq ((4 : ℝ≥0∞) • (densMeas μ).prod (densMeas μ)) (Ξ n)) ∧
    (∀ᶠ n in atTop, (Ξ n).map Prod.fst ≤ (2 : ℝ≥0∞) • prodLaw μ n) ∧
    (∀ᶠ n in atTop, ∀ᵐ ξ ∂Ξ n, NoiseOK θ ξ.2.1 ξ.2.2)

theorem common_prepared (hb : BumpWith q hq c h μ) (hβ : 0 ≤ β)
    (hθ : 0 < θ) (hθ' : θ < 1) : CommonPrepared μ hq β θ := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs : ∀ᶠ n : ℕ in atTop, ∃ P : Measure (DataSp d q n (side β n q)),
        Prepared hq μ θ 1 (count β q n) P := by
    filter_upwards [eventually_ge_atTop (2:ℕ),trim_power hb hn,trim_margin hb hn hθ,
      (trim_limit hb hn).eventually (le_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))]
      with n h2 hp hm h1
    have hn0 : 0 < n := by omega
    have hsum : (∑ i : Fin n, ∏ j : Fin q, side β n q i j) = count β q n := by
      simp [side,count,Finset.prod_const,Finset.sum_const,nsmul_eq_mul]
    refine prepared_of_small hb (by exact_mod_cast hn0)
      (h2.trans (count_ge (β:=β) (q:=q) hn0)) (side_pos hn0) hsum ?_ h1 hp hm
    intro i
    rw [side_gridWeight β q hn0,mul_inv_cancel₀ (by exact_mod_cast hn0.ne')]
  obtain ⟨N₀,h₀⟩ := eventually_atTop.1 hs
  have hAll (n : ℕ) : ∃ (P : Measure (DataSp d q n (side β n q))) (b : ℝ),
      0 < b ∧ b < 1 ∧ IsProbabilityMeasure P ∧
        (N₀ ≤ n → Prepared hq μ θ 1 (count β q n) P ∧ b = 1 - massKept μ (trimScale n)) := by
    by_cases h : N₀ ≤ n
    · obtain ⟨P,hP⟩ := h₀ n h
      exact ⟨P,_,sub_pos.mpr hP.lt,sub_lt_self _ hP.pos,hP.prob,fun _ => ⟨hP,rfl⟩⟩
    · exact ⟨Measure.dirac 0,1/2,by norm_num,by norm_num,inferInstance,fun h' => (h h').elim⟩
  choose P b hb0 hb1 hP hPb using hAll
  have hev : ∀ᶠ n in atTop, Prepared hq μ θ 1 (count β q n) (P n) :=
    (eventually_ge_atTop N₀).mono fun N hN => (hPb N hN).1
  refine ⟨P,b,hb0,hb1,?_,hP,?_,?_,
    hev.mono fun _ h => h.pair,hev.mono fun _ h => h.reps,hev.mono fun _ h => h.jit⟩
  · have ht := (trim_limit hb hn).const_sub 1
    rw [sub_self] at ht
    exact ht.congr' ((eventually_ge_atTop N₀).mono fun N h => (hPb N h).2.symm)
  · filter_upwards [eventually_ge_atTop N₀] with N h
    rw [(hPb N h).2,sub_sub_cancel]
    exact (hPb N h).1.raw
  · intro k _ ε hε
    obtain ⟨B,hB,hcount⟩ := count_poly (q:=q) hβ
    obtain ⟨D,_,hD⟩ := exact_noisy_rate hB hcount hθ d k
    have hl := (normal_limit hb hn k).add (overlap_limit hn hθ' D (1:ℝ) k)
    rw [add_zero] at hl
    filter_upwards [hev,hD,eventually_gt_atTop (0:ℕ),
      ENNReal.tendsto_nhds_zero.1 hl ε hε] with n hPn hDn hn' hln
    intro hk
    obtain ⟨p,hp,hkl⟩ := hPn.entropy k hk
    exact hkl.trans ((add_le_add le_rfl ((mul_le_mul_right hDn p).trans
      (overlap_apply (by exact_mod_cast hn') hp))).trans hln)

theorem correct_common {s : ℝ} (hf : IsRotationAdmissible s q hq μ)
    (hfs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ) (hfc : HasCompactSupport μ)
    {b : ℕ → ℝ} {P : (n : ℕ) → Measure (Config d (count β q n))}
    (hb : ∀ n, 0 < b n) (hb1 : ∀ n, b n < 1) (ht : Tendsto b atTop (𝓝 0))
    (hP : ∀ᶠ n in atTop, rawQ μ (1-b n) (P n))
    (hi : ∀ k, 1 ≤ k → ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ hk : k ≤ count β q n,
      klDiv (margLE k hk (P n)) (prodLaw μ k) ≤ ε) :
    ∃ (Q : (n : ℕ) → Config d (count β q n) → ℝ) (w : ℕ → Measure (Phase d)),
      (∀ n, niceQ (Q n)) ∧ InitAlong (count β q) μ (fun n => configMeas (Q n)) ∧
      (∀ n, IsProbabilityMeasure (w n)) ∧ (∀ n, ENNReal.ofReal (b n) • w n ≤ densMeas μ) ∧
      ∀ᶠ n in atTop, configMeas (Q n) ≤ (1 : ℝ≥0∞) • P n +
        ENNReal.ofReal (b n) • Measure.pi (fun _ : Fin (count β q n) => w n) := by
  let a := fun n => 1-b n
  have ha (n) : 0 < a n := sub_pos.2 (hb1 n)
  have ha1 (n) : a n < 1 := sub_lt_self _ (hb n)
  have hae (n) : 1-a n = b n := sub_sub_cancel _ _
  choose Q w hQ hw hwle hQ1 hQe using fun n =>
    correct hf hfs hfc (ha n) (ha1 n) (P n)
  refine ⟨Q,fun n => densMeas (w n),hQ,⟨hQ1,?_⟩,fun n => restore_densMeas_isProb (hw n),
    fun n => hae n ▸ hwle n,?_⟩
  · intro k hk ε hε
    have hε' := ENNReal.half_pos hε.ne'
    have hat : Tendsto a atTop (𝓝 1) := by simpa [a] using ht.const_sub 1
    have hb' : Tendsto (fun n => ENNReal.ofReal (k * Real.binEntropy (a n))) atTop (𝓝 0) := by
      simp_rw [ENNReal.ofReal_mul (Nat.cast_nonneg k)]
      simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal k)
        (entropy_tendsto _ hat) (Or.inr ENNReal.ofReal_ne_top)
    filter_upwards [hP,hi k hk _ hε',ENNReal.tendsto_nhds_zero.1 hb' _ hε'] with n hn hkn he
    intro hkN
    have : IsProbabilityMeasure (P n) := by
      obtain ⟨_,A,hp,_,_,_,_,e,_⟩ := hn
      exact e ▸ hp
    have : IsProbabilityMeasure (margLE k hkN (P n)) := by unfold margLE; infer_instance
    rw [hQe _ hn]
    have h := restored_entropy (P:=margLE k hkN (P n)) hf.1 (hw n) (ha n) (ha1 n) (hwle n)
    rw [blend_marg (a:=a n) (P n) (hw n) hkN]
    exact h.trans (le_trans (add_le_add (hkn hkN) he) (ENNReal.add_halves ε).le)
  · filter_upwards [hP] with n hn
    rw [hQe _ hn,blend,hae,one_smul]
    refine add_le_add ?_ le_rfl
    intro U
    rw [Measure.smul_apply,smul_eq_mul]
    exact mul_le_of_le_one_left zero_le (by simpa using (ha1 n).le)

end KineticRiesz.Pro.EqualGrid
