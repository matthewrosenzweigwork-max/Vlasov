module

public import KineticRiesz.Pro.BootEarly
public import KineticRiesz.Impl.LaneH.Packet.Field
public import KineticRiesz.Impl.LaneH.G4b.Comp
public import KineticRiesz.Impl.LaneP.YSmallSupport

/-! The fixed spatial support used by the field bound must itself be proved.
We run a separate first-exit argument on conformal positions starting in the
compact support. See manuscript lines 7332–7350. -/

set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Packet
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff
open KineticRiesz.Impl.LaneH.Packet KineticRiesz.Impl.LaneN.Packet
open KineticRiesz.Impl.LaneH.RemStab KineticRiesz.Impl.LaneH.G4b
open KineticRiesz.Impl.LaneD.SpatialDecay

variable {d : ℕ} {s κ T : ℝ} {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ}

open KineticRiesz.Impl.LaneP.YSmallSupport
variable {δ M R U : ℝ} {m : ℕ} {Φ : ℝ → Phase d → Phase d}

theorem confT_inv {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t/(1+t) ∧ t/(1+t) < 1 ∧ confT (t/(1+t)) = t ∧ 1 - t/(1+t) = (1+t)⁻¹ := by
  have hp : 0 < 1+t := by positivity
  have he : 1 - t/(1+t) = (1+t)⁻¹ := by field_simp; ring
  refine ⟨div_nonneg ht hp.le, (div_lt_one hp).2 (by linarith), ?_, he⟩
  rw [confT,he]
  field_simp

theorem one_add_confT {u : ℝ} (hu : u < 1) : 1+confT u = (1-u)⁻¹ := by
  have hp : 0 < 1-u := by linarith
  unfold confT
  field_simp
  ring

theorem density_support_of_positions (hs : 0 < s ∧ s < d) (hT : 0 < T)
    (hf : IsSmoothRieszSol s κ f₀ 0 T f) (hΦ : IsSmoothCharFlow s κ f 0 T Φ)
    {u : ℝ} (hu : u < 1) (ht : confT u ∈ Icc 0 T)
    (hpos : ∀ w ∈ tsupport f₀, ‖confY Φ w u‖ ≤ R) :
    tsupport (confDensity f (confT u)) ⊆ closedBall 0 R := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  by_contra! hgt
  have hz : ∀ v, f (confT u) ((1+confT u) • x,v) = 0 := by
    intro v
    by_contra hv
    obtain ⟨w,hw,he⟩ := support_reach hs hT.le hf hΦ _ ht _ hv
    have hh := hpos w hw
    rw [confY,he,one_add_confT hu] at hh
    simp only [smul_inv_smul₀ (sub_ne_zero.2 hu.ne')] at hh
    exact hgt.not_ge hh
  rw [Function.mem_support,confDensity_eq] at hx
  simp [spatialDensity,hz] at hx

/-- Quantitative bounds for every conformal-field derivative through order m−1. -/
theorem conf_field (hs : 0 < s ∧ s < d) (hR : 0 ≤ R) (hm : 1 ≤ m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ κ T : ℝ, ∀ f₀ : Phase d → ℝ, ∀ f, IsSmoothRieszSol s κ f₀ 0 T f →
      ∀ u < 1, confT u ∈ Icc 0 T →
      tsupport (confDensity f (confT u)) ⊆ closedBall 0 R →
      ∀ N, CkB m N (confDensity f (confT u)) →
        CkB (m-1) (K*N) (confE s f u) := by
  obtain ⟨K,hK,hb⟩ := field_bound_of_support (Or.inl hs)
  refine ⟨K * (1+R)^((d:ℝ)+2),by positivity,?_⟩
  intro k T g F hF u hu ht hsupp N hρ
  have hA : 0 < 1-u := by linarith
  have hsm := contDiff_slice ht hF.smooth
  let q := scaleDatum (1-u) (F (confT u))
  have hq : ContDiff ℝ ∞ q := contDiff_scaleDatum _ hsm
  have hdec : ∀ i L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ i q z‖ ≤ C := by
    intro i L
    obtain ⟨C,hC⟩ := hF.decay i L
    exact ⟨_,fun z => decay_scaleDatum hA hsm (hC _ ht) z i le_rfl⟩
  have he : confDensity F (confT u) = spatialDensity q := by
    rw [confDensity,one_add_confT hu,inv_inv]
  rw [he] at hsupp hρ
  have hc : ContDiff ℝ ∞ (rieszFieldSmooth s q) := by
    refine Impl.LaneD.FieldPackage.contDiff_rieszFieldSmooth (φ := fun _ : Unit => q)
      (Or.inl hs) (fun _ => hq) ?_ ()
    intro i L
    obtain ⟨C,hC⟩ := hdec i L
    exact ⟨C,fun _ => hC⟩
  refine ⟨hc.of_le (WithTop.coe_le_coe.2 (le_top : ((m-1 : ℕ) : ℕ∞) ≤ ⊤)),?_⟩
  intro j hj x
  rw [mul_assoc]
  exact hb q hq hdec R hR (fun y hy =>
    image_eq_zero_of_notMem_tsupport (fun h => hy.not_ge (mem_closedBall_zero_iff.1 (hsupp h))))
    j N (hρ.2 (j+1) (by omega)) x

theorem positions_continuous (hs : 0 < s ∧ s < d) (hT : 0 < T)
    (hf : IsSmoothRieszSol s κ f₀ 0 T f) (hΦ : IsSmoothCharFlow s κ f 0 T Φ)
    (hU : 0 ≤ U) (hu : U < 1) (ht : confT U ≤ T) :
    Continuous (fun p : ℝ × Phase d => confY Φ p.2 (projIcc 0 U hU p.1)) := by
  obtain ⟨K,hK,-⟩ := perturbed_phaseField (Or.inl hs) (perturbed_of_smooth hf)
    (KH := 0) (fun _ _ => LipschitzWith.const 0) (fun _ => continuousOn_const)
  have hc := flow_proj_continuous
    (V := fun t z => (z.2, κ • rieszFieldSmooth s (f t) z.1 + (0 : Pos d)))
    le_rfl hT.le hK (fun z t ht => hΦ.2 z t ht) hΦ.1
  let v := fun p : ℝ × Phase d => (projIcc 0 U hU p.1 : ℝ)
  have hv : Continuous v := continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
  have hv' : ∀ p, v p ∈ Icc 0 U := fun p => (projIcc 0 U hU p.1).2
  have ht' : Continuous (fun p => confT (v p)) := by
    refine hv.div (continuous_const.sub hv) ?_
    intro p
    exact sub_ne_zero.2 ((hv' p).2.trans_lt hu).ne'
  have hΦc : Continuous (fun p => Φ (confT (v p)) p.2) := by
    refine (hc.comp (ht'.prodMk continuous_snd)).congr ?_
    intro p
    simp only [Function.comp, projIcc_of_mem hT.le (maps_confT hu ht (hv' p))]
  exact (continuous_const.sub hv).smul hΦc.fst

theorem position_exit (hs : 0 < s ∧ s < d) (hT : 0 < T)
    (hf : IsSmoothRieszSol s κ f₀ 0 T f) (hΦ : IsSmoothCharFlow s κ f 0 T Φ)
    (hU : 0 ≤ U) (hu : U < 1) (ht : confT U ≤ T) (hc : HasCompactSupport f₀)
    (hR : 0 ≤ R) (hR₀ : tsupport f₀ ⊆ closedBall 0 R) (hδ : δ < s)
    (hsmall : |κ| * M / (s-δ) < 1)
    (hfield : ∀ u ∈ Icc 0 U, tsupport (confDensity f (confT u)) ⊆ closedBall 0 (3*R+1) →
       CkB 1 (M * (1-u)^(-δ)) (confE s f u)) :
    ∀ u ∈ Icc 0 U, ∀ w ∈ tsupport f₀, ‖confY Φ w u‖ < 3*R+1 := by
  have hI : 0 < 3*R+1 := by positivity
  have hπ : ∀ u ∈ Icc 0 U, (projIcc 0 U hU u : ℝ) = u :=
    fun u hu => by rw [projIcc_of_mem hU hu]
  have h0 : ∀ w ∈ tsupport f₀, ‖confY Φ w 0‖ < 3*R+1 := by
    intro w hw
    have hx := (norm_fst_le w).trans (mem_closedBall_zero_iff.1 (hR₀ hw))
    simpa [confY,confT,hΦ.1 w] using (by linarith : ‖w.1‖ < 3*R+1)
  have key := first_exit (L := 1) (K := ({0} : Set (Pos d))) (δ₀ := 3*R+1)
    (fun _ u w => confY Φ w (projIcc 0 U hU u : ℝ))
    (fun _ => positions_continuous hs hT hf hΦ hU hu ht)
    (fun _ => tsupport f₀) (fun _ => hc.isCompact) le_rfl hU
    (fun _ w hw => by
      rw [thickening_singleton,mem_ball,dist_zero_right,hπ 0 ⟨le_rfl,hU⟩]
      exact h0 w hw)
    (fun a b ha ha' hb hb' hin _ u hu' w hw => by
      have ha0 := le_antisymm ha' ha
      subst a
      rw [thickening_singleton,mem_ball,dist_zero_right,hπ u ⟨hu'.1,hu'.2.trans hb'⟩]
      rcases hb.eq_or_lt with he | hbpos
      · have : u = 0 := by linarith [hu'.1,hu'.2]
        rw [this]; exact h0 w hw
      have hb1 := hb'.trans_lt hu
      have hE : ∀ v ∈ Icc 0 b, CkB 1 (M * (1-v)^(-δ)) (confE s f v) := by
        intro v hv
        have hv' : v ∈ Icc 0 U := ⟨hv.1,hv.2.trans hb'⟩
        refine hfield v hv' (density_support_of_positions hs hT hf hΦ (hv'.2.trans_lt hu)
          (maps_confT hu ht hv') ?_)
        intro z hz
        have hh := hin 0 v hv z hz
        rwa [cthickening_singleton _ hI.le,mem_closedBall_zero_iff,hπ v hv'] at hh
      obtain ⟨hY,hx,hv,-,hode⟩ := conformal_ode (Or.inl hs) hT hf hΦ hbpos hb1
        ((confT_mono hb' hu).trans ht) w
      have hIE := IE_of_ode (confE s f) _ _ _ hY hx hv hode
      have hw' := mem_closedBall_zero_iff.1 (hR₀ hw)
      have hwx := (norm_fst_le w).trans hw'
      have hwv : ‖w.2 - w.1‖ ≤ 2*R := by
        linarith [norm_sub_le w.2 w.1,(norm_snd_le w).trans hw']
      have hE' : ∀ v ∈ Icc 0 b, ContDiff ℝ 1 (confE s f v) ∧
          ∀ j ≤ 1, ∀ y, ‖iteratedFDeriv ℝ j (confE s f v) y‖ ≤ M * (1-v)^(-δ) :=
        fun v hv => ⟨by simpa using (hE v hv).1,(hE v hv).2⟩
      have hr := ysmall_support hδ hb1 (confE s f) hE' _ _ _ hwx hwv hIE u hu'
      linarith)
  intro u hv w hw
  have hh := key 0 u hv w hw
  rwa [thickening_singleton,mem_ball,dist_zero_right,hπ u hv] at hh

/-- A single support radius and field constant, chosen before M. -/
theorem uniform_support_of_boot (hs : 0 < s ∧ s < d) (hδ : δ < s) (hm : 2 ≤ m)
    (hc : HasCompactSupport f₀) :
    ∃ R K : ℝ, 0 ≤ R ∧ 0 ≤ K ∧ ∀ M > 0, ∃ κ₀ > 0, ∀ κ ∈ Ioo 0 κ₀, ∀ T > 0,
      ∀ f, IsSmoothRieszSol s κ f₀ 0 T f →
      ∀ t ∈ Icc 0 T, (∀ r ∈ Icc 0 t, CkB m (M * (1+r)^δ) (confDensity f r)) →
        tsupport (confDensity f t) ⊆ closedBall 0 R ∧
        ∀ u ∈ Icc 0 (t/(1+t)), CkB (m-1) (K*M * (1-u)^(-δ)) (confE s f u) := by
  obtain ⟨r,hr⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Phase d)
  have hr' : tsupport f₀ ⊆ closedBall 0 |r| := hr.trans (closedBall_subset_closedBall (le_abs_self r))
  have hR : 0 ≤ 3*|r|+1 := by positivity
  obtain ⟨K,hK,hbound⟩ := conf_field hs hR (show 1 ≤ m by omega)
  refine ⟨_,K,hR,hK,?_⟩
  intro M hM
  have hp := sub_pos.2 hδ
  refine ⟨(s-δ)/(K*M+1), by positivity,?_⟩
  intro k hk T hT F hF t ht hboot
  obtain ⟨Φ,hΦ⟩ := exists_smoothCharFlow (Or.inl hs) hF le_rfl hT.le
  obtain ⟨hU,hU1,he,-⟩ := confT_inv ht.1
  have htU := he.le.trans ht.2
  have hsmall : |k| * (K*M) / (s-δ) < 1 := by
    rw [abs_of_pos hk.1, div_lt_one hp]
    linarith [hk.1,(lt_div_iff₀ (by positivity : 0<K*M+1)).1 hk.2]
  have hb : ∀ u ∈ Icc 0 (t/(1+t)),
      tsupport (confDensity F (confT u)) ⊆ closedBall 0 (3*|r|+1) →
      CkB (m-1) (K*M * (1-u)^(-δ)) (confE s F u) := by
    intro u hu hsu
    have hU' := hu.2.trans_lt hU1
    have hf := hboot (confT u) (maps_confT hU1 he.le hu)
    rw [one_add_confT hU', Real.inv_rpow (by linarith : 0 ≤ 1-u),
      ← Real.rpow_neg (by linarith : 0 ≤ 1-u)] at hf
    rw [mul_assoc]
    exact hbound _ _ _ _ hF u hU' (maps_confT hU1 htU hu) hsu _ hf
  have hpos := position_exit hs hT hF hΦ hU hU1 htU hc (abs_nonneg _) hr' hδ hsmall
    (fun u hu hsu => by
      obtain ⟨hsm,hq⟩ := hb u hu hsu
      have h1 : 1 ≤ m - 1 := by omega
      exact ⟨hsm.of_le (by exact_mod_cast h1),fun j hj => hq j (hj.trans h1)⟩)
  have hsu := fun u (hu : u ∈ Icc 0 (t/(1+t))) => density_support_of_positions hs hT hF hΦ
    (lt_of_le_of_lt (show u ≤ t/(1+t) from hu.2) hU1) (maps_confT hU1 htU hu)
    (fun z hz => (hpos u hu z hz).le)
  refine ⟨?_,fun u hu => hb u hu (hsu u hu)⟩
  simpa only [he] using hsu _ ⟨hU,le_rfl⟩

#print axioms uniform_support_of_boot
end KineticRiesz.Pro.Packet
