module
public import KineticRiesz.Pro.MainCEndpoint

set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}


/-- Recover the unweighted average by differentiating in window length from
    below. The integrand need only be continuous on the actual window. -/
theorem window_length {g : ℝ → ℝ} (hh : 0 < h) (ht : 0 ≤ t)
    (hg : ContinuousOn g (Icc (max (t-h) 0) t)) :
    Tendsto (slope (fun v => v * window g v t) h) (𝓝[<] h)
      (𝓝 (∫ u in max (t-h) 0..t, g u)) := by
  let l := max (t-h) 0
  have hlt : l ≤ t := max_le (by linarith) ht
  let G : ℝ → ℝ := fun u => g (projIcc l t hlt u)
  have hG : Continuous G := hg.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun u => (projIcc l t hlt u).2
  have hG' (u) (hu : u ∈ Icc l t) : G u = g u := by
    unfold G
    rw [show (projIcc l t hlt u : ℝ) = u from congrArg Subtype.val (projIcc_of_mem hlt hu)]
  have hU : Continuous (fun u => u * G u) := continuous_id.mul hG
  let F := fun v w : ℝ => (w-t) * (∫ u in v..t, G u) + ∫ u in v..t, u * G u
  have he {w : ℝ} (hw : 0 < w) (hwh : w ≤ h) :
      w * window g w t = F (max (t-w) 0) w := by
    unfold F window
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_add ((hG.const_mul _).intervalIntegrable _ _) (hU.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (max_le (by linarith) ht)] at hu
    rw [hG' u (Icc_subset_Icc (max_le_max (by linarith) le_rfl) le_rfl hu)]
    field_simp
    ring
  have he' : (∫ u in l..t, g u) = ∫ u in l..t, G u := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hlt] at hu
    exact (hG' u hu).symm
  have hu {v : ℝ → ℝ} {v' : ℝ} (hv : HasDerivAt v v' h)
      (hl : v h = l) (hz : v' = 0 ∨ l = t - h)
      (hve : ∀ᶠ w in 𝓝[<] h, v w = max (t-w) 0) :
      Tendsto (slope (fun v => v * window g v t) h) (𝓝[<] h)
        (𝓝 (∫ u in l..t, g u)) := by
    have H {U : ℝ → ℝ} (hc : Continuous U) :
        HasDerivAt (fun w => ∫ u in v w..t, U u) (-U (v h) * v') h :=
      (intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
        hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).comp h hv
    have H' : HasDerivAt (fun w => F (v w) w) (∫ u in l..t, G u) h := by
      have hd := (((hasDerivAt_id' h).sub_const t).mul (H hG)).add (H hU)
      convert hd using 1
      rw [hl]
      rcases hz with hz|hz <;> rw [hz] <;> ring
    rw [he']
    refine ((hasDerivWithinAt_iff_tendsto_slope' (show h ∉ Iio h from lt_irrefl h)).1
      H'.hasDerivWithinAt).congr' ?_
    filter_upwards [hve, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hh),
      self_mem_nhdsWithin] with w hw hw0 hwh
    rw [slope_def_field,slope_def_field,he hh le_rfl,he hw0 (mem_Iio.mp hwh).le,hl,hw]
  rcases lt_or_ge t h with hth | hth
  · refine hu (hasDerivAt_const h (0:ℝ)) (max_eq_right (by linarith)).symm (Or.inl rfl) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show t < h by linarith))] with w hw
    exact (max_eq_right (by linarith)).symm
  · have heq : l = t-h := max_eq_left (by linarith)
    refine hu ((hasDerivAt_id' h).const_sub t) heq.symm (Or.inr heq) ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (max_eq_left (by linarith [mem_Iio.mp hw])).symm

#print axioms window_length

theorem meas_A (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    {e c₀ l C : ℝ} {Cp : ℝ → ℝ}
    (hN : 2 ≤ N) (hQ : WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ r R b l h C Cp Q) :
    Measurable (fun p : ℝ × Phase d × Phase d =>
      A K χ ψ f (aAt a₀ Z) r b l h (inRange1 N c₀ r) Q (projIcc 0 (T:ℝ) T.2 p.1,p.2)) := by
  let c := inRange1 N c₀ r
  let U := fun (v : ℝ) (p : ℝ × Phase d × Phase d) =>
    v * B K χ ψ f (aAt a₀ Z) r b l v c Q (projIcc 0 (T:ℝ) T.2 p.1,p.2)
  have hb := hQ.hl.trans_le hQ.hlb
  have hU (v : ℝ) (hv : 0 < v) (hvh : v ≤ h) : Measurable (U v) := by
    have hQ' (t) (ht : t ∈ Icc (0:ℝ) T) : IsPairPath K χ f N R (max (t-v) 0) t (Q t) := by
      have hi : Icc (max (t-v) 0) t ⊆ Icc (max (t-h) 0) t :=
        Icc_subset_Icc (max_le_max (by linarith) le_rfl) le_rfl
      exact fun z => ⟨(hQ.path t ht z).1, fun u hu => ((hQ.path t ht z).2 u (hi hu)).mono hi⟩
    have hu := (projected_transport hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hQ.hr hb
      hN hQ.hR hQ.hR1 hv (hvh.trans hQ.hh1) hQ.hr1 hQ.hb1 hQ.hl c hQ').1.continuousOn
    exact (continuous_const.mul (hu.comp_continuous
      ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd)
      (fun p => ⟨(projIcc 0 (T:ℝ) T.2 p.1).2,mem_univ _⟩))).measurable
  let D := fun (v : ℝ) (p : ℝ × Phase d × Phase d) =>
    if v ∈ Ioo (0:ℝ) h then h⁻¹ * slope (fun w => U w p) h v else 0
  have hm (v) : Measurable (D v) := by
    by_cases hv : v ∈ Ioo (0:ℝ) h
    · simp only [D,ite_eq_left hv,slope_def_field]
      exact measurable_const.mul (((hU v hv.1 hv.2.le).sub (hU h hQ.hh le_rfl)).div measurable_const)
    simp only [D,ite_eq_right hv]
    exact measurable_const
  have hG := pairG_continuous_joint hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hQ.hr hb l c
  have hv : Tendsto D (𝓝[<] h) (𝓝 (fun p : ℝ × Phase d × Phase d =>
      A K χ ψ f (aAt a₀ Z) r b l h c Q (projIcc 0 (T:ℝ) T.2 p.1,p.2))) := by
    refine tendsto_pi_nhds.mpr fun p => ?_
    let t : ℝ := projIcc 0 (T:ℝ) T.2 p.1
    have ht : t ∈ Icc (0:ℝ) T := (projIcc 0 (T:ℝ) T.2 p.1).2
    let g := fun u => pairG K χ ψ r b l c (f u) (aAt a₀ Z u) (Q t p.2 u).1 (Q t p.2 u).2
    have hP : ContinuousOn (Q t p.2) (Icc (max (t-h) 0) t) :=
      fun u hu => ((hQ.path t ht p.2).2 u hu).continuousWithinAt
    have hg : ContinuousOn g (Icc (max (t-h) 0) t) := by
      refine (hG.comp_continuousOn (continuousOn_id.prodMk hP)).congr fun u hu => ?_
      have hu' := Icc_subset_Icc (le_max_right _ _) ht.2 hu
      have he : (projIcc 0 (T:ℝ) T.2 u : ℝ) = u := congrArg Subtype.val (projIcc_of_mem T.2 hu')
      simp only [g,id_eq,Function.comp_apply,he]
    refine ((window_length hQ.hh ht.1 hg).const_mul h⁻¹).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hQ.hh),self_mem_nhdsWithin] with v hv hvh
    unfold D
    rw [ite_eq_left (show v ∈ Ioo (0:ℝ) h from ⟨hv,hvh⟩)]
    rfl
  let v := fun n : ℕ => h - 1 / ((n:ℝ)+1)
  have hl : Tendsto v atTop (𝓝[<] h) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall (fun n => ?_)⟩
    · simpa only [v,sub_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub h
    · exact sub_lt_self _ (by positivity : 0 < 1 / ((n:ℝ)+1))
  exact measurable_of_tendsto_metrizable (fun n => hm (v n)) (hv.comp hl)

#print axioms meas_A
end KineticRiesz.Pro.MainC
