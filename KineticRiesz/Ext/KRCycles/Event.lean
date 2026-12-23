module
public import KineticRiesz.Ext.KRCycles.Branch
public import KineticRiesz.Ext.KRLaw.Event
set_option autoImplicit false
public section
noncomputable section
namespace KRCycles
open KineticRiesz KineticRiesz.LaneG KineticRiesz.LaneH
open KineticRiesz.Impl.LaneG KineticRiesz.Impl.LaneG.Failure KineticRiesz.Pro.Round
open KineticRiesz.Impl.LaneG.Round
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal
variable {d n : ℕ} {δ : FailData d} {s : ℝ}



variable {a b c η u V R : ℝ} {E : ℕ → ℝ}

theorem event_prob (H : Powers d s a b c η) (hδ : IsFailData d s δ)
    (hu : 0 < u) (hV : 0 < V) (hR : 0 < R)
    (hE : ∀ᶠ N in atTop, 0 ≤ E N)
    (hz : Tendsto E atTop (𝓝 0))
    (he : Tendsto (fun N => stepH a N * E N / sepB c N) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (-(ε/2 * (2*n:ℕ)))) ≤
        Measure.pi (fun _ => params δ j) (event δ j a b c u E V R n) := by
  have hp : ENNReal.ofReal (Real.exp (-ε)) < 1 := by
    simpa only [← ENNReal.ofReal_one] using
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε))
  filter_upwards [H.evt hδ hu hV hR hE hz he hp] with j hj
  have := params_prob H.hd hδ j
  filter_upwards [hj] with n hn
  rw [show -(ε/2 * ((2*n:ℕ):ℝ)) = n * (-ε) by push_cast; ring, Real.exp_nat_mul,
    ENNReal.ofReal_pow (Real.exp_pos _).le]
  exact admit_ge (good_meas H.hd hδ _ _ _ _ _ _ _) hn

theorem screened_branch {j : ℕ} (hd : 2 ≤ d) (hδ : IsFailData d s δ)
    (hs : 0 < s ∧ s < d) {lam : ℝ} (hl : 0 < lam)
    {o m : Bool} {I : Finset (Fin d)} {ε : ℝ}
    {X : (Fin n → Param d) → Config d (2*n)} (hX : Measurable X)
    {z : (Fin n → Param d) → Fin n → KRObs.Duo d} (hz : Measurable z)
    (hzX : ∀ q, endpoint s lam a o (X q) = pack (z q))
    {K : Set (KRObs.Active d)}
    (hp : ENNReal.ofReal (Real.exp (-(ε/2 * (2*n:ℕ)))) ≤
      Measure.pi (fun _ => params δ j) (event δ j a b c u E V R n))
    (hB : KRObs.outcome (Measure.pi (fun _ : Fin n => remLaw δ)) m I (activeWeight δ j o) K
      (ε/2) (stepH a (2*n)) (width u a b (2*n) m) (coords o '' event δ j a b c u E V R n)
      (z ∘ back o)) :
    let J := KRObs.J m I (width u a b (2*n) m) (stepH a (2*n)) (activeLaw δ j o) K
    ((endpointLaw s lam a (roundCentralLaw (params δ j) (event δ j a b c u E V R n) X) o).map
        fun x i => KRObs.obs m I (width u a b (2*n) m) (x i)) ≤ ENNReal.ofReal (Real.exp (ε * (2*n : ℕ))) •
          (Measure.pi (fun _ : Fin n => J)).map pack :=
  branch_bound hd hδ hs hl (allowed := event δ j a b c u E V R n)
    (event_meas hd hδ _ _) (fun _ h i => (h.1 i).1) hX.aemeasurable hz
      (fun q _ => hzX q) hp hB

end KRCycles
end
