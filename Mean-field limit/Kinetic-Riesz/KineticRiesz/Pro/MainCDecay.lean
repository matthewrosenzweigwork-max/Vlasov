module
public import KineticRiesz.Pro.MainCPower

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


open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux

theorem scale_exponent {M c₀ : ℝ} (hM : 1 < M) (hr : 0 < r) (hr1 : r ≤ 1)
    (hNr : M ^ (-c₀) ≤ r) :
    ∃ c ∈ Icc (0 : ℝ) c₀, M ^ (-c) = r := by
  let c := -Real.log r / Real.log M
  have he : M ^ (-c) = r := rpow_neg_logdiv hM hr
  refine ⟨c,⟨div_nonneg (neg_nonneg.mpr (Real.log_nonpos hr.le hr1)) (Real.log_pos hM).le,?_⟩,he⟩
  rw [← he] at hNr
  by_contra! hc
  exact (not_lt_of_ge hNr) (Real.rpow_lt_rpow_of_exponent_lt hM (neg_lt_neg hc))

noncomputable def tripleConst (C D h₀ p : ℝ) (Cp : ℝ → ℝ) : ℝ :=
  (C * (4 * (2 * (max 0 D) ^ (1/p)))) * (|Cp p| * h₀ ^ (1/p)) * (h₀ + 1)

theorem thirdCost_decay {e a κ c₀ h₀ γ p C D : ℝ} (hN : 2 ≤ N) (hh₀ : 0 ≤ h₀)
    (hC : 0 ≤ C) (hp : 0 < p) (Cp : ℝ → ℝ)
    (hpow : ∀ c ∈ Icc (0:ℝ) c₀,
      scorePowP d e a (1/p) κ c ≤ -γ ∧ coarsePowP d e a (1/p) c ≤ -γ)
    (hr : 0 < r) (hr1 : r ≤ 1) (hNr : (N:ℝ) ^ (-c₀) ≤ r) :
    thirdCost C D N p (ENNReal.ofReal
      (BpCost d e r (bb d e κ N r) (h₀ * r ^ a) p Cp)) ≤
      ENNReal.ofReal (tripleConst C D h₀ p Cp * (N:ℝ) ^ (-γ)) := by
  have hN1 : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0:ℝ) < N := by linarith
  obtain ⟨c,hc,rfl⟩ := scale_exponent hN1 hr hr1 hNr
  obtain ⟨hs,hf⟩ := hpow c hc
  let K := C * (4 * (2 * (max 0 D) ^ (1/p)))
  have hK : 0 ≤ K := by unfold K; positivity
  have he (X : ℝ) :
      thirdCost C D N p (ENNReal.ofReal X) =
      ENNReal.ofReal (K * ((N:ℝ) ^ (3/p-2) * X)) := by
    unfold thirdCost K
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    rw [← ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ max 0 D by positivity) (show 0 ≤ 1/p by positivity),
      ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_right zero_le]
    norm_num
    ring
  rw [he,BpCost_eq hN1.le hh₀]
  apply ENNReal.ofReal_le_ofReal
  change K * _ ≤ K * _ * _ * _
  rw [mul_assoc (K * _),mul_assoc K]
  apply mul_le_mul_of_nonneg_left _ hK
  have hf' := Real.rpow_le_rpow_of_exponent_le hN1.le hf
  have hs' := Real.rpow_le_rpow_of_exponent_le hN1.le hs
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    (by rw [add_mul,one_mul]; exact add_le_add (mul_le_mul_of_nonneg_left hf' hh₀) hs')
    (by positivity) (by positivity)

#print axioms thirdCost_decay
end KineticRiesz.Pro.MainC
