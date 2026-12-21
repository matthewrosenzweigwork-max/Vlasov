module
public import KineticRiesz.Pro.MainPPoint
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Exponents
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ α r b h t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

namespace Fine
open KineticRiesz.Impl.LaneC.ShiftsAux

theorem abs_inner_add {σ A Cs V P Q R S τ q X Y : ℝ} {a b k x y : Pos d}
    {F : Pos d →L[ℝ] Pos d}
    (ha : ‖a‖ ≤ Cs * σ) (hb : ‖b‖ ≤ Cs * σ^2 * V)
    (hk : ‖k‖ ≤ A * X) (hF : ‖F‖ ≤ A * Y)
    (hx : ‖x‖ ≤ q * τ * P + τ * Q) (hy : ‖y‖ ≤ q * τ * R + τ * S) :
    |inner ℝ a (F (x-y)) + inner ℝ b k| ≤
      Cs * A * (X * (σ^2 * V) + Y * τ *
        (q * (σ * P) + σ * Q + (q * (σ * R) + σ * S))) := by
  have h1 := mul_le_mul ha
    ((F.le_opNorm _).trans (mul_le_mul hF ((norm_sub_le x y).trans (add_le_add hx hy))
      (norm_nonneg _) ((norm_nonneg _).trans hF)))
    (norm_nonneg _) ((norm_nonneg _).trans ha)
  have h2 := mul_le_mul hb hk (norm_nonneg _) ((norm_nonneg _).trans hb)
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_real_inner_le_norm _ _).trans h1)
    ((abs_real_inner_le_norm _ _).trans h2)).trans ?_)
  exact le_of_eq (by ring)

theorem err_major (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hψ : IsScoreCutoff ψ) (hχ : IsRadialCutoff χ) (hαs : 1+s ≤ α) :
    ∃ C Cq : ℝ, 0 ≤ C ∧ 0 ≤ Cq ∧ ∀ r₀ M δ h : ℝ, ∀ r ∈ Ioc (0:ℝ) 1,
    ∀ b ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) T, ∀ u ∈ Icc (0:ℝ) t,
    ∀ N : ℕ, ∀ i j : Fin N, ∀ z : Config d N,
      |err K χ ψ r₀ M δ α r b h f a₀ Zf i j t u z| ≤
        pointBound K χ r₀ M δ α r b h f a₀ Zf i j t u C Cq z := by
  obtain ⟨A,hA,hKr⟩ := Kr_quant hd hs hK2 hKb hχ hαs zero_lt_one
  obtain ⟨Cq,hCq,hq⟩ := flowAt_velJac_quant hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨Cs,hCs,hσ⟩ := st_bounds hd hK2 hs hKb hr hw hsol hZ hf₀ ha₀ hT hψ
  refine ⟨Cs*A,Cq,mul_nonneg hCs hA,hCq,?_⟩
  intro r₀ M δ h r hr' b hb t ht u hu N i j z
  have hu' : u ∈ Icc (0:ℝ) T := ⟨hu.1,hu.2.trans ht.2⟩
  have hx (i j : Fin N) : ‖changeX K χ r₀ M δ α h f Zf i j t u z‖ ≤
      Cq * (t-u) * ‖dev K χ r₀ M δ α h f Zf i j t z‖ +
        (t-u) * ‖push K χ r₀ M δ α h f Zf i j t u z‖ := by
    have hv := velJacAt_norm_le (Zf:=Zf) (z i) (hq u hu' t ht (z i) (z i)).1
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hu.2)] at hv
    refine (norm_add_le _ _).trans (add_le_add (((velJacAt Zf u t (z i)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hv (norm_nonneg _))) ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu.2)]
  have he : ‖diff K χ r₀ M δ α h f Zf j i t u z‖ =
      ‖diff K χ r₀ M δ α h f Zf i j t u z‖ := by
    simp only [diff,hitDiff]; exact norm_sub_rev _ _
  have hv := hσ b hb t ht u hu' N i z (DeltaK K (f t) z)
  obtain ⟨hk,hF,hzero⟩ := hKr r hr'.1 hr'.2 (diff K χ r₀ M δ α h f Zf i j t u z)
  rw [err_eq hd hK2 hs hKb hr hw hsol hZ hf₀ χ ψ r₀ M δ α r b h a₀ ht hu']
  by_cases hhit : ‖diff K χ r₀ M δ α h f Zf i j t u z‖ ≤ 2*r
  · simp only [pointBound,combo,charge,he,if_pos hhit,pow_zero,pow_one,one_mul,mul_one]
    exact abs_inner_add hv.1 hv.2 hk hF (hx i j) (hx j i)
  obtain ⟨h1,h2⟩ := hzero (Or.inr (lt_of_not_ge hhit))
  simp [pointBound,combo,charge,he,hhit,h1,h2]

#print axioms err_major
end Fine
end KineticRiesz.Pro.MainC
