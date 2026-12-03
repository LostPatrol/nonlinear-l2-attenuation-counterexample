module

public import Attenuation.System
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Infinite-horizon half-energy values and the two HJB equations. -/

@[expose] public section

namespace AttenuationCounterexample

open Set Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section

/-- Half-energy on a finite horizon, in the normalization of (16) and (17). -/
def halfEnergyOn (v : ℝ → ℝ) (T : ℝ) : ℝ := ∫ t in 0..T, v t ^ 2 / 2

/-- Infinite-horizon half-energy, allowing infinite cost. -/
def halfEnergy (v : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi 0, ENNReal.ofReal (v t ^ 2 / 2)

private theorem halfEnergyOn_integrable {v : ℝ → ℝ} (hv : LocallyL2 v) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => v t ^ 2 / 2) volume 0 T :=
  (hv.intervalIntegrable_sq hT).div_const 2

/-- The finite-horizon energies converge to the actual extended nonnegative integral. -/
theorem halfEnergy_tendsto {v : ℝ → ℝ} (hv : LocallyL2 v) :
    Tendsto (fun T => ENNReal.ofReal (halfEnergyOn v T)) atTop (𝓝 (halfEnergy v)) := by
  let q t := ENNReal.ofReal (v t ^ 2 / 2)
  have hq : AEMeasurable q (volume.restrict (Ioi 0)) := by
    apply aemeasurable_Ioi_of_forall_Ioc
    intro T hT
    exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (halfEnergyOn_integrable hv hT.le).1.aestronglyMeasurable.aemeasurable
  have hcover : AECover (volume.restrict (Ioi 0)) atTop (fun T : ℝ => Ioc 0 T) := by
    constructor
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      exact (eventually_ge_atTop t).mono (fun T hT => ⟨ht, hT⟩)
    · exact fun _ => measurableSet_Ioc
  apply (hcover.lintegral_tendsto_of_countably_generated hq).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  unfold halfEnergyOn
  rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self,
    intervalIntegral.integral_of_le hT,
    ofReal_integral_eq_lintegral_ofReal (halfEnergyOn_integrable hv hT).1]
  exact ae_of_all _ (fun _ => by positivity)

/-- Outputs of a continuous state feedback have finite energy on compact intervals. -/
theorem solution_output_locallyL2 {F : State → ℝ → State} {w : ℝ → ℝ} {x : ℝ → State}
    (hx : IsSolution F w x) {k : State → ℝ} (hk : Continuous k) :
    LocallyL2 (k ∘ x) := by
  intro T hT
  have hc : ContinuousOn (k ∘ x) (Icc 0 T) := by
    rw [← uIcc_of_le hT]
    exact hk.comp_continuousOn (hx.ac T hT).continuousOn
  exact (memLp_two_iff_integrable_sq (hc.aestronglyMeasurable measurableSet_Icc)).2
    ((hc.pow 2).integrableOn_Icc)

/-- The positive-definiteness condition on the values in the original conjecture. -/
def PositiveDefinite (V : State → ℝ) : Prop :=
  V 0 = 0 ∧ ∀ z ≠ 0, 0 < V z

/-- The scalar-input stationary HJB equation in half-energy normalization. -/
def HJB (f h : State → State) (V : State → ℝ) : Prop :=
  ∀ z, fderiv ℝ V z (f z) - (fderiv ℝ V z (h z)) ^ 2 / 2 = 0

/-- Actual costs of globally stabilizing state feedbacks at the given initial state. -/
def stabilizationCosts (f h : State → State) (a : State) : Set ℝ≥0∞ :=
  {J | ∃ (k : State → ℝ) (x : ℝ → State),
    GAS (fun z => single f h z (k z)) ∧ x 0 = a ∧
    IsSolution (fun z _ => single f h z (k z)) (fun _ => 0) x ∧
    LocallyL2 (k ∘ x) ∧ J = halfEnergy (k ∘ x)}

/-- An attained optimal value, with a lower bound even for general convergent inputs. -/
structure IsHalfEnergyValue (f h : State → State) (V : State → ℝ) : Prop where
  lower : ∀ x v, IsSolution (single f h) v x → Tendsto x atTop (𝓝 0) → LocallyL2 v →
    ENNReal.ofReal (V (x 0)) ≤ halfEnergy v
  attained : ∃ k : State → ℝ, ContDiff ℝ ⊤ k ∧ GAS (fun z => single f h z (k z)) ∧
    ∀ a, ∃ x, x 0 = a ∧ IsSolution (fun z _ => single f h z (k z)) (fun _ => 0) x ∧
      LocallyL2 (k ∘ x) ∧ halfEnergy (k ∘ x) = ENNReal.ofReal (V a)

/-- Verification yields the infimum of the costs in the original optimal control problems. -/
theorem IsHalfEnergyValue.eq_sInf {f h : State → State} {V : State → ℝ}
    (hV : IsHalfEnergyValue f h V) (a : State) :
    ENNReal.ofReal (V a) = sInf (stabilizationCosts f h a) := by
  obtain ⟨k, _, hg, hk⟩ := hV.attained
  obtain ⟨x, hx₀, hx, hl, hcost⟩ := hk a
  apply le_antisymm
  · apply le_sInf
    rintro J ⟨k', x', hG, h₀, hsol, hl2, rfl⟩
    have hsol' : IsSolution (single f h) (k' ∘ x') x' := ⟨hsol.ac, hsol.equation⟩
    simpa only [h₀] using hV.lower x' (k' ∘ x') hsol' (hG.attractive x' hsol) hl2
  · exact sInf_le ⟨k, x, hg, hx₀, hx, hl, hcost.symm⟩

/-- Integrate the completion of squares along any solution of a single-input system. -/
private theorem integrated_hjb {f h : State → State} {V : State → ℝ}
    (hV : ContDiff ℝ ⊤ V) (hH : HJB f h V)
    {x : ℝ → State} {v : ℝ → ℝ} (hx : IsSolution (single f h) v x) (hv : LocallyL2 v)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in 0..T, (v t + fderiv ℝ V (x t) (h (x t))) ^ 2 / 2) =
      V (x T) - V (x 0) + halfEnergyOn v T := by
  have hac := ac_comp_smooth (hx.ac T hT) (hV.of_le (show 1 ≤ ⊤ from le_top))
  have hid : (∫ t in 0..T, (v t + fderiv ℝ V (x t) (h (x t))) ^ 2 / 2) =
      ∫ t in 0..T, deriv (V ∘ x) t + v t ^ 2 / 2 := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hx.equation T hT] with t ht hmem
    have hz := ((hV.differentiable (by simp) (x t)).hasFDerivAt)
      |>.comp_hasDerivAt t (ht (uIoc_subset_uIcc hmem))
    rw [hz.deriv, single, map_add, map_smul, smul_eq_mul]
    have he := hH (x t)
    linear_combination -he
  rw [hid, intervalIntegral.integral_add hac.intervalIntegrable_deriv
    (halfEnergyOn_integrable hv hT), hac.integral_deriv_eq_sub]
  rfl

/-- HJB verification with a smooth stabilizing law that attains the square's zero. -/
theorem verify_energy_value {f h : State → State} {V k : State → ℝ}
    (hV : ContDiff ℝ ⊤ V) (h₀ : V 0 = 0) (hH : HJB f h V)
    (hk : ContDiff ℝ ⊤ k) (hkopt : ∀ z, k z = -fderiv ℝ V z (h z))
    (hg : GAS (fun z => single f h z (k z))) : IsHalfEnergyValue f h V := by
  constructor
  · intro x v hx hl hv
    have hlim := (hV.continuous.tendsto 0).comp hl
    have hleft : Tendsto (fun T => ENNReal.ofReal (V (x 0) - V (x T))) atTop
        (𝓝 (ENNReal.ofReal (V (x 0)))) := by
      simpa only [Function.comp_def, h₀, sub_zero] using
        ENNReal.tendsto_ofReal (tendsto_const_nhds.sub hlim)
    apply le_of_tendsto_of_tendsto hleft (halfEnergy_tendsto hv)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have he := integrated_hjb hV hH hx hv hT
    have hn := intervalIntegral.integral_nonneg_of_forall (μ := volume) hT
      (f := fun t => (v t + fderiv ℝ V (x t) (h (x t))) ^ 2 / 2) (fun _ => by positivity)
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · refine ⟨k, hk, hg, ?_⟩
    intro a
    obtain ⟨x, hx₀, hx, _⟩ := hg.globalFlow a
    have hv := solution_output_locallyL2 hx hk.continuous
    have hsol : IsSolution (single f h) (k ∘ x) x := ⟨hx.ac, hx.equation⟩
    refine ⟨x, hx₀, hx, hv, ?_⟩
    have hlim := (hV.continuous.tendsto 0).comp (hg.attractive x hx)
    have hleft : Tendsto (fun T => ENNReal.ofReal (V a - V (x T))) atTop
        (𝓝 (ENNReal.ofReal (V a))) := by
      simpa only [Function.comp_def, h₀, sub_zero] using
        ENNReal.tendsto_ofReal (tendsto_const_nhds.sub hlim)
    apply tendsto_nhds_unique (halfEnergy_tendsto hv)
    apply hleft.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have he := integrated_hjb hV hH hsol hv hT
    simp only [Function.comp_apply, hkopt, neg_add_cancel, zero_pow (by decide : 2 ≠ 0),
      zero_div, intervalIntegral.integral_zero, hx₀] at he
    exact congrArg ENNReal.ofReal (by linarith)

/-- The quadratic storage and value candidates share this diagonal form. -/
def quadratic (a b : ℝ) (x : State) : ℝ := a * x.1 ^ 2 + b * x.2 ^ 2

theorem contDiff_quadratic (a b : ℝ) : ContDiff ℝ ⊤ (quadratic a b) := by
  unfold quadratic
  fun_prop

theorem quadratic_fderiv (a b : ℝ) (x v : State) :
    fderiv ℝ (quadratic a b) x v = 2 * a * x.1 * v.1 + 2 * b * x.2 * v.2 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hline
  have h₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hline
  have h := ((h₁.pow 2).const_mul a).add ((h₂.pow 2).const_mul b)
  have hK : HasDerivAt (quadratic a b ∘ fun t : ℝ => x + t • v)
      (2 * a * x.1 * v.1 + 2 * b * x.2 * v.2) 0 := by
    convert h using 1 <;> first
    | (funext t; simp [quadratic])
    | (simp; ring)
  have hQ := ((contDiff_quadratic a b).differentiable (by simp) (x + (0 : ℝ) • v)).hasFDerivAt
  simpa only [zero_smul, add_zero] using (hQ.comp_hasDerivAt 0 hline).unique hK

/-- Each linear-quadratic value is pulled back as a scalar function. -/
def Vc : State → ℝ := quadratic 3 (3/4) ∘ phi
def Vd : State → ℝ := quadratic 3 3 ∘ phi

theorem contDiff_Vc : ContDiff ℝ ⊤ Vc := (contDiff_quadratic _ _).comp contDiff_phi
theorem contDiff_Vd : ContDiff ℝ ⊤ Vd := (contDiff_quadratic _ _).comp contDiff_phi

@[simp] theorem Vc_zero : Vc 0 = 0 := by simp [Vc, quadratic]
@[simp] theorem Vd_zero : Vd 0 = 0 := by simp [Vd, quadratic]

theorem Vc_positive : PositiveDefinite Vc := by
  refine ⟨Vc_zero, ?_⟩
  intro z hz
  have hr := radiusSq_pos (show phi z ≠ 0 from fun h => hz (phi_bijective.1 (h.trans phi_zero.symm)))
  unfold radiusSq at hr
  unfold Vc quadratic
  dsimp
  nlinarith [sq_nonneg (phi z).1, sq_nonneg (phi z).2]

theorem Vd_radius (z : State) : Vd z = 3 * radiusSq z := by
  rw [← radiusSq_phi z]
  unfold Vd quadratic radiusSq
  dsimp
  ring

theorem Vd_positive : PositiveDefinite Vd := by
  refine ⟨Vd_zero, ?_⟩
  intro z hz
  rw [Vd_radius]
  have := radiusSq_pos hz
  positivity

private theorem quadratic_pull_fderiv (a b : ℝ) (z : State) (F : State → State) :
    fderiv ℝ (quadratic a b ∘ phi) z (pullField F z) =
      fderiv ℝ (quadratic a b) (phi z) (F (phi z)) := by
  have h₁ := ((contDiff_quadratic a b).differentiable (by simp) (phi z)).hasFDerivAt
  have h₂ := (contDiff_phi.differentiable (by simp) z).hasFDerivAt
  rw [(h₁.comp z h₂).fderiv, ContinuousLinearMap.comp_apply, pullField, dphi_dpsi]

theorem Vc_hjb : HJB exampleSystem.f exampleSystem.g Vc := by
  intro z
  change fderiv ℝ (quadratic 3 (3/4) ∘ phi) z (pullField drift z) -
    (fderiv ℝ (quadratic 3 (3/4) ∘ phi) z (pullField (fun _ => controlDir) z)) ^ 2 / 2 = 0
  simp only [quadratic_pull_fderiv, quadratic_fderiv, drift, controlDir]
  ring

theorem Vd_hjb : HJB exampleSystem.f exampleSystem.p Vd := by
  intro z
  change fderiv ℝ (quadratic 3 3 ∘ phi) z (pullField drift z) -
    (fderiv ℝ (quadratic 3 3 ∘ phi) z (pullField (fun _ => disturbanceDir) z)) ^ 2 / 2 = 0
  simp only [quadratic_pull_fderiv, quadratic_fderiv, drift, disturbanceDir]
  ring

theorem Vc_is_value : IsHalfEnergyValue exampleSystem.f exampleSystem.g Vc := by
  refine verify_energy_value contDiff_Vc Vc_zero Vc_hjb
    (contDiff_controlLaw.comp contDiff_phi) ?_ example_control_gas
  intro z
  change controlLaw (phi z) =
    -fderiv ℝ (quadratic 3 (3/4) ∘ phi) z (pullField (fun _ => controlDir) z)
  rw [quadratic_pull_fderiv, quadratic_fderiv]
  simp [controlLaw, controlDir]
  ring

theorem Vd_is_value : IsHalfEnergyValue exampleSystem.f exampleSystem.p Vd := by
  refine verify_energy_value contDiff_Vd Vd_zero Vd_hjb
    (contDiff_disturbanceLaw.comp contDiff_phi) ?_ example_disturbance_gas
  intro z
  change disturbanceLaw (phi z) =
    -fderiv ℝ (quadratic 3 3 ∘ phi) z (pullField (fun _ => disturbanceDir) z)
  rw [quadratic_pull_fderiv, quadratic_fderiv]
  simp [disturbanceLaw, disturbanceDir]
  ring

end

end AttenuationCounterexample
