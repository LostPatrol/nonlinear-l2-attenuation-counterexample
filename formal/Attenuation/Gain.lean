module

public import Attenuation.Energy

/-! Zero-state finite-horizon attenuation and the squared-gain convention. -/

@[expose] public section

namespace AttenuationCounterexample

open Set MeasureTheory

noncomputable section

/-- Squared energy on a finite horizon. -/
def squaredEnergyOn (v : ℝ → ℝ) (T : ℝ) : ℝ := ∫ t in 0..T, v t ^ 2

/-- A positive squared bound is achieved by a well-posed stabilizing state feedback. -/
def AchievesSquaredGain (s : ControlSystem) (c : ℝ) : Prop :=
  0 < c ∧ ∃ k : State → ℝ, k 0 = 0 ∧ GAS (fun z => s.dynamics z (k z) 0) ∧
    ∀ w, LocallyL2 w →
      HasGlobalFlowFor (fun z v => s.dynamics z (k z) v) w ∧
      ∀ x, x 0 = 0 → IsSolution (fun z v => s.dynamics z (k z) v) w x →
        LocallyL2 (k ∘ x) ∧ ∀ T, 0 ≤ T →
          squaredEnergyOn (k ∘ x) T ≤ c * squaredEnergyOn w T

/-- Positive gain levels in the convention of (1), and their optimal squared level. -/
def gainLevels (s : ControlSystem) : Set ℝ := {γ | 0 < γ ∧ AchievesSquaredGain s (γ^2)}
def squaredGainLevels (s : ControlSystem) : Set ℝ := {c | AchievesSquaredGain s c}
def optimumSquaredGain (s : ControlSystem) : ℝ := sInf (squaredGainLevels s)

theorem squaredGainLevels_bddBelow (s : ControlSystem) : BddBelow (squaredGainLevels s) :=
  ⟨0, fun _ h => h.1.le⟩

/-- Squaring the gain infimum gives the infimum of squared gain levels. -/
theorem optimumSquaredGain_eq_sq (s : ControlSystem) (h : (squaredGainLevels s).Nonempty) :
    optimumSquaredGain s = (sInf (gainLevels s)) ^ 2 := by
  have himage : squaredGainLevels s = (fun γ : ℝ => γ^2) '' gainLevels s := by
    ext c
    constructor
    · intro hc
      have hc' : 0 < c := hc.1
      have he := Real.sq_sqrt hc'.le
      exact ⟨Real.sqrt c, ⟨Real.sqrt_pos.2 hc', he.symm ▸ hc⟩, he⟩
    · rintro ⟨γ, hγ, rfl⟩
      exact hγ.2
  have hn : (gainLevels s).Nonempty := by
    obtain ⟨c, hc⟩ := h
    rw [himage] at hc
    obtain ⟨γ, hγ, _⟩ := hc
    exact ⟨γ, hγ⟩
  have hb : BddBelow (gainLevels s) := ⟨0, fun _ hγ => hγ.1.le⟩
  have h0g : 0 ≤ sInf (gainLevels s) := le_csInf hn (fun _ hγ => hγ.1.le)
  have h0s : 0 ≤ optimumSquaredGain s := le_csInf h (fun _ hc => hc.1.le)
  apply le_antisymm
  · have hr : Real.sqrt (optimumSquaredGain s) ≤ sInf (gainLevels s) := by
      apply le_csInf hn
      intro γ hγ
      have hγ' : 0 < γ := hγ.1
      have hle : optimumSquaredGain s ≤ γ^2 := csInf_le (squaredGainLevels_bddBelow s) hγ.2
      simpa only [Real.sqrt_sq hγ'.le] using Real.sqrt_le_sqrt hle
    rw [← Real.sq_sqrt h0s]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hr _
  · apply le_csInf h
    intro c hc
    rw [himage] at hc
    obtain ⟨γ, hγ, rfl⟩ := hc
    exact pow_le_pow_left₀ h0g (csInf_le hb hγ) _

/-- A nonnegative storage for the linear gain controller. -/
private def W : State → ℝ := quadratic 102 (51/26)

private theorem storage_nonneg (x : State) : 0 ≤ W x := by
  unfold W quadratic
  positivity

/-- Dissipation integrated along every linear closed-loop trajectory. -/
theorem linear_gain_bound {w : ℝ → ℝ} (hw : LocallyL2 w)
    {x : ℝ → State} (hx₀ : x 0 = 0)
    (hx : IsSolution (fun z v => linearSeed.dynamics z (gainLaw z) v) w x)
    {T : ℝ} (hT : 0 ≤ T) :
    squaredEnergyOn (gainLaw ∘ x) T ≤ (17/16 : ℝ) * squaredEnergyOn w T := by
  have hW : ContDiff ℝ ⊤ W := contDiff_quadratic _ _
  have hAC := ac_comp_smooth (hx.ac T hT) (hW.of_le (show 1 ≤ ⊤ from le_top))
  have hu := (solution_output_locallyL2 hx contDiff_gainLaw.continuous).intervalIntegrable_sq hT
  have hv := hw.intervalIntegrable_sq hT
  have hdom : (fun t => deriv (W ∘ x) t + (gainLaw ∘ x) t ^ 2) ≤ᵐ[volume.restrict (Icc 0 T)]
      (fun t => (17/16 : ℝ) * w t ^ 2) := by
    apply (ae_restrict_iff' measurableSet_Icc).2
    filter_upwards [hx.equation T hT] with t ht hmem
    have hd := ((hW.differentiable (by simp) (x t)).hasFDerivAt)
      |>.comp_hasDerivAt t (ht (uIcc_of_le hT ▸ hmem))
    change deriv (W ∘ x) t + (gainLaw (x t)) ^ 2 ≤ (17/16 : ℝ) * w t ^ 2
    rw [hd.deriv, W, quadratic_fderiv]
    have h := sub_nonpos.1 (dissipation_inequality (x t).1 (x t).2 (w t))
    simp [ControlSystem.dynamics, linearSeed, drift, controlDir, disturbanceDir, gainLaw,
      smul_eq_mul]
    linarith only [h]
  have h := intervalIntegral.integral_mono_ae_restrict hT
    (hAC.intervalIntegrable_deriv.add hu) (hv.const_mul _) hdom
  rw [intervalIntegral.integral_add hAC.intervalIntegrable_deriv hu,
    hAC.integral_deriv_eq_sub, intervalIntegral.integral_const_mul] at h
  have h0 : W (x 0) = 0 := by simp [hx₀, W, quadratic]
  simp only [Function.comp_apply, h0, sub_zero] at h
  exact le_trans (le_add_of_nonneg_left (storage_nonneg (x T))) h

/-- The smooth static feedback in the nonlinear coordinates. -/
def gainFeedback : State → ℝ := gainLaw ∘ phi

theorem gainFeedback_smooth : ContDiff ℝ ⊤ gainFeedback := contDiff_gainLaw.comp contDiff_phi

theorem gain17_16_achievable : AchievesSquaredGain exampleSystem (17/16 : ℝ) := by
  refine ⟨by norm_num, gainFeedback, by simp [gainFeedback, gainLaw, feedback], example_gain_gas, ?_⟩
  intro w hw
  refine ⟨example_gain_globalFlow hw, ?_⟩
  intro z hz₀ hz
  refine ⟨solution_output_locallyL2 hz gainFeedback_smooth.continuous, ?_⟩
  intro T hT
  have hsol := (pullback_solution_maps
    (F := fun z v => exampleSystem.dynamics z (gainFeedback z) v)
    (G := fun x v => linearSeed.dynamics x (gainLaw x) v)
    (fun z v => example_dynamics z (gainFeedback z) v) w).1 z hz
  exact linear_gain_bound hw (by simp [hz₀]) hsol hT

theorem example_gain_nonempty : (squaredGainLevels exampleSystem).Nonempty :=
  ⟨17/16, gain17_16_achievable⟩

theorem example_optimum_le : optimumSquaredGain exampleSystem ≤ (17/16 : ℝ) :=
  csInf_le (squaredGainLevels_bddBelow _) gain17_16_achievable

end

end AttenuationCounterexample
