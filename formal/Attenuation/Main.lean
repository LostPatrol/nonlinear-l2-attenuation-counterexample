module

public import Attenuation.Gain
public import Attenuation.Radial

/-! A two-dimensional refutation of Middleton–Lau–Braslavsky, Conjecture 2, Eq. (34). -/

@[expose] public section

namespace AttenuationCounterexample

open Set
open scoped ENNReal

noncomputable section

/-- The source's hypotheses in dimension two, with real, well-defined extrema in (34). -/
structure Conjecture2Hypotheses (s : ControlSystem) (U V : State → ℝ) : Prop where
  smooth : ContDiff ℝ ⊤ s.f ∧ ContDiff ℝ ⊤ s.g ∧ ContDiff ℝ ⊤ s.p
  reverseGAS : GAS (fun z => -s.f z)
  smoothValues : ContDiff ℝ ⊤ U ∧ ContDiff ℝ ⊤ V
  positiveValues : PositiveDefinite U ∧ PositiveDefinite V
  controlHJB : HJB s.f s.g U
  disturbanceHJB : HJB s.f s.p V
  controlValue : ∀ z, ENNReal.ofReal (U z) = sInf (stabilizationCosts s.f s.g z)
  disturbanceValue : ∀ z, ENNReal.ofReal (V z) = sInf (stabilizationCosts s.f s.p z)
  gainsExist : (squaredGainLevels s).Nonempty
  denominatorNonzero : ∀ z ≠ 0, radial V z ≠ 0
  ratiosBddAbove : BddAbove (radialRatios U V)

/-- Dimension two of the universal equality in equation (34). -/
def Conjecture2 : Prop :=
  ∀ s U V, Conjecture2Hypotheses s U V →
    (sInf (gainLevels s)) ^ 2 = sSup (radialRatios U V)

/-- The conjecture would bound every nonzero-state ratio by every feasible squared gain. -/
theorem Conjecture2.pointwise (h : Conjecture2) {s : ControlSystem} {U V : State → ℝ}
    (hs : Conjecture2Hypotheses s U V) {c : ℝ} (hc : AchievesSquaredGain s c)
    {z : State} (hz : z ≠ 0) : radial U z / radial V z ≤ c := by
  calc
    _ ≤ sSup (radialRatios U V) := le_csSup hs.ratiosBddAbove ⟨z, hz, rfl⟩
    _ = (sInf (gainLevels s)) ^ 2 := (h s U V hs).symm
    _ = optimumSquaredGain s := (optimumSquaredGain_eq_sq s hs.gainsExist).symm
    _ ≤ c := csInf_le (squaredGainLevels_bddBelow s) hc

theorem example_hypotheses : Conjecture2Hypotheses exampleSystem Vc Vd where
  smooth := example_smooth
  reverseGAS := example_reverse_gas
  smoothValues := ⟨contDiff_Vc, contDiff_Vd⟩
  positiveValues := ⟨Vc_positive, Vd_positive⟩
  controlHJB := Vc_hjb
  disturbanceHJB := Vd_hjb
  controlValue := Vc_is_value.eq_sInf
  disturbanceValue := Vd_is_value.eq_sInf
  gainsExist := example_gain_nonempty
  denominatorNonzero _ hz := (radial_Vd_pos hz).ne'
  ratiosBddAbove := example_radial_bddAbove

/-- The achievable bound is strictly below the exact supremum asserted in (34). -/
theorem example_strict_separation :
    (sInf (gainLevels exampleSystem)) ^ 2 ≤ (17/16 : ℝ) ∧
    (17/16 : ℝ) < (35/32 : ℝ) ∧
    sSup (radialRatios Vc Vd) = (35/32 : ℝ) := by
  exact ⟨optimumSquaredGain_eq_sq _ example_gain_nonempty ▸ example_optimum_le,
    by norm_num, example_radial_sup⟩

/-- Equation (34) fails already for a smooth scalar-input system on the plane. -/
theorem middletonLauBraslavsky_conjecture2_false : ¬ Conjecture2 := by
  intro h
  have he := h exampleSystem Vc Vd example_hypotheses
  obtain ⟨hb, hs, hr⟩ := example_strict_separation
  rw [he, hr] at hb
  exact (not_lt_of_ge hb) hs

end

#print axioms example_hypotheses
#print axioms example_strict_separation
#print axioms middletonLauBraslavsky_conjecture2_false

end AttenuationCounterexample
