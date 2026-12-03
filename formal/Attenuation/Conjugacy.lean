module

public import Attenuation.Gain
public import Attenuation.Radial

/-! Coordinate invariance of gains and stabilization costs in the planar solution model. -/

@[expose] public section

namespace AttenuationCounterexample

open Set

noncomputable section

/-- A global planar coordinate change fixing zero, with a continuously differentiable inverse. -/
structure C1CoordinateChange where
  toFun : State → State
  invFun : State → State
  left_inv : Function.LeftInverse invFun toFun
  right_inv : Function.RightInverse invFun toFun
  map_zero : toFun 0 = 0
  contDiff_toFun : ContDiff ℝ 1 toFun
  contDiff_invFun : ContDiff ℝ 1 invFun

namespace C1CoordinateChange

@[simp] theorem invFun_toFun (e : C1CoordinateChange) (z : State) :
    e.invFun (e.toFun z) = z := e.left_inv z

@[simp] theorem toFun_invFun (e : C1CoordinateChange) (x : State) :
    e.toFun (e.invFun x) = x := e.right_inv x

theorem inverse_zero (e : C1CoordinateChange) : e.invFun 0 = 0 := by
  simpa only [e.map_zero] using e.left_inv 0

/-- Exchange the source and target coordinates. -/
def symm (e : C1CoordinateChange) : C1CoordinateChange :=
  ⟨e.invFun, e.toFun, e.right_inv, e.left_inv, e.inverse_zero,
    e.contDiff_invFun, e.contDiff_toFun⟩

@[simp] theorem symm_toFun (e : C1CoordinateChange) : e.symm.toFun = e.invFun := rfl

/-- Pull back a vector field by the derivative of the inverse coordinate map. -/
def pullField (e : C1CoordinateChange) (F : State → State) (z : State) : State :=
  fderiv ℝ e.invFun (e.toFun z) (F (e.toFun z))

/-- Pull back the drift and both scalar input directions of the same system. -/
def pullSystem (e : C1CoordinateChange) (s : ControlSystem) : ControlSystem :=
  ⟨e.pullField s.f, e.pullField s.g, e.pullField s.p⟩

private theorem differential_inverse (e : C1CoordinateChange) (z v : State) :
    fderiv ℝ e.toFun z (fderiv ℝ e.invFun (e.toFun z) v) = v := by
  have hto :=
    (e.contDiff_toFun.differentiable (by decide) (e.invFun (e.toFun z))).hasFDerivAt
  have hinv := (e.contDiff_invFun.differentiable (by decide) (e.toFun z)).hasFDerivAt
  have h := hto.comp (e.toFun z) hinv
  rw [show e.toFun ∘ e.invFun = id from funext e.right_inv, e.left_inv] at h
  exact DFunLike.congr_fun (h.unique (hasFDerivAt_id (e.toFun z))) v

@[simp] private theorem symm_pullField (e : C1CoordinateChange) (F : State → State) :
    e.symm.pullField (e.pullField F) = F := by
  funext x
  change fderiv ℝ e.toFun (e.invFun x)
    (fderiv ℝ e.invFun (e.toFun (e.invFun x)) (F (e.toFun (e.invFun x)))) = F x
  simpa only [toFun_invFun] using e.differential_inverse (e.invFun x) (F x)

@[simp] theorem symm_pullSystem (e : C1CoordinateChange) (s : ControlSystem) :
    e.symm.pullSystem (e.pullSystem s) = s := by
  cases s
  simp only [pullSystem, symm_pullField]

theorem pullSystem_dynamics (e : C1CoordinateChange) (s : ControlSystem)
    (z : State) (u w : ℝ) :
    (e.pullSystem s).dynamics z u w =
      fderiv ℝ e.invFun (e.toFun z) (s.dynamics (e.toFun z) u w) := by
  simp [ControlSystem.dynamics, pullSystem, pullField]

private theorem pull_single (e : C1CoordinateChange) (f h : State → State)
    (z : State) (u : ℝ) :
    single (e.pullField f) (e.pullField h) z u =
      fderiv ℝ e.invFun (e.toFun z) (single f h (e.toFun z) u) := by
  simp [single, pullField]

/-- Transport actual forward Carathéodory solutions in either direction. -/
private theorem solution_maps (e : C1CoordinateChange) {F G : State → ℝ → State}
    (h : ∀ z u, F z u = fderiv ℝ e.invFun (e.toFun z) (G (e.toFun z) u))
    (w : ℝ → ℝ) :
    (∀ x, IsSolution F w x → IsSolution G w (e.toFun ∘ x)) ∧
    (∀ x, IsSolution G w x → IsSolution F w (e.invFun ∘ x)) := by
  constructor
  · intro x hx
    exact hx.map e.contDiff_toFun (fun z u => by rw [h, e.differential_inverse])
  · intro x hx
    exact hx.map e.contDiff_invFun (fun z u => by rw [h, e.right_inv])

private theorem transport_gas (e : C1CoordinateChange) {F G : State → State}
    (h : ∀ z, F z = fderiv ℝ e.invFun (e.toFun z) (G (e.toFun z))) (hg : GAS G) :
    GAS F := by
  have hF : F 0 = 0 := by rw [h, e.map_zero, hg.equilibrium, _root_.map_zero]
  obtain ⟨he, hd⟩ := e.solution_maps
    (F := fun z _ => F z) (G := fun x _ => G x) (fun z _ => h z) (fun _ => 0)
  exact GAS.of_conjugate e.left_inv e.map_zero hF
    e.contDiff_toFun.continuous e.contDiff_invFun.continuous he hd hg

/-- Reversing the drift commutes with pullback, so antistability transfers both ways. -/
theorem reverse_gas_iff (e : C1CoordinateChange) (s : ControlSystem) :
    GAS (fun z => -(e.pullSystem s).f z) ↔ GAS (fun x => -s.f x) := by
  have pull (d : C1CoordinateChange) (f : State → State) (h : GAS (fun x => -f x)) :
      GAS (fun z => -d.pullField f z) :=
    d.transport_gas
      (G := fun x => -f x)
      (fun z => ((fderiv ℝ d.invFun (d.toFun z)).map_neg (f (d.toFun z))).symm) h
  constructor
  · intro h
    simpa only [pullSystem, symm_pullField] using pull e.symm (e.pullField s.f) h
  · exact pull e s.f

private theorem feasible_pullback (e : C1CoordinateChange) {s : ControlSystem} {c : ℝ}
    (hc : AchievesSquaredGain s c) : AchievesSquaredGain (e.pullSystem s) c := by
  obtain ⟨hpos, k, hk₀, hg, hb⟩ := hc
  have heq (z : State) (w : ℝ) :
      (e.pullSystem s).dynamics z (k (e.toFun z)) w =
        fderiv ℝ e.invFun (e.toFun z) (s.dynamics (e.toFun z) (k (e.toFun z)) w) :=
    e.pullSystem_dynamics s z (k (e.toFun z)) w
  refine ⟨hpos, k ∘ e.toFun, by simp only [Function.comp_apply, e.map_zero, hk₀],
    e.transport_gas (G := fun x => s.dynamics x (k x) 0) (fun z => heq z 0) hg, ?_⟩
  intro w hw
  obtain ⟨flow, bound⟩ := hb w hw
  obtain ⟨he, hd⟩ := e.solution_maps
    (F := fun z v => (e.pullSystem s).dynamics z (k (e.toFun z)) v)
    (G := fun x v => s.dynamics x (k x) v) heq w
  refine ⟨HasGlobalFlowFor.of_conjugate e.left_inv he hd flow, ?_⟩
  intro z hz₀ hz
  exact bound (e.toFun ∘ z) (by simp only [Function.comp_apply, hz₀, e.map_zero]) (he z hz)

/-- The actual finite-horizon squared gain estimate survives either coordinate change. -/
theorem achievesSquaredGain_iff (e : C1CoordinateChange) (s : ControlSystem) (c : ℝ) :
    AchievesSquaredGain (e.pullSystem s) c ↔ AchievesSquaredGain s c := by
  constructor
  · intro h
    simpa only [symm_pullSystem] using e.symm.feasible_pullback h
  · exact e.feasible_pullback

/-- Equality of all feasible squared levels, rather than an estimate for a single feedback. -/
theorem squaredGainLevels_eq (e : C1CoordinateChange) (s : ControlSystem) :
    squaredGainLevels (e.pullSystem s) = squaredGainLevels s := by
  ext c
  exact e.achievesSquaredGain_iff s c

/-- The same invariance in the original positive gain-level convention. -/
theorem gainLevels_eq (e : C1CoordinateChange) (s : ControlSystem) :
    gainLevels (e.pullSystem s) = gainLevels s := by
  ext γ
  exact and_congr_right (fun _ => e.achievesSquaredGain_iff s (γ ^ 2))

theorem optimumSquaredGain_eq (e : C1CoordinateChange) (s : ControlSystem) :
    optimumSquaredGain (e.pullSystem s) = optimumSquaredGain s :=
  congrArg sInf (e.squaredGainLevels_eq s)

private theorem costs_subset (e : C1CoordinateChange) (f h : State → State) (a : State) :
    stabilizationCosts f h (e.toFun a) ⊆
      stabilizationCosts (e.pullField f) (e.pullField h) a := by
  rintro J ⟨k, x, hg, hx₀, hx, hu, hJ⟩
  have heq (z : State) := e.pull_single f h z (k (e.toFun z))
  have hout : (k ∘ e.toFun) ∘ (e.invFun ∘ x) = k ∘ x := by
    funext t
    simp only [Function.comp_apply, toFun_invFun]
  obtain ⟨_, hd⟩ := e.solution_maps
    (F := fun z _ => single (e.pullField f) (e.pullField h) z (k (e.toFun z)))
    (G := fun y _ => single f h y (k y)) (fun z _ => heq z) (fun _ => 0)
  refine ⟨k ∘ e.toFun, e.invFun ∘ x,
    e.transport_gas (G := fun y => single f h y (k y)) heq hg,
    by simp only [Function.comp_apply, hx₀, invFun_toFun], hd x hx, ?_, ?_⟩
  · simpa only [hout] using hu
  · simpa only [hout] using hJ

/-- All achievable single-channel stabilization costs, including infinite costs, pull back. -/
theorem stabilizationCosts_eq (e : C1CoordinateChange) (f h : State → State) (a : State) :
    stabilizationCosts (e.pullField f) (e.pullField h) a =
      stabilizationCosts f h (e.toFun a) := by
  apply Subset.antisymm _ (e.costs_subset f h a)
  simpa only [symm_toFun, invFun_toFun, symm_pullField] using
    e.symm.costs_subset (e.pullField f) (e.pullField h) (e.toFun a)

/-- The scalar value's Fréchet derivative is evaluated in the transported radial direction. -/
theorem radial_pullback (e : C1CoordinateChange) {V : State → ℝ}
    (hV : Differentiable ℝ V) (z : State) :
    radial (V ∘ e.toFun) z = fderiv ℝ V (e.toFun z) (fderiv ℝ e.toFun z z) := by
  unfold radial
  rw [((hV (e.toFun z)).hasFDerivAt.comp z
    (e.contDiff_toFun.differentiable (by decide) z).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply]

/-- A nonzero parallel multiplier cancels at a corresponding point. -/
theorem radialRatio_eq_of_radial (e : C1CoordinateChange) {U V : State → ℝ}
    (hU : Differentiable ℝ U) (hV : Differentiable ℝ V) {z : State} {a : ℝ}
    (ha : a ≠ 0) (hdir : fderiv ℝ e.toFun z z = a • e.toFun z) :
    radial (U ∘ e.toFun) z / radial (V ∘ e.toFun) z =
      radial U (e.toFun z) / radial V (e.toFun z) := by
  rw [e.radial_pullback hU, e.radial_pullback hV, hdir]
  simp only [map_smul, smul_eq_mul, mul_div_mul_left _ _ ha, radial]

private theorem toFun_ne_zero (e : C1CoordinateChange) {z : State} (hz : z ≠ 0) :
    e.toFun z ≠ 0 := by
  intro h
  exact hz (e.left_inv.injective (h.trans e.map_zero.symm))

/-- Parallel radial transport preserves the entire set of predictions in the conjecture. -/
theorem radialRatios_eq_of_radial (e : C1CoordinateChange) {U V : State → ℝ}
    (hU : Differentiable ℝ U) (hV : Differentiable ℝ V)
    (hdir : ∀ z ≠ 0, ∃ a : ℝ, a ≠ 0 ∧ fderiv ℝ e.toFun z z = a • e.toFun z) :
    radialRatios (U ∘ e.toFun) (V ∘ e.toFun) = radialRatios U V := by
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨a, ha, hv⟩ := hdir z hz
    exact ⟨e.toFun z, e.toFun_ne_zero hz, e.radialRatio_eq_of_radial hU hV ha hv⟩
  · rintro ⟨x, hx, rfl⟩
    have hz : e.invFun x ≠ 0 := e.symm.toFun_ne_zero hx
    obtain ⟨a, ha, hv⟩ := hdir (e.invFun x) hz
    refine ⟨e.invFun x, hz, ?_⟩
    simpa only [toFun_invFun] using (e.radialRatio_eq_of_radial hU hV ha hv).symm

/-- At a fixed point of a tangent shear, the radial quotient is affine in the shear parameter. -/
theorem radialRatio_of_tangent_shear (e : C1CoordinateChange) {U V : State → ℝ}
    (hU : Differentiable ℝ U) (hV : Differentiable ℝ V) {z ξ : State} {t : ℝ}
    (hz : e.toFun z = z) (hd : radial V z ≠ 0) (htan : fderiv ℝ V z ξ = 0)
    (hdir : fderiv ℝ e.toFun z z = z + (t * radial V z) • ξ) :
    radial (U ∘ e.toFun) z / radial (V ∘ e.toFun) z =
      radial U z / radial V z + t * fderiv ℝ U z ξ := by
  unfold radial at hd hdir ⊢
  change radial (U ∘ e.toFun) z / radial (V ∘ e.toFun) z = _
  simp only [e.radial_pullback hU, e.radial_pullback hV, hz, hdir, map_add, map_smul,
    smul_eq_mul, htan, mul_zero, add_zero]
  field_simp [hd]

end C1CoordinateChange

/-- The explicit counterexample is an instance of the general coordinate change. -/
def exampleCoordinateChange : C1CoordinateChange :=
  ⟨phi, psi, psi_phi, phi_psi, phi_zero, contDiff_phi.of_le le_top, contDiff_psi.of_le le_top⟩

theorem example_gainLevels_eq_linearSeed : gainLevels exampleSystem = gainLevels linearSeed :=
  exampleCoordinateChange.gainLevels_eq linearSeed

end

end AttenuationCounterexample
