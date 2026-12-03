module

public import Attenuation.LinearFlows

/-! The two-input linear seed, its stabilizers, and the nonlinear pullback. -/

@[expose] public section

namespace AttenuationCounterexample

open Set

noncomputable section

/-- Scalar control and disturbance channels in the source's equation (8). -/
structure ControlSystem where
  f : State → State
  g : State → State
  p : State → State

/-- The affine-in-input dynamics of equation (8). -/
def ControlSystem.dynamics (s : ControlSystem) (z : State) (u w : ℝ) : State :=
  s.f z + u • s.g z + w • s.p z

/-- A single-input stabilization problem. -/
def single (f h : State → State) (z : State) (v : ℝ) : State := f z + v • h z

/-- Drift of the linear seed. -/
def drift (x : State) : State := (3 * x.1 + 2 * x.2, 4 * x.1 + 3 * x.2)

/-- The control and disturbance directions of the seed. -/
def controlDir : State := (1, 2)
def disturbanceDir : State := (1, 1)

/-- The two-channel seed. -/
def linearSeed : ControlSystem := ⟨drift, fun _ => controlDir, fun _ => disturbanceDir⟩

/-- Minimizing laws for the two separate half-energy problems. -/
def controlLaw (x : State) : ℝ := -(6 * x.1 + 3 * x.2)
def disturbanceLaw (x : State) : ℝ := -(6 * x.1 + 6 * x.2)

/-- Feedback with squared gain at most 17/16. -/
def gainLaw (x : State) : ℝ := feedback x.1 x.2

theorem contDiff_controlLaw : ContDiff ℝ ⊤ controlLaw := by unfold controlLaw; fun_prop
theorem contDiff_disturbanceLaw : ContDiff ℝ ⊤ disturbanceLaw := by
  unfold disturbanceLaw
  fun_prop
theorem contDiff_gainLaw : ContDiff ℝ ⊤ gainLaw := by unfold gainLaw feedback; fun_prop

/-- Closed-loop matrices in the linear coordinates, including the reversed drift. -/
private def reverseMatrix : Matrix2 := ⟨-3, -2, -4, -3⟩
private def controlMatrix : Matrix2 := ⟨-3, -1, -8, -3⟩
private def disturbanceMatrix : Matrix2 := ⟨-3, -4, -2, -3⟩
private def gainMatrix : Matrix2 := ⟨-99, -(25/13), -200, -(63/13)⟩

private theorem gainMatrix_certificate :
    (∀ g w, LocallyL2 w → HasGlobalFlowFor (gainMatrix.affine g) w) ∧
      GAS (fun x => gainMatrix.affine 0 x 0) :=
  gainMatrix.globalFlow_and_gas (by norm_num [gainMatrix]) (by norm_num [gainMatrix])
    (by norm_num [gainMatrix]) (by norm_num [gainMatrix])

theorem reverse_gas : GAS (fun x => -drift x) := by
  have h := (reverseMatrix.globalFlow_and_gas (by norm_num [reverseMatrix])
    (by norm_num [reverseMatrix]) (by norm_num [reverseMatrix]) (by norm_num [reverseMatrix])).2
  convert h using 1
  funext x
  apply Prod.ext <;> simp [reverseMatrix, Matrix2.affine, drift] <;> ring

theorem control_gas : GAS (fun x => single drift (fun _ => controlDir) x (controlLaw x)) := by
  have h := (controlMatrix.globalFlow_and_gas (by norm_num [controlMatrix])
    (by norm_num [controlMatrix]) (by norm_num [controlMatrix]) (by norm_num [controlMatrix])).2
  convert h using 1
  funext x
  apply Prod.ext <;>
    simp [controlMatrix, Matrix2.affine, drift, single, controlDir, controlLaw, smul_eq_mul] <;> ring

theorem disturbance_gas :
    GAS (fun x => single drift (fun _ => disturbanceDir) x (disturbanceLaw x)) := by
  have h := (disturbanceMatrix.globalFlow_and_gas (by norm_num [disturbanceMatrix])
    (by norm_num [disturbanceMatrix]) (by norm_num [disturbanceMatrix])
    (by norm_num [disturbanceMatrix])).2
  convert h using 1
  funext x
  apply Prod.ext <;>
    simp [disturbanceMatrix, Matrix2.affine, drift, single, disturbanceDir, disturbanceLaw,
      smul_eq_mul] <;> ring

private theorem gain_dynamics (x : State) (w : ℝ) :
    linearSeed.dynamics x (gainLaw x) w = gainMatrix.affine disturbanceDir x w := by
  apply Prod.ext <;>
    simp [ControlSystem.dynamics, linearSeed, drift, gainLaw, feedback, controlDir,
      disturbanceDir, Matrix2.affine, gainMatrix, smul_eq_mul] <;> ring

theorem gain_gas : GAS (fun x => linearSeed.dynamics x (gainLaw x) 0) := by
  simp only [gain_dynamics]
  have h : (fun x => gainMatrix.affine disturbanceDir x 0) = fun x => gainMatrix.affine 0 x 0 := by
    funext x
    simp [Matrix2.affine]
  rw [h]
  exact gainMatrix_certificate.2

theorem gain_globalFlow {w : ℝ → ℝ} (hw : LocallyL2 w) :
    HasGlobalFlowFor (fun x v => linearSeed.dynamics x (gainLaw x) v) w := by
  simp only [gain_dynamics]
  exact gainMatrix_certificate.1 disturbanceDir w hw

/-- Pull a vector field back through the globally invertible state map. -/
def pullField (F : State → State) (z : State) : State :=
  fderiv ℝ psi (phi z) (F (phi z))

theorem contDiff_pullField {F : State → State} (hF : ContDiff ℝ ⊤ F) :
    ContDiff ℝ ⊤ (pullField F) := by
  exact ((contDiff_psi.fderiv_right (by simp)).comp contDiff_phi).clm_apply (hF.comp contDiff_phi)

/-- The explicit nonlinear counterexample to equation (34). -/
def exampleSystem : ControlSystem :=
  ⟨pullField drift, pullField (fun _ => controlDir), pullField (fun _ => disturbanceDir)⟩

theorem example_smooth :
    ContDiff ℝ ⊤ exampleSystem.f ∧ ContDiff ℝ ⊤ exampleSystem.g ∧ ContDiff ℝ ⊤ exampleSystem.p :=
  ⟨contDiff_pullField (by unfold drift; fun_prop), contDiff_pullField contDiff_const,
    contDiff_pullField contDiff_const⟩

theorem example_dynamics (z : State) (u w : ℝ) :
    exampleSystem.dynamics z u w =
      fderiv ℝ psi (phi z) (linearSeed.dynamics (phi z) u w) := by
  simp [ControlSystem.dynamics, exampleSystem, linearSeed, pullField]

theorem example_single (F H : State → State) (z : State) (v : ℝ) :
    single (pullField F) (pullField H) z v =
      fderiv ℝ psi (phi z) (single F H (phi z) v) := by
  simp [single, pullField]

/-- Solution correspondence in both directions, including measurable inputs. -/
theorem pullback_solution_maps {F G : State → ℝ → State}
    (h : ∀ z v, F z v = fderiv ℝ psi (phi z) (G (phi z) v)) (w : ℝ → ℝ) :
    (∀ x, IsSolution F w x → IsSolution G w (phi ∘ x)) ∧
    (∀ x, IsSolution G w x → IsSolution F w (psi ∘ x)) := by
  constructor
  · intro x hx
    exact hx.map (contDiff_phi.of_le le_top) (fun z v => by rw [h, dphi_dpsi])
  · intro x hx
    exact hx.map (contDiff_psi.of_le le_top) (fun z v => by rw [h, phi_psi])

/-- Global asymptotic stability is preserved by this pullback. -/
theorem pullback_gas {F G : State → State}
    (h : ∀ z, F z = fderiv ℝ psi (phi z) (G (phi z))) (hG : GAS G) : GAS F := by
  have hF : F 0 = 0 := by rw [h, phi_zero, hG.equilibrium, map_zero]
  obtain ⟨he, hd⟩ := pullback_solution_maps (F := fun z _ => F z) (G := fun z _ => G z)
    (fun z _ => h z) (fun _ => 0)
  exact GAS.of_conjugate psi_phi phi_zero hF contDiff_phi.continuous
    contDiff_psi.continuous he hd hG

theorem example_reverse_gas : GAS (fun z => -exampleSystem.f z) := by
  apply pullback_gas (G := fun x => -drift x) _ reverse_gas
  intro z
  exact ((fderiv ℝ psi (phi z)).map_neg (drift (phi z))).symm

theorem example_control_gas :
    GAS (fun z => single exampleSystem.f exampleSystem.g z (controlLaw (phi z))) :=
  pullback_gas (G := fun x => single drift (fun _ => controlDir) x (controlLaw x))
    (fun z => example_single drift (fun _ => controlDir) z (controlLaw (phi z))) control_gas

theorem example_disturbance_gas :
    GAS (fun z => single exampleSystem.f exampleSystem.p z (disturbanceLaw (phi z))) :=
  pullback_gas (G := fun x => single drift (fun _ => disturbanceDir) x (disturbanceLaw x))
    (fun z => example_single drift (fun _ => disturbanceDir) z (disturbanceLaw (phi z)))
    disturbance_gas

theorem example_gain_gas : GAS (fun z => exampleSystem.dynamics z (gainLaw (phi z)) 0) :=
  pullback_gas (fun z => example_dynamics z (gainLaw (phi z)) 0) gain_gas

theorem example_gain_globalFlow {w : ℝ → ℝ} (hw : LocallyL2 w) :
    HasGlobalFlowFor (fun z v => exampleSystem.dynamics z (gainLaw (phi z)) v) w := by
  obtain ⟨he, hd⟩ := pullback_solution_maps
    (F := fun z v => exampleSystem.dynamics z (gainLaw (phi z)) v)
    (G := fun x v => linearSeed.dynamics x (gainLaw x) v)
    (fun z v => example_dynamics z (gainLaw (phi z)) v) w
  exact HasGlobalFlowFor.of_conjugate psi_phi he hd (gain_globalFlow hw)

end

end AttenuationCounterexample
