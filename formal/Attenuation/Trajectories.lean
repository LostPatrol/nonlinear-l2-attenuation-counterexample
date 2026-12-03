module

public import Attenuation.Coordinates
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Forward Carathéodory solutions, global stability, and change of coordinates. -/

@[expose] public section

namespace AttenuationCounterexample

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

/-- Square integrability on every compact forward interval, with a.e. measurability. -/
def LocallyL2 (w : ℝ → ℝ) : Prop :=
  ∀ T : ℝ, 0 ≤ T → MemLp w 2 (volume.restrict (Icc 0 T))

theorem locallyL2_zero : LocallyL2 (fun _ => 0) := by
  intro T _
  exact MemLp.zero

/-- A globally square-integrable disturbance on the forward half-line is admissible. -/
theorem LocallyL2.of_memLp {w : ℝ → ℝ}
    (h : MemLp w 2 (volume.restrict (Ici 0))) : LocallyL2 w := by
  intro T _
  exact h.mono_measure (Measure.restrict_mono Icc_subset_Ici_self le_rfl)

theorem LocallyL2.intervalIntegrable {w : ℝ → ℝ} (h : LocallyL2 w)
    {T : ℝ} (hT : 0 ≤ T) : IntervalIntegrable w volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 ((h T hT).integrable (by norm_num))

theorem LocallyL2.intervalIntegrable_sq {w : ℝ → ℝ} (h : LocallyL2 w)
    {T : ℝ} (hT : 0 ≤ T) : IntervalIntegrable (fun t => w t ^ 2) volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 (h T hT).integrable_sq

/-- A forward solution is absolutely continuous on compact intervals and solves the ODE a.e. -/
structure IsSolution (F : State → ℝ → State) (w : ℝ → ℝ) (x : ℝ → State) : Prop where
  ac : ∀ T : ℝ, 0 ≤ T → AbsolutelyContinuousOnInterval x 0 T
  equation : ∀ T : ℝ, 0 ≤ T →
    ∀ᵐ t ∂volume, t ∈ uIcc 0 T → HasDerivAt x (F (x t) (w t)) t

/-- Existence for every initial condition and uniqueness on the forward half-line. -/
def HasGlobalFlowFor (F : State → ℝ → State) (w : ℝ → ℝ) : Prop :=
  ∀ a : State, ∃ x, x 0 = a ∧ IsSolution F w x ∧
    ∀ y, y 0 = a → IsSolution F w y → EqOn y x (Ici 0)

/-- GAS includes equilibrium, global well-posedness, Lyapunov stability and attraction. -/
structure GAS (F : State → State) : Prop where
  equilibrium : F 0 = 0
  globalFlow : HasGlobalFlowFor (fun x _ => F x) (fun _ => 0)
  stable : ∀ U ∈ 𝓝 (0 : State), ∃ V ∈ 𝓝 (0 : State),
    ∀ x, IsSolution (fun x _ => F x) (fun _ => 0) x →
      x 0 ∈ V → ∀ t : ℝ, 0 ≤ t → x t ∈ U
  attractive : ∀ x, IsSolution (fun x _ => F x) (fun _ => 0) x → Tendsto x atTop (𝓝 0)

/-- Smooth maps preserve absolute continuity on compact time intervals. -/
theorem ac_comp_smooth {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {s : ℝ → E} {f : E → G} {a b : ℝ}
    (hs : AbsolutelyContinuousOnInterval s a b) (hf : ContDiff ℝ 1 f) :
    AbsolutelyContinuousOnInterval (f ∘ s) a b := by
  obtain ⟨R, hR⟩ := (isCompact_uIcc.image_of_continuousOn hs.continuousOn).isBounded
    |>.subset_closedBall (0 : E)
  obtain ⟨K, hK⟩ := hf.contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_closedBall (0 : E) R) (isCompact_closedBall _ _)
  exact hK.comp_absolutelyContinuousOnInterval (fun _ ht => hR (mem_image_of_mem s ht)) hs

/-- Pairing two absolutely continuous coordinates gives an absolutely continuous state. -/
theorem ac_prod {f g : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t => (f t, g t)) a b := by
  have hl : ContDiff ℝ 1 (fun r : ℝ => (r, (0 : ℝ))) := by fun_prop
  have hr : ContDiff ℝ 1 (fun r : ℝ => ((0 : ℝ), r)) := by fun_prop
  simpa [Function.comp_def, Prod.mk_add_mk] using
    (ac_comp_smooth hf hl).fun_add (ac_comp_smooth hg hr)

/-- The fundamental theorem of calculus for a specified a.e. derivative. -/
theorem integral_eq_sub_of_ac {f g : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ t ∂volume, t ∈ uIcc a b → HasDerivAt f (g t) t) :
    (∫ t in a..b, g t) = f b - f a := by
  rw [← hf.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hd] with t ht hmem
  exact (ht (uIoc_subset_uIcc hmem)).deriv.symm

/-- The Carathéodory chain rule for a smooth map intertwining the two fields. -/
theorem IsSolution.map {F G : State → ℝ → State} {w : ℝ → ℝ} {x : ℝ → State}
    {f : State → State} (hx : IsSolution F w x) (hf : ContDiff ℝ 1 f)
    (hFG : ∀ z v, fderiv ℝ f z (F z v) = G (f z) v) :
    IsSolution G w (f ∘ x) where
  ac T hT := ac_comp_smooth (hx.ac T hT) hf
  equation T hT := by
    filter_upwards [hx.equation T hT] with t ht hmem
    have h := ((hf.differentiable (by decide) (x t)).hasFDerivAt).comp_hasDerivAt t (ht hmem)
    rwa [hFG] at h

/-- Existence and uniqueness transfer through mutually inverse solution maps. -/
theorem HasGlobalFlowFor.of_conjugate {F G : State → ℝ → State} {w : ℝ → ℝ}
    {e d : State → State} (hed : Function.LeftInverse d e)
    (hE : ∀ x, IsSolution F w x → IsSolution G w (e ∘ x))
    (hD : ∀ x, IsSolution G w x → IsSolution F w (d ∘ x))
    (h : HasGlobalFlowFor G w) : HasGlobalFlowFor F w := by
  intro a
  obtain ⟨x, hx₀, hx, hu⟩ := h (e a)
  refine ⟨d ∘ x, by rw [Function.comp_apply, hx₀]; exact hed a, hD x hx, ?_⟩
  intro y hy₀ hy t ht
  have hyq := hu (e ∘ y) (by simp [hy₀]) (hE y hy) ht
  exact (hed (y t)).symm.trans (congrArg d hyq)

/-- Stability and attraction transfer through smooth inverse coordinates fixing zero. -/
theorem GAS.of_conjugate {F G : State → State} {e d : State → State}
    (hed : Function.LeftInverse d e)
    (he₀ : e 0 = 0) (hF : F 0 = 0) (he : Continuous e) (hd : Continuous d)
    (hE : ∀ x, IsSolution (fun x _ => F x) (fun _ => 0) x →
      IsSolution (fun x _ => G x) (fun _ => 0) (e ∘ x))
    (hD : ∀ x, IsSolution (fun x _ => G x) (fun _ => 0) x →
      IsSolution (fun x _ => F x) (fun _ => 0) (d ∘ x))
    (h : GAS G) : GAS F := by
  have hd₀ : d 0 = 0 := by simpa only [he₀] using hed 0
  refine ⟨hF, HasGlobalFlowFor.of_conjugate hed hE hD h.globalFlow, ?_, ?_⟩
  · intro U hU
    have hUd : d ⁻¹' U ∈ 𝓝 (0 : State) := by
      apply hd.continuousAt.preimage_mem_nhds
      rwa [hd₀]
    obtain ⟨V, hV, hv⟩ := h.stable _ hUd
    refine ⟨e ⁻¹' V, he.continuousAt.preimage_mem_nhds (he₀.symm ▸ hV), ?_⟩
    intro x hx hx₀ t ht
    have hmem := hv (e ∘ x) (hE x hx) hx₀ t ht
    change d (e (x t)) ∈ U at hmem
    rwa [hed] at hmem
  · intro x hx
    have hlim := (show Tendsto d (𝓝 (0 : State)) (𝓝 (d 0)) from hd.continuousAt).comp
      (h.attractive (e ∘ x) (hE x hx))
    simpa only [Function.comp_def, hd₀, show ∀ z, d (e z) = z from hed] using hlim

end

end AttenuationCounterexample
