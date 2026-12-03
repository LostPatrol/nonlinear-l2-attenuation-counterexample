module

public import Attenuation.Trajectories
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! Explicit global linear flows via two scalar integrating factors. -/

@[expose] public section

namespace AttenuationCounterexample

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

/-- Variation of constants for one scalar mode. -/
private def scalarFlow (lam b a : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (lam * t) * (a + ∫ s in 0..t, w s * (Real.exp (-lam * s) * b))

/-- Exponentials of a fixed real multiple have the usual derivative. -/
private theorem expMode_deriv (lam t : ℝ) :
    HasDerivAt (fun s => Real.exp (lam * s)) (lam * Real.exp (lam * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul lam).exp

private theorem expMode_ac (lam a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun t => Real.exp (lam * t)) a b := by
  have h : ContDiff ℝ 1 (fun t => Real.exp (lam * t)) := by fun_prop
  exact h.contDiffOn.absolutelyContinuousOnInterval

private theorem forcing_integrable (lam b : ℝ) {w : ℝ → ℝ} (hw : LocallyL2 w)
    {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun s => w s * (Real.exp (-lam * s) * b)) volume 0 T :=
  (hw.intervalIntegrable hT).mul_continuousOn
    (show Continuous (fun s => Real.exp (-lam * s) * b) by fun_prop).continuousOn

private theorem scalarFlow_ac (lam b a : ℝ) {w : ℝ → ℝ} (hw : LocallyL2 w)
    {T : ℝ} (hT : 0 ≤ T) : AbsolutelyContinuousOnInterval (scalarFlow lam b a w) 0 T := by
  have ha : AbsolutelyContinuousOnInterval (fun _ : ℝ => a) 0 T :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => a)).contDiffOn.absolutelyContinuousOnInterval
  have hp := (forcing_integrable lam b hw hT).absolutelyContinuousOnInterval_intervalIntegral
    (c := 0) (by simp)
  exact (expMode_ac lam 0 T).fun_mul (ha.fun_add hp)

private theorem scalarFlow_equation (lam b a : ℝ) {w : ℝ → ℝ} (hw : LocallyL2 w)
    {T : ℝ} (hT : 0 ≤ T) : ∀ᵐ t ∂volume, t ∈ uIcc 0 T →
      HasDerivAt (scalarFlow lam b a w) (lam * scalarFlow lam b a w t + b * w t) t := by
  filter_upwards [(forcing_integrable lam b hw hT).ae_hasDerivAt_integral] with t ht hmem
  have hp := (ht hmem 0 (by simp)).const_add a
  have h := (expMode_deriv lam t).mul hp
  unfold scalarFlow
  convert h using 1
  have hcancel : Real.exp (lam * t) * Real.exp (-lam * t) = 1 := by
    rw [← Real.exp_add, show lam * t + -lam * t = 0 by ring, Real.exp_zero]
  linear_combination -(w t * b) * hcancel

/-- The integrating factor recovers the formula from any absolutely continuous solution. -/
private theorem scalarFlow_unique (lam b : ℝ) {w f : ℝ → ℝ} {T : ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 T)
    (hd : ∀ᵐ t ∂volume, t ∈ uIcc 0 T → HasDerivAt f (lam * f t + b * w t) t) :
    f T = scalarFlow lam b (f 0) w T := by
  have hq := (expMode_ac (-lam) 0 T).fun_mul hf
  have hqd : ∀ᵐ t ∂volume, t ∈ uIcc 0 T →
      HasDerivAt (fun s => Real.exp (-lam * s) * f s) (w t * (Real.exp (-lam * t) * b)) t := by
    filter_upwards [hd] with t ht hmem
    convert (expMode_deriv (-lam) t).mul (ht hmem) using 1
    ring
  have hI := integral_eq_sub_of_ac hq hqd
  simp only [mul_zero, Real.exp_zero, one_mul] at hI
  have hcancel : Real.exp (lam * T) * Real.exp (-lam * T) = 1 := by
    rw [← Real.exp_add, show lam * T + -lam * T = 0 by ring, Real.exp_zero]
  unfold scalarFlow
  rw [hI]
  linear_combination -f T * hcancel

/-- Two decoupled modes with a common scalar disturbance. -/
private def diagonal (lam μ : ℝ) (g : State) (x : State) (v : ℝ) : State :=
  (lam * x.1 + g.1 * v, μ * x.2 + g.2 * v)

private theorem diagonal_formula (lam μ : ℝ) (g : State) {x : ℝ → State} {w : ℝ → ℝ}
    (hx : IsSolution (diagonal lam μ g) w x) {T : ℝ} (hT : 0 ≤ T) :
    x T = (scalarFlow lam g.1 (x 0).1 w T, scalarFlow μ g.2 (x 0).2 w T) := by
  have h₁ := ac_comp_smooth (hx.ac T hT) (contDiff_fst : ContDiff ℝ 1 (Prod.fst : State → ℝ))
  have h₂ := ac_comp_smooth (hx.ac T hT) (contDiff_snd : ContDiff ℝ 1 (Prod.snd : State → ℝ))
  apply Prod.ext
  · exact scalarFlow_unique lam g.1 h₁ (by
      filter_upwards [hx.equation T hT] with t ht hmem
      exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (ht hmem))
  · exact scalarFlow_unique μ g.2 h₂ (by
      filter_upwards [hx.equation T hT] with t ht hmem
      exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (ht hmem))

private theorem diagonal_globalFlow (lam μ : ℝ) (g : State) {w : ℝ → ℝ} (hw : LocallyL2 w) :
    HasGlobalFlowFor (diagonal lam μ g) w := by
  intro a
  let x t := (scalarFlow lam g.1 a.1 w t, scalarFlow μ g.2 a.2 w t)
  refine ⟨x, by simp [x, scalarFlow], ⟨?_, ?_⟩, ?_⟩
  · intro T hT
    exact ac_prod (scalarFlow_ac lam g.1 a.1 hw hT) (scalarFlow_ac μ g.2 a.2 hw hT)
  · intro T hT
    filter_upwards [scalarFlow_equation lam g.1 a.1 hw hT, scalarFlow_equation μ g.2 a.2 hw hT]
      with t ht₁ ht₂ hmem
    exact (ht₁ hmem).prodMk (ht₂ hmem)
  · intro y hy₀ hy t ht
    simpa [x, hy₀] using diagonal_formula lam μ g hy ht

private theorem diagonal_gas {lam μ : ℝ} (hlam : lam < 0) (hμ : μ < 0) :
    GAS (fun x : State => (lam * x.1, μ * x.2)) := by
  have hsame : (fun (x : State) (_ : ℝ) => (lam * x.1, μ * x.2)) = diagonal lam μ 0 := by
    funext x v
    simp [diagonal]
  have hformula (x : ℝ → State) (hx : IsSolution (diagonal lam μ 0) (fun _ => 0) x)
      (t : ℝ) (ht : 0 ≤ t) :
      x t = (Real.exp (lam * t) * (x 0).1, Real.exp (μ * t) * (x 0).2) := by
    simpa [scalarFlow] using diagonal_formula lam μ 0 hx ht
  refine ⟨by simp, hsame ▸ diagonal_globalFlow lam μ 0 locallyL2_zero, ?_, ?_⟩
  · intro U hU
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds _ hε, ?_⟩
    intro x hx hx₀ t ht
    rw [hsame] at hx
    apply hsub
    rw [Metric.mem_ball, dist_zero_right] at hx₀ ⊢
    rw [hformula x hx t ht, Prod.norm_def]
    apply max_lt
    · rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hle : Real.exp (lam * t) ≤ 1 := by
        rw [← Real.exp_zero]
        gcongr
        exact mul_nonpos_of_nonpos_of_nonneg hlam.le ht
      exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans_lt
        (by rw [one_mul]; exact (le_max_left _ _).trans_lt hx₀)
    · rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hle : Real.exp (μ * t) ≤ 1 := by
        rw [← Real.exp_zero]
        gcongr
        exact mul_nonpos_of_nonpos_of_nonneg hμ.le ht
      exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans_lt
        (by rw [one_mul]; exact (le_max_right _ _).trans_lt hx₀)
  · intro x hx
    rw [hsame] at hx
    have h₁ := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hlam)).mul_const (x 0).1
    have h₂ := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hμ)).mul_const (x 0).2
    have hlim : Tendsto (fun t => (Real.exp (lam * t) * (x 0).1, Real.exp (μ * t) * (x 0).2))
        atTop (𝓝 (0 : State)) := by
      rw [show (0 : State) = (0, 0) from rfl, nhds_prod_eq]
      simpa only [Function.comp_def, id_eq, zero_mul] using h₁.prodMk h₂
    exact hlim.congr' ((eventually_ge_atTop 0).mono (fun t ht => (hformula x hx t ht).symm))

/-- Four entries of a real two-by-two matrix. -/
structure Matrix2 where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

/-- The action of a two-by-two matrix and a constant disturbance channel. -/
def Matrix2.affine (M : Matrix2) (g : State) (x : State) (v : ℝ) : State :=
  (M.a * x.1 + M.b * x.2 + g.1 * v, M.c * x.1 + M.d * x.2 + g.2 * v)

private def mode (M : Matrix2) (lam : ℝ) : State →L[ℝ] ℝ :=
  (lam - M.d) • ContinuousLinearMap.fst ℝ ℝ ℝ + M.b • ContinuousLinearMap.snd ℝ ℝ ℝ

private def encode (M : Matrix2) (lam μ : ℝ) : State →L[ℝ] State :=
  (mode M lam).prod (mode M μ)

private def decode (M : Matrix2) (lam μ : ℝ) : State →L[ℝ] State :=
  let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
  let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  let first := (lam - μ)⁻¹ • (fst - snd)
  first.prod (M.b⁻¹ • (fst - (lam - M.d) • first))

private theorem mode_inverse (M : Matrix2) {lam μ : ℝ} (hB : M.b ≠ 0) (hR : lam - μ ≠ 0) :
    Function.LeftInverse (decode M lam μ) (encode M lam μ) ∧
      Function.RightInverse (decode M lam μ) (encode M lam μ) := by
  constructor <;> intro x <;> apply Prod.ext <;>
    simp [decode, encode, mode, smul_eq_mul, inv_mul_eq_div] <;>
    field_simp <;> ring

private theorem mode_intertwines (M : Matrix2) {lam μ : ℝ}
    (hlam : lam^2 - (M.a + M.d) * lam + (M.a * M.d - M.b * M.c) = 0)
    (hμ : μ^2 - (M.a + M.d) * μ + (M.a * M.d - M.b * M.c) = 0)
    (g x : State) (v : ℝ) :
    encode M lam μ (M.affine g x v) = diagonal lam μ (encode M lam μ g) (encode M lam μ x) v := by
  apply Prod.ext
  · simp [encode, mode, diagonal, Matrix2.affine, smul_eq_mul]
    linear_combination -x.1 * hlam
  · simp [encode, mode, diagonal, Matrix2.affine, smul_eq_mul]
    linear_combination -x.1 * hμ

private theorem mode_solution_maps (M : Matrix2) {lam μ : ℝ}
    (hB : M.b ≠ 0) (hR : lam - μ ≠ 0)
    (hlam : lam^2 - (M.a + M.d) * lam + (M.a * M.d - M.b * M.c) = 0)
    (hμ : μ^2 - (M.a + M.d) * μ + (M.a * M.d - M.b * M.c) = 0)
    (g : State) (w : ℝ → ℝ) :
    (∀ x, IsSolution (M.affine g) w x →
      IsSolution (diagonal lam μ (encode M lam μ g)) w (encode M lam μ ∘ x)) ∧
    (∀ x, IsSolution (diagonal lam μ (encode M lam μ g)) w x →
      IsSolution (M.affine g) w (decode M lam μ ∘ x)) := by
  obtain ⟨hl, hr⟩ := mode_inverse M hB hR
  constructor
  · intro x hx
    apply hx.map (encode M lam μ).contDiff
    intro z v
    rw [ContinuousLinearMap.fderiv]
    exact mode_intertwines M hlam hμ g z v
  · intro x hx
    apply hx.map (decode M lam μ).contDiff
    intro z v
    rw [ContinuousLinearMap.fderiv]
    apply hl.injective
    rw [hr, mode_intertwines M hlam hμ, hr]

/-- Distinct negative real eigenvalues and a nonzero off-diagonal entry suffice here. -/
theorem Matrix2.globalFlow_and_gas (M : Matrix2) (hB : M.b ≠ 0)
    (htr : M.a + M.d < 0) (hdet : 0 < M.a * M.d - M.b * M.c)
    (hdisc : 0 < (M.a + M.d)^2 - 4 * (M.a * M.d - M.b * M.c)) :
    (∀ g w, LocallyL2 w → HasGlobalFlowFor (M.affine g) w) ∧
      GAS (fun x => M.affine 0 x 0) := by
  let tr := M.a + M.d
  let det := M.a * M.d - M.b * M.c
  let disc := Real.sqrt (tr^2 - 4 * det)
  let lam := (tr + disc) / 2
  let μ := (tr - disc) / 2
  have hDp : 0 < disc := Real.sqrt_pos.2 hdisc
  have hDs : disc^2 = tr^2 - 4 * det := Real.sq_sqrt hdisc.le
  have hDn : disc < -tr := by
    by_contra! h
    have := mul_nonneg (sub_nonneg.2 h) (show 0 ≤ disc - tr by linarith)
    nlinarith
  have hlam : lam < 0 := by dsimp [lam]; linarith
  have hμ : μ < 0 := by dsimp [μ]; linarith
  have hR : lam - μ ≠ 0 := by dsimp [lam, μ]; linarith
  have hlame : lam^2 - tr * lam + det = 0 := by
    dsimp only [lam]
    linear_combination hDs / 4
  have hμe : μ^2 - tr * μ + det = 0 := by
    dsimp only [μ]
    linear_combination hDs / 4
  have hl := (mode_inverse M hB hR).1
  constructor
  · intro g w hw
    obtain ⟨he, hd⟩ := mode_solution_maps M hB hR hlame hμe g w
    exact HasGlobalFlowFor.of_conjugate hl he hd (diagonal_globalFlow lam μ _ hw)
  · obtain ⟨he, hd⟩ := mode_solution_maps M hB hR hlame hμe 0 (fun _ => 0)
    have hlin : diagonal lam μ (encode M lam μ 0) = fun (x : State) (_ : ℝ) =>
        (lam * x.1, μ * x.2) := by
      funext x v
      simp [diagonal]
    have hm : M.affine 0 = fun (x : State) (_ : ℝ) => M.affine 0 x 0 := by
      funext x v
      simp [Matrix2.affine]
    rw [hlin, hm] at he hd
    exact GAS.of_conjugate hl (map_zero _) (by simp [Matrix2.affine])
      (encode M lam μ).continuous (decode M lam μ).continuous he hd (diagonal_gas hlam hμ)

end

end AttenuationCounterexample
