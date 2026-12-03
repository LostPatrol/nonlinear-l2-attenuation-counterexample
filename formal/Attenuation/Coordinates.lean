module

public import Attenuation.CounterexampleCore
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The norm-preserving global change of coordinates and its differential. -/

@[expose] public section

namespace AttenuationCounterexample

noncomputable section

/-- State coordinates. The Euclidean squared radius is written explicitly. -/
abbrev State := ℝ × ℝ

/-- Squared Euclidean radius, independent of the product norm instance. -/
def radiusSq (z : State) : ℝ := z.1 ^ 2 + z.2 ^ 2

theorem radiusSq_nonneg (z : State) : 0 ≤ radiusSq z := by
  unfold radiusSq
  positivity

theorem radiusSq_pos {z : State} (hz : z ≠ 0) : 0 < radiusSq z := by
  contrapose! hz
  apply Prod.ext <;> change _ = (0 : ℝ) <;>
    nlinarith [sq_nonneg z.1, sq_nonneg z.2, radiusSq_nonneg z,
      show z.1 ^ 2 + z.2 ^ 2 ≤ 0 from hz]

/-- Radial factor in the first component of the diagonal stretch. -/
def rho (s : ℝ) : ℝ := ((1 + 9 * s) / (1 + s)) ^ 2

/-- Polynomial extension of `(rho s ^ 2 - 1) / s` at zero. -/
def stretchCoeff (s : ℝ) : ℝ :=
  8 * ((1 + 9 * s) ^ 3 + (1 + 9 * s) ^ 2 * (1 + s) +
    (1 + 9 * s) * (1 + s) ^ 2 + (1 + s) ^ 3) / (1 + s) ^ 4

/-- Normalization coefficient for the reciprocal stretch. -/
def invStretchCoeff (s : ℝ) : ℝ := -stretchCoeff s / rho s ^ 2

theorem rho_pos {s : ℝ} (hs : 0 ≤ s) : 0 < rho s := by
  unfold rho
  positivity

theorem stretchCoeff_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stretchCoeff s := by
  unfold stretchCoeff
  positivity

theorem stretchCoeff_identity {s : ℝ} (hs : 0 ≤ s) :
    s * stretchCoeff s = rho s ^ 2 - 1 := by
  have h : 0 < 1 + s := by positivity
  unfold stretchCoeff rho
  field_simp
  ring

theorem invStretchCoeff_mul {s : ℝ} (hs : 0 ≤ s) :
    invStretchCoeff s * rho s ^ 2 = -stretchCoeff s := by
  unfold invStretchCoeff
  exact div_mul_cancel₀ _ (pow_ne_zero _ (rho_pos hs).ne')

theorem invStretchCoeff_identity {s : ℝ} (hs : 0 ≤ s) :
    s * invStretchCoeff s = (rho s)⁻¹ ^ 2 - 1 := by
  unfold invStretchCoeff
  rw [inv_pow, inv_eq_one_div, ← mul_div_assoc, mul_neg, stretchCoeff_identity hs]
  have hr := (rho_pos hs).ne'
  field_simp
  ring

/-- A diagonal stretch and its scalar normalization, with fixed parameters. -/
def stretch (r h : ℝ) (z : State) : State :=
  (r * z.1 / Real.sqrt (1 + h * z.1 ^ 2), z.2 / Real.sqrt (1 + h * z.1 ^ 2))

/-- The new state to linear-state coordinate map. -/
def phi (z : State) : State := stretch (rho (radiusSq z)) (stretchCoeff (radiusSq z)) z

/-- The linear-state to new state coordinate map. -/
def psi (z : State) : State :=
  stretch (rho (radiusSq z))⁻¹ (invStretchCoeff (radiusSq z)) z

theorem phi_denom_pos (z : State) : 0 < 1 + stretchCoeff (radiusSq z) * z.1 ^ 2 := by
  have := stretchCoeff_nonneg (radiusSq_nonneg z)
  positivity

theorem psi_denom_pos (z : State) : 0 < 1 + invStretchCoeff (radiusSq z) * z.1 ^ 2 := by
  have hs := radiusSq_nonneg z
  have hr : 0 < rho (radiusSq z) ^ 2 := by positivity [rho_pos hs]
  apply pos_of_mul_pos_left ?_ hr.le
  calc
    (1 + invStretchCoeff (radiusSq z) * z.1 ^ 2) * rho (radiusSq z) ^ 2
        = 1 + stretchCoeff (radiusSq z) * z.2 ^ 2 := by
      calc
        _ = rho (radiusSq z) ^ 2 +
            (invStretchCoeff (radiusSq z) * rho (radiusSq z) ^ 2) * z.1 ^ 2 := by ring
        _ = _ := by
          rw [invStretchCoeff_mul hs]
          have he := stretchCoeff_identity hs
          have hs' : radiusSq z = z.1 ^ 2 + z.2 ^ 2 := rfl
          linear_combination -he + stretchCoeff (radiusSq z) * hs'
    _ > 0 := by
      have := stretchCoeff_nonneg hs
      positivity

/-- A normalized stretch with the right coefficients preserves radius. -/
private theorem stretch_radius (r h : ℝ) (z : State)
    (hr : radiusSq z * h = r ^ 2 - 1) (hp : 0 < 1 + h * z.1 ^ 2) :
    radiusSq (stretch r h z) = radiusSq z := by
  have hnum : (r * z.1) ^ 2 + z.2 ^ 2 = radiusSq z * (1 + h * z.1 ^ 2) := by
    unfold radiusSq at hr ⊢
    linear_combination -(z.1 ^ 2) * hr
  change (r * z.1 / Real.sqrt _) ^ 2 + (z.2 / Real.sqrt _) ^ 2 = radiusSq z
  rw [div_pow, div_pow, Real.sq_sqrt hp.le, ← add_div, hnum, mul_div_cancel_right₀ _ hp.ne']

@[simp] theorem radiusSq_phi (z : State) : radiusSq (phi z) = radiusSq z :=
  stretch_radius _ _ z (stretchCoeff_identity (radiusSq_nonneg z)) (phi_denom_pos z)

@[simp] theorem radiusSq_psi (z : State) : radiusSq (psi z) = radiusSq z :=
  stretch_radius _ _ z (invStretchCoeff_identity (radiusSq_nonneg z)) (psi_denom_pos z)

/-- On a fixed sphere, the reciprocal stretch cancels the forward stretch. -/
private theorem stretch_undo (r h h' : ℝ) (z : State) (hr : 0 < r)
    (hp : 0 < 1 + h * z.1 ^ 2) (hi : h' * r ^ 2 = -h) :
    stretch r⁻¹ h' (stretch r h z) = z := by
  let d := Real.sqrt (1 + h * z.1 ^ 2)
  have hd : 0 < d := Real.sqrt_pos.2 hp
  have hdsq : d ^ 2 = 1 + h * z.1 ^ 2 := Real.sq_sqrt hp.le
  have he : 1 + h' * (stretch r h z).1 ^ 2 = (d⁻¹) ^ 2 := by
    change 1 + h' * (r * z.1 / d) ^ 2 = (d⁻¹) ^ 2
    rw [div_pow, mul_pow, ← mul_div_assoc, ← mul_assoc, hi, inv_pow, inv_eq_one_div]
    field_simp
    linarith [hdsq]
  have hroot : Real.sqrt (1 + h' * (stretch r h z).1 ^ 2) = d⁻¹ := by
    rw [he, Real.sqrt_sq (inv_nonneg.mpr hd.le)]
  unfold stretch
  change (r⁻¹ * (r * z.1 / d) / Real.sqrt (1 + h' * (stretch r h z).1 ^ 2),
    (z.2 / d) / Real.sqrt (1 + h' * (stretch r h z).1 ^ 2)) = z
  rw [hroot]
  apply Prod.ext <;> dsimp <;> field_simp

@[simp] theorem psi_phi (z : State) : psi (phi z) = z := by
  unfold psi
  rw [radiusSq_phi]
  exact stretch_undo _ _ _ z (rho_pos (radiusSq_nonneg z)) (phi_denom_pos z)
    (invStretchCoeff_mul (radiusSq_nonneg z))

@[simp] theorem phi_psi (z : State) : phi (psi z) = z := by
  unfold phi
  rw [radiusSq_psi]
  have hs := radiusSq_nonneg z
  have hr := rho_pos hs
  have hi : stretchCoeff (radiusSq z) * (rho (radiusSq z))⁻¹ ^ 2 =
      -invStretchCoeff (radiusSq z) := by
    rw [invStretchCoeff, inv_pow, div_eq_mul_inv, neg_mul, neg_neg]
  simpa only [inv_inv, psi] using
    stretch_undo _ _ _ z (inv_pos.mpr hr) (psi_denom_pos z) hi

@[simp] theorem phi_zero : phi 0 = 0 := by simp [phi, stretch]
@[simp] theorem psi_zero : psi 0 = 0 := by simp [psi, stretch]

theorem phi_bijective : Function.Bijective phi :=
  ⟨Function.LeftInverse.injective (show Function.LeftInverse psi phi from psi_phi),
    Function.RightInverse.surjective (show Function.RightInverse psi phi from phi_psi)⟩

/-- The stretch formula is smooth whenever the normalization is positive. -/
private theorem contDiff_stretch {r h : State → ℝ}
    (hr : ContDiff ℝ ⊤ r) (hh : ContDiff ℝ ⊤ h)
    (hp : ∀ z, 0 < 1 + h z * z.1 ^ 2) :
    ContDiff ℝ ⊤ (fun z => stretch (r z) (h z) z) := by
  have harg : ContDiff ℝ ⊤ (fun z : State => 1 + h z * z.1 ^ 2) := by fun_prop
  have hroot := harg.sqrt (fun z => (hp z).ne')
  have hn : ∀ z, Real.sqrt (1 + h z * z.1 ^ 2) ≠ 0 :=
    fun z => (Real.sqrt_pos.2 (hp z)).ne'
  exact ((hr.mul contDiff_fst).div hroot hn).prodMk (contDiff_snd.div hroot hn)

/-- Both radial coefficients are smooth when restricted to squared radii. -/
private theorem contDiff_coeffs :
    ContDiff ℝ ⊤ (fun z => rho (radiusSq z)) ∧
    ContDiff ℝ ⊤ (fun z => stretchCoeff (radiusSq z)) := by
  have hs : ContDiff ℝ ⊤ radiusSq := by unfold radiusSq; fun_prop
  have hd : ContDiff ℝ ⊤ (fun z => 1 + radiusSq z) := by fun_prop
  have hn (z : State) : 0 < 1 + radiusSq z := by
    have := radiusSq_nonneg z
    positivity
  constructor
  · have ha : ContDiff ℝ ⊤ (fun z => 1 + 9 * radiusSq z) := by fun_prop
    exact (ha.div hd (fun z => (hn z).ne')).pow 2
  · have ha : ContDiff ℝ ⊤ (fun z =>
        8 * ((1 + 9 * radiusSq z) ^ 3 + (1 + 9 * radiusSq z) ^ 2 * (1 + radiusSq z) +
        (1 + 9 * radiusSq z) * (1 + radiusSq z) ^ 2 + (1 + radiusSq z) ^ 3)) := by
      fun_prop
    exact ha.div (hd.pow 4) (fun z => pow_ne_zero _ (hn z).ne')

theorem contDiff_phi : ContDiff ℝ ⊤ phi :=
  contDiff_stretch contDiff_coeffs.1 contDiff_coeffs.2 phi_denom_pos

theorem contDiff_psi : ContDiff ℝ ⊤ psi := by
  have hr (z : State) := (rho_pos (radiusSq_nonneg z)).ne'
  apply contDiff_stretch (contDiff_coeffs.1.inv hr) _ psi_denom_pos
  exact contDiff_coeffs.2.neg.div (contDiff_coeffs.1.pow 2) (fun z => pow_ne_zero _ (hr z))

theorem dphi_dpsi (z v : State) :
    fderiv ℝ phi z (fderiv ℝ psi (phi z) v) = v := by
  have hp := (contDiff_phi.differentiable (by simp) (psi (phi z))).hasFDerivAt
  have hs := (contDiff_psi.differentiable (by simp) (phi z)).hasFDerivAt
  have h := hp.comp (phi z) hs
  rw [show phi ∘ psi = id from funext phi_psi, psi_phi] at h
  have he := h.unique (hasFDerivAt_id (phi z))
  exact DFunLike.congr_fun he v

theorem dpsi_dphi (z v : State) :
    fderiv ℝ psi (phi z) (fderiv ℝ phi z v) = v := by
  have hp := (contDiff_phi.differentiable (by simp) z).hasFDerivAt
  have hs := (contDiff_psi.differentiable (by simp) (phi z)).hasFDerivAt
  have h := hs.comp z hp
  rw [show psi ∘ phi = id from funext psi_phi] at h
  have he := h.unique (hasFDerivAt_id z)
  exact DFunLike.congr_fun he v

end

end AttenuationCounterexample
