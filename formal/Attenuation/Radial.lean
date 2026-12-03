module

public import Attenuation.Energy

/-! Derivatives of the actual values along rays and the exact radial supremum. -/

@[expose] public section

namespace AttenuationCounterexample

open Set

noncomputable section

/-- The derivative evaluated in the radial direction, as in equation (34). -/
def radial (V : State → ℝ) (z : State) : ℝ := fderiv ℝ V z z

/-- The set in the conjecture's supremum, taken over nonzero states. -/
def radialRatios (U V : State → ℝ) : Set ℝ :=
  {q | ∃ z : State, z ≠ 0 ∧ q = radial U z / radial V z}

/-- Rescaling both differentiable values preserves the quotient in (34). -/
theorem radial_common_rescaling {U V : State → ℝ}
    (hU : Differentiable ℝ U) (hV : Differentiable ℝ V) {c : ℝ} (hc : c ≠ 0) :
    radialRatios (fun z => c * U z) (fun z => c * V z) = radialRatios U V := by
  have hmul (F : State → ℝ) (hF : Differentiable ℝ F) (z : State) :
      radial (fun p => c * F p) z = c * radial F z := by
    have hd := ((hF z).hasFDerivAt.const_smul c).fderiv
    change fderiv ℝ (fun p => c * F p) z = _ at hd
    rw [radial, hd]
    rfl
  simp only [radialRatios, hmul U hU, hmul V hV, mul_div_mul_left _ _ hc]

private theorem radiusSq_ray (z : State) (t : ℝ) : radiusSq (t • z) = t^2 * radiusSq z := by
  simp [radiusSq, smul_eq_mul]
  ring

private theorem radial_deriv {V : State → ℝ} (hV : ContDiff ℝ ⊤ V) (z : State) :
    radial V z = deriv (fun t : ℝ => V (t • z)) 1 := by
  have hline : HasDerivAt (fun t : ℝ => t • z) z 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const z
  have h := ((hV.differentiable (by simp) ((1 : ℝ) • z)).hasFDerivAt).comp_hasDerivAt 1 hline
  simpa only [Function.comp_def, one_smul, radial] using h.deriv.symm

/-- The logarithmic radial derivative of the diagonal stretch as a function of radius. -/
def beta (s : ℝ) : ℝ := 16 * s / ((1+s) * (1+9*s))

private theorem beta_le_one {s : ℝ} (hs : 0 ≤ s) : beta s ≤ 1 := by
  have hp : 0 < (1+s) * (1+9*s) := by positivity
  apply (div_le_iff₀ hp).2
  nlinarith [sq_nonneg (1 - 3*s)]

/-- First-coordinate share of squared radius along the ray, extended through zero. -/
private def rayTerm (z : State) (t : ℝ) : ℝ := rho (t^2 * radiusSq z) ^ 2 * z.1 ^ 2

private def rayShare (z : State) (t : ℝ) : ℝ :=
  rayTerm z t / (rayTerm z t + z.2 ^ 2)

private theorem rayTerm_add_pos {z : State} (hz : z ≠ 0) (t : ℝ) :
    0 < rayTerm z t + z.2 ^ 2 := by
  have hr : 0 < rho (t^2 * radiusSq z) := rho_pos (mul_nonneg (sq_nonneg _) (radiusSq_nonneg z))
  have h : 0 < z.1 ^ 2 + z.2 ^ 2 := radiusSq_pos hz
  unfold rayTerm
  by_cases h₁ : 0 < z.1 ^ 2
  · positivity
  · have h₂ : 0 < z.2 ^ 2 := by linarith
    positivity

private theorem rayShare_mem_Icc {z : State} (hz : z ≠ 0) (t : ℝ) :
    rayShare z t ∈ Icc (0 : ℝ) 1 := by
  have hp := rayTerm_add_pos hz t
  exact ⟨div_nonneg (by unfold rayTerm; positivity) hp.le,
    (div_le_one hp).2 (le_add_of_nonneg_right (sq_nonneg _))⟩

private theorem phi_first_sq_on_ray {z : State} (hz : z ≠ 0) (t : ℝ) :
    (phi (t • z)).1 ^ 2 = t^2 * radiusSq z * rayShare z t := by
  have hp := phi_denom_pos (t • z)
  rw [radiusSq_ray] at hp
  simp only [Prod.smul_fst, smul_eq_mul] at hp
  have he := stretchCoeff_identity (mul_nonneg (sq_nonneg t) (radiusSq_nonneg z))
  have hs : radiusSq z = z.1 ^ 2 + z.2 ^ 2 := rfl
  have hden : rayTerm z t + z.2 ^ 2 =
      radiusSq z * (1 + stretchCoeff (t^2 * radiusSq z) * (t * z.1) ^ 2) := by
    unfold rayTerm
    linear_combination -(z.1 ^ 2) * he - hs
  simp only [phi, stretch, radiusSq_ray, Prod.smul_fst, smul_eq_mul, div_pow, Real.sq_sqrt hp.le,
    rayShare]
  rw [show (rho (t ^ 2 * radiusSq z) * (t * z.1)) ^ 2 = t^2 * rayTerm z t by
    unfold rayTerm; ring]
  rw [hden]
  field_simp [(radiusSq_pos hz).ne', hp.ne']

private theorem Vc_on_ray {z : State} (hz : z ≠ 0) (t : ℝ) :
    Vc (t • z) = t^2 * radiusSq z * (3/4 + (9/4 : ℝ) * rayShare z t) := by
  have hsum := radiusSq_phi (t • z)
  rw [radiusSq_ray] at hsum
  change (phi (t • z)).1 ^ 2 + (phi (t • z)).2 ^ 2 = t^2 * radiusSq z at hsum
  have hx := phi_first_sq_on_ray hz t
  change 3 * (phi (t • z)).1 ^ 2 + (3/4 : ℝ) * (phi (t • z)).2 ^ 2 = _
  linear_combination (3/4 : ℝ) * hsum + (9/4 : ℝ) * hx

private theorem rho_sq_deriv (s : ℝ) (hs : 0 ≤ s) :
    HasDerivAt (fun t => rho (t^2 * s) ^ 2) (4 * beta s * rho s ^ 2) 1 := by
  have ht : HasDerivAt (fun t : ℝ => t^2 * s) (2*s) 1 := by
    convert (((hasDerivAt_id (1 : ℝ)).pow 2).mul_const s) using 1 <;>
      first | rfl | norm_num
  have hn : HasDerivAt (fun t => 1 + 9 * (t^2 * s)) (18*s) 1 := by
    convert (ht.const_mul (9 : ℝ)).const_add 1 using 1
    ring
  have hd := ht.const_add (1 : ℝ)
  have h₁ : 0 < 1 + s := by positivity
  have h₉ : 0 < 1 + 9 * s := by positivity
  have hp := (hn.div hd (by simpa using h₁.ne')).pow 4
  convert hp using 1
  · funext t
    simp only [rho, Pi.pow_apply, Pi.div_apply]
    ring
  · simp [rho, beta]
    field_simp
    ring

private theorem rayShare_deriv {z : State} (hz : z ≠ 0) :
    HasDerivAt (rayShare z) (4 * beta (radiusSq z) * rayShare z 1 * (1 - rayShare z 1)) 1 := by
  have hd : HasDerivAt (rayTerm z) (4 * beta (radiusSq z) * rayTerm z 1) 1 := by
    convert (rho_sq_deriv (radiusSq z) (radiusSq_nonneg z)).mul_const (z.1 ^ 2) using 1 <;>
      first | rfl | simp [rayTerm, mul_assoc]
  have hsum := hd.add_const (z.2 ^ 2)
  have hn := (rayTerm_add_pos hz 1).ne'
  convert hd.div hsum hn using 1 <;> first
  | rfl
  | unfold rayShare; field_simp

theorem radial_Vd (z : State) : radial Vd z = 6 * radiusSq z := by
  rw [radial_deriv contDiff_Vd, show (fun t : ℝ => Vd (t • z)) =
    (fun t : ℝ => 3 * (t^2 * radiusSq z)) from funext (fun t => by rw [Vd_radius, radiusSq_ray])]
  have hd : HasDerivAt (fun t : ℝ => 3 * (t^2 * radiusSq z)) (6 * radiusSq z) 1 := by
    convert (((hasDerivAt_id (1 : ℝ)).pow 2).mul_const (radiusSq z)).const_mul (3 : ℝ) using 1 <;>
      first | rfl | norm_num [← mul_assoc]
  exact hd.deriv

theorem radial_Vd_pos {z : State} (hz : z ≠ 0) : 0 < radial Vd z := by
  rw [radial_Vd]
  have := radiusSq_pos hz
  positivity

private theorem radial_ratio_formula {z : State} (hz : z ≠ 0) :
    radial Vc z / radial Vd z = Q (rayShare z 1) (beta (radiusSq z)) := by
  rw [radial_deriv contDiff_Vc, radial_Vd, funext (Vc_on_ray hz)]
  have hpow : HasDerivAt (fun t : ℝ => t^2 * radiusSq z) (2 * radiusSq z) 1 := by
    convert ((hasDerivAt_id (1 : ℝ)).pow 2).mul_const (radiusSq z) using 1 <;>
      first | rfl | norm_num
  have hshare := ((rayShare_deriv hz).const_mul (9/4 : ℝ)).const_add (3/4 : ℝ)
  have hd := (hpow.mul hshare).deriv
  change deriv (fun t : ℝ => t^2 * radiusSq z * (3/4 + (9/4 : ℝ) * rayShare z t)) 1 = _ at hd
  rw [hd]
  have hn := (radiusSq_pos hz).ne'
  simp [Q]
  field_simp
  ring

/-- A point with squared coordinates 1/84 and 27/84. -/
def witness : State := (Real.sqrt (1/84), Real.sqrt (27/84))

private theorem witness_radius : radiusSq witness = 1/3 := by
  unfold witness radiusSq
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

theorem witness_nonzero : witness ≠ 0 := by
  intro h
  have := witness_radius
  rw [h] at this
  norm_num [radiusSq] at this

theorem witness35_32 : radial Vc witness / radial Vd witness = (35/32 : ℝ) := by
  rw [radial_ratio_formula witness_nonzero]
  have hshare : rayShare witness 1 = 3/4 := by
    rw [rayShare, rayTerm, witness_radius]
    unfold witness
    simp only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/84),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 27/84)]
    norm_num [rho]
  rw [hshare, witness_radius, show beta (1/3) = 1 by norm_num [beta], Q_witness]

theorem witness_radial_values :
    radial Vc witness = (35/16 : ℝ) ∧ radial Vd witness = 2 := by
  have hd : radial Vd witness = (2 : ℝ) := by rw [radial_Vd, witness_radius]; norm_num
  have hc := witness35_32
  rw [hd] at hc
  exact ⟨by linarith, hd⟩

theorem example_radial_le {z : State} (hz : z ≠ 0) :
    radial Vc z / radial Vd z ≤ (35/32 : ℝ) := by
  rw [radial_ratio_formula hz]
  exact Q_upper _ _ (rayShare_mem_Icc hz 1).1 (rayShare_mem_Icc hz 1).2
    (beta_le_one (radiusSq_nonneg z))

theorem example_radial_nonempty : (radialRatios Vc Vd).Nonempty :=
  ⟨35/32, witness, witness_nonzero, witness35_32.symm⟩

theorem example_radial_bddAbove : BddAbove (radialRatios Vc Vd) :=
  ⟨35/32, by rintro _ ⟨z, hz, rfl⟩; exact example_radial_le hz⟩

theorem example_radial_sup : sSup (radialRatios Vc Vd) = (35/32 : ℝ) := by
  apply le_antisymm
  · apply csSup_le example_radial_nonempty
    rintro _ ⟨z, hz, rfl⟩
    exact example_radial_le hz
  · exact le_csSup example_radial_bddAbove ⟨witness, witness_nonzero, witness35_32.symm⟩

end

end AttenuationCounterexample
