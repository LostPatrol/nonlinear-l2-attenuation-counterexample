module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic

/-!
  Middleton–Lau–Braslavsky Conjecture 2: explicit counterexample core.
  Algebraic HJB and dissipation identities, and scalar derivatives on the
  witness ray. The other modules connect these facts to the control system.
-/

@[expose] public section

namespace AttenuationCounterexample

noncomputable section

-- Half-energy convention used by HJB equations (16) and (17).
theorem control_energy_identity (x y u : ℝ) :
    6*x*(3*x+2*y+u) + (3/2 : ℝ)*y*(4*x+3*y+2*u) + u^2/2 =
    (u+6*x+3*y)^2/2 := by
  ring

theorem disturbance_energy_identity (x y w : ℝ) :
    6*x*(3*x+2*y+w) + 6*y*(4*x+3*y+w) + w^2/2 =
    (w+6*x+6*y)^2/2 := by
  ring

theorem control_hjb (x y : ℝ) :
    6*x*(3*x+2*y) + (3/2 : ℝ)*y*(4*x+3*y) -
    (6*x+3*y)^2/2 = 0 := by
  ring

theorem disturbance_hjb (x y : ℝ) :
    6*x*(3*x+2*y) + 6*y*(4*x+3*y) - (6*x+6*y)^2/2 = 0 := by
  ring

-- Feedback and storage for squared gain c = 17/16.
def feedback (x y : ℝ) : ℝ := -(102*x + (51/13 : ℝ)*y)
def storage (x y : ℝ) : ℝ := 102*x^2 + (51/26 : ℝ)*y^2

theorem storage_positive (x y : ℝ) (h : x ≠ 0 ∨ y ≠ 0) :
    0 < storage x y := by
  unfold storage
  rcases h with hx | hy
  · have hx' : 0 < x^2 := sq_pos_of_ne_zero hx
    nlinarith [sq_nonneg y]
  · have hy' : 0 < y^2 := sq_pos_of_ne_zero hy
    nlinarith [sq_nonneg x]

-- The first two terms are the formal expression for dW/dt.
-- The analytic bridge from this expression to dW/dt along a solution
-- still needs to be proved in a complete development.
theorem dissipation_identity (x y w : ℝ) :
    204*x*(3*x+2*y+feedback x y+w) +
    (51/13 : ℝ)*y*(4*x+3*y+2*feedback x y+w) +
    (feedback x y)^2 - (17/16 : ℝ)*w^2 =
    -(17/16 : ℝ)*(w-(102*x+(51/26 : ℝ)*y)/(17/16 : ℝ))^2 := by
  unfold feedback
  ring

theorem dissipation_inequality (x y w : ℝ) :
    204*x*(3*x+2*y+feedback x y+w) +
    (51/13 : ℝ)*y*(4*x+3*y+2*feedback x y+w) +
    (feedback x y)^2 - (17/16 : ℝ)*w^2 ≤ 0 := by
  rw [dissipation_identity]
  nlinarith [sq_nonneg (w-(102*x+(51/26 : ℝ)*y)/(17/16 : ℝ))]

-- Along z = t z*, where ||z*||² = 1/3 and z1*² : z2*² = 1 : 27.
-- rho(s) = ((1+9s)/(1+s))², s = t²/3.
-- aCurve is the squared first component of Phi divided by ||z||²,
-- extended at t = 0. The two V curves below are half-energy values.
def numerator (t : ℝ) : ℝ := (1+3*t^2)^4
def other (t : ℝ) : ℝ := 27*(1+t^2/3)^4
def aCurve (t : ℝ) : ℝ := numerator t / (numerator t + other t)
def VcCurve (t : ℝ) : ℝ := t^2*(1/4+(3/4 : ℝ)*aCurve t)
def VdCurve (t : ℝ) : ℝ := t^2

theorem numerator_deriv : HasDerivAt numerator 1536 1 := by
  have ht : HasDerivAt (fun t : ℝ => t) 1 1 := hasDerivAt_id 1
  have h := ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).add
    ((ht.pow 2).const_mul (3 : ℝ))).pow 4
  convert h using 1 <;> first | rfl | norm_num [numerator]

theorem other_deriv : HasDerivAt other (512/3) 1 := by
  have ht : HasDerivAt (fun t : ℝ => t) 1 1 := hasDerivAt_id 1
  have h := (((hasDerivAt_const (1 : ℝ) (1 : ℝ)).add
    ((ht.pow 2).div_const (3 : ℝ))).pow 4).const_mul (27 : ℝ)
  convert h using 1 <;> first | rfl | norm_num [other]

theorem aCurve_deriv : HasDerivAt aCurve (3/4) 1 := by
  have hd : HasDerivAt (fun t => numerator t + other t) (5120/3) 1 := by
    have h : HasDerivAt (fun t => numerator t + other t) (1536 + 512/3) 1 :=
      numerator_deriv.add other_deriv
    convert h using 1
    norm_num
  have hn : numerator 1 + other 1 ≠ 0 := by
    norm_num [numerator, other]
  convert numerator_deriv.div hd hn using 1 <;>
    first | rfl | norm_num [aCurve, numerator, other]

theorem VcCurve_deriv : HasDerivAt VcCurve (35/16) 1 := by
  have ht : HasDerivAt (fun t : ℝ => t) 1 1 := hasDerivAt_id 1
  have h := (ht.pow 2).mul ((hasDerivAt_const (1 : ℝ) (1/4 : ℝ)).add
    (aCurve_deriv.const_mul (3/4 : ℝ)))
  convert h using 1 <;> first | rfl | norm_num [VcCurve, aCurve, numerator, other]

theorem VdCurve_deriv : HasDerivAt VdCurve 2 1 := by
  have ht : HasDerivAt (fun t : ℝ => t) 1 1 := hasDerivAt_id 1
  convert ht.pow 2 using 1 <;> first | rfl | norm_num [VdCurve]

theorem witness_ratio : deriv VcCurve 1 / deriv VdCurve 1 = (35/32 : ℝ) := by
  rw [VcCurve_deriv.deriv, VdCurve_deriv.deriv]
  norm_num

theorem strict_gap : (17/16 : ℝ) < deriv VcCurve 1 / deriv VdCurve 1 := by
  rw [witness_ratio]
  norm_num

-- The algebraic formula for the quotient on an arbitrary ray.
def Q (a b : ℝ) : ℝ := 1/4 + 3*a/4 + 3*b*a*(1-a)/2

theorem Q_upper (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : b ≤ 1) : Q a b ≤ (35/32 : ℝ) := by
  have h := mul_nonneg (sub_nonneg.mpr hb)
    (mul_nonneg ha0 (sub_nonneg.mpr ha1))
  unfold Q
  nlinarith [h, sq_nonneg (a-3/4)]

theorem Q_witness : Q (3/4) 1 = (35/32 : ℝ) := by
  norm_num [Q]

end

#print axioms control_energy_identity
#print axioms disturbance_energy_identity
#print axioms dissipation_identity
#print axioms strict_gap
#print axioms Q_upper

end AttenuationCounterexample
