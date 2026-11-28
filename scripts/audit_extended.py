"""Independent additional exact algebra audit. Not a Lean proof or a numerical simulation."""
import sympy as S
R = S.Rational
A = S.Matrix([[3, 2], [4, 3]])
B, G = S.Matrix([1, 2]), S.Matrix([1, 1])
Lc, Ld = S.diag(R(1, 6), R(2, 3)), S.eye(2)/6
Pc, Pd = Lc.inv(), Ld.inv()
c0 = R(17, 16)
P0 = (Lc-Ld/c0).inv()
certs = [
    ('reverse', -A, S.Matrix([[R(13,6),-R(3,2)],[-R(3,2),R(7,6)]])),
    ('min-control', A-B*B.T*Pc, S.Matrix([[R(37,6),-R(9,4)],[-R(9,4),R(11,12)]])),
    ('min-disturbance', A-G*G.T*Pd, S.Matrix([[R(7,6),-R(3,2)],[-R(3,2),R(13,6)]])),
    ('gain', A-B*B.T*P0, S.Matrix([[R(135601,66798),-R(14879,14844)],[-R(14879,14844),R(66923,133596)]])),
]
for name, M, H in certs:
    assert M.T*H+H*M == -S.eye(2)
    assert H == H.T and H[0,0] > 0 and H.det() > 0
    print(f'PASS {name}: trace={M.trace()}, det M={M.det()}, det Lyapunov={H.det()}')

s = S.symbols('s', nonnegative=True)
a, b = 1+9*s, 1+s
rho = (a/b)**2
poly = a**3+a**2*b+a*b**2+b**3
h = 8*poly/b**4
hi = -8*poly/a**4
assert h.subs(s,0) == 32 and hi.subs(s,0) == -32
assert S.cancel(s*h-rho**2+1)==0
assert S.cancel(s*hi-rho**-2+1)==0
assert S.cancel(hi*rho**2+h)==0
q = S.symbols('q', nonnegative=True) # q = z1^2
assert S.cancel(1+hi*rho**2*q/(1+h*q)-1/(1+h*q))==0
assert S.cancel(1+h*rho**-2*q/(1+hi*q)-1/(1+hi*q))==0
assert S.cancel((s+(rho**2-1)*q)-s*(1+h*q))==0
print('PASS: nonsingular h and inverse h, norm identity and squared inverse denominators.')

c = S.symbols('c', positive=True)
P = S.diag(6*c/(c-1), 6*c/(4*c-1))
assert S.simplify((Lc-Ld/c)*P-S.eye(2)) == S.zeros(2)
assert S.simplify(P*A+A.T*P-P*B*B.T*P+P*G*G.T*P/c) == S.zeros(2)
assert S.factor(S.Matrix.vstack(B.T*P,G.T*P).det()) == -36*c**2/((c-1)*(4*c-1))
print('PASS: symbolic Riccati identity and independence of output rows for all c>1.')

# Kernel Gramian calculation: symbolic integrand antiderivative identity can be
# derived analytically from AL+LA^T=HH^T; check e1 projections exactly.
e = S.Matrix([1,0])
assert (e.T*Lc*e)[0] == (e.T*Ld*e)[0] == R(1,6)
print('PASS: matching e1 Gramian projections for optional exact lower-bound proof.')
print('All extended exact algebra checks passed; analytic/Lean bridges remain unverified.')
