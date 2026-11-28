"""Exact symbolic checks for Middleton–Lau–Braslavsky Conjecture 2 counterexample.
Requires SymPy. These are not a Lean kernel proof of the control theorem.
"""
import sympy as S
R = S.Rational
A = S.Matrix([[3,2],[4,3]])
B = S.Matrix([1,2]); G = S.Matrix([1,1])
Lc = S.diag(R(1,6), R(2,3)); Ld = S.eye(2)/6
Pc = Lc.inv(); Pd = Ld.inv()
zero = S.zeros(2)
assert A*Lc + Lc*A.T == B*B.T
assert A*Ld + Ld*A.T == G*G.T
assert (Pc*Ld).eigenvals() == {S.Integer(1): 1, R(1,4): 1}
for H,L,P in [(B,Lc,Pc),(G,Ld,Pd)]:
    assert A-H*H.T*P == -L*A.T*L.inv()
    assert P*A+A.T*P-P*H*H.T*P == zero
print('PASS: Gramians, Riccati identities, similarity to reverse drift, gain formula.')
x1,x2,u,w=S.symbols('x1 x2 u w', real=True)
x=S.Matrix([x1,x2]); v=S.Matrix([x1,x2]);
for H,P in [(B,Pc),(G,Pd)]:
    V=(x.T*P*x)[0]/2
    grad=S.Matrix([S.diff(V,y) for y in x])
    assert S.expand((grad.T*A*x)[0]-(grad.T*H)[0]**2/2)==0
    assert S.expand((grad.T*(A*x+H*u))[0]+u**2/2-(u+(H.T*P*x)[0])**2/2)==0
print('PASS: half-energy HJB and completion of squares for both value functions.')
c=R(17,16); P=(Lc-Ld/c).inv()
assert P==S.diag(102,R(51,26))
assert P*A+A.T*P-P*B*B.T*P+P*G*G.T*P/c==zero
K=B.T*P; M=A-B*K
W=(x.T*P*x)[0]; grad=S.Matrix([S.diff(W,y) for y in x])
assert S.expand((grad.T*(M*x+G*w))[0]+(K*x)[0]**2-c*w**2+c*(w-(G.T*P*x)[0]/c)**2)==0
assert M.trace()<0 and M.det()>0
assert S.Matrix.vstack(K,G.T*P).det()!=0
print('PASS: storage identity for squared gain 17/16; closed-loop Hurwitz.')
print('P =', P, '; K =', K, '; trace =', M.trace(), '; det =', M.det())
s=S.symbols('s', positive=True)
rho=((1+9*s)/(1+s))**2
kappa=S.factor(s*S.diff(rho,s)/rho)
assert S.simplify(kappa-16*s/((1+s)*(1+9*s)))==0
assert S.factor(1-kappa)==(3*s-1)**2/((s+1)*(9*s+1))
assert kappa.subs(s,R(1,3))==1
# Along z=t*z*, s=t^2/3 and z1^2:z2^2=1:27.
t=S.symbols('t', real=True)
a=(rho**2/(rho**2+27)).subs(s,t**2/3)
Vc=t**2*(R(1,4)+R(3,4)*a); Vd=t**2
Dc=S.diff(Vc,t).subs(t,1); Dd=S.diff(Vd,t).subs(t,1)
assert S.simplify(Dc)==R(35,16) and Dd==2
assert S.simplify(Dc/Dd)==R(35,32)>c
print('PASS: direct radial derivative at witness =', Dc, '/', Dd, '=', S.simplify(Dc/Dd))
a,k=S.symbols('a k', real=True)
Q=R(1,4)+R(3,4)*a+R(3,2)*k*a*(1-a)
peak=3*k/8+R(5,8)+3/(32*k); amax=R(1,2)+1/(4*k)
assert S.cancel(peak-Q-R(3,2)*k*(a-amax)**2)==0
print('PASS: exact square completion for peak and unbounded family.')
print('All exact symbolic assertions passed. No numerical approximation used.')
