"""Symbolic check of two-node Hermite identity and phase weights at a susceptibility peak."""
import sympy as s
z,x,B,D=s.symbols("z x B D")
d=s.symbols('d:6')
f=sum(d[j]*x**j for j in range(6))
sol=s.solve([s.diff(f-s.exp(z*x),x,j).subs(x,t) for t in [-1,1] for j in range(3)],d)
p=sum(sol[d[j]]*v for j,v in enumerate([1,0,1,0,1+4*B,4*D]))
g=s.cosh(z)+((D*(z**2+3)-B*z)*s.sinh(z)+(B*z**2-3*D*z)*s.cosh(z))/2
assert s.simplify((g-p).rewrite(s.exp))==0
e=(2+3*x-x**3)/4
assert [e.subs(x,i) for i in [-1,1]]==[0,1]
assert all(s.diff(e,x).subs(x,i)==0 for i in [-1,1])
print("Hermite polynomial expectation and cubic separator verified")
