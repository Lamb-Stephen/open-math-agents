import Growth

namespace Coil

inductive Corner | up | left | right
open Corner

def vertex (n : ℕ) (p : Pt) : Corner → Pt
  | up => (p.1,p.2+2*sgn n)
  | left => (p.1-sgn n,p.2-sgn n)
  | right => (p.1+sgn n,p.2-sgn n)

def parent (n : ℕ) (p : Pt) : Corner → Pt
  | up => parentA n p
  | left => parentB n p
  | right => parentC n p

def sqdist (p q : Pt) := 3*(p.1-q.1)^2 + (p.2-q.2)^2

theorem equilateral (n : ℕ) (p : Pt) (i j : Corner) (h : i ≠ j) :
    sqdist (vertex n p i) (vertex n p j) = 12 := by
  cases i <;> cases j <;> try contradiction
  all_goals simp only [sqdist,vertex,sgn]; split <;> ring

def turn (v p : Pt) : Pt := (2*v.1-p.1,2*v.2-p.2)

theorem reflection (n : ℕ) (p : Pt) (i j : Corner) :
    turn (vertex n (parent n p i) i) (vertex n (parent n p i) j) = vertex (n+1) p j := by
  have e : sgn (n+1) = -sgn n := by unfold sgn; split_ifs <;> omega
  cases i <;> cases j <;> simp only [turn,vertex,parent,parentA,parentB,parentC,e,Prod.mk.injEq] <;>
    constructor <;> omega

end Coil
