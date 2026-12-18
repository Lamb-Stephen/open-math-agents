import Bend
namespace Bend
noncomputable section
variable {a b c d e f : V}
def nextV (a b c d e : V) := b+c+d+e-a

theorem back (h : Frame a b c d e) : B (nextV a b c d e) a = -10 := by
  norm_num [nextV,sym b a,sym c a,sym d a,sym e a,h.ab,h.ac,h.ad,h.ae,h.aa]

theorem step (h : Frame a b c d e) : Frame b c d e (nextV a b c d e) := by
  let g := nextV a b c d e
  have gb : B g b = -2 := by
    norm_num [g,nextV,h.ab, sym b a, h.bb, h.bc, h.bd, h.be, sym c a, sym c b, sym d a, sym d b, sym d c, sym e a, sym e b, sym e c, sym e d]
  have gc : B g c = -2 := by
    norm_num [g,nextV,h.ac, sym b a, h.bc, sym c a, sym c b, h.cc, h.cd, h.ce, sym d a, sym d b, sym d c, sym e a, sym e b, sym e c, sym e d]
  have gd : B g d = -2 := by
    norm_num [g,nextV,h.ad, sym b a, h.bd, sym c a, sym c b, h.cd, sym d a, sym d b, sym d c, h.dd, h.de, sym e a, sym e b, sym e c, sym e d]
  have ge : B g e = -2 := by
    norm_num [g,nextV,h.ae, sym b a, h.be, sym c a, sym c b, h.ce, sym d a, sym d b, sym d c, h.de, sym e a, sym e b, sym e c, sym e d, h.ee]
  have gg : B g g = 2 := by
    change B (b+c+d+e-a) g = 2
    rw [sub,add,add,add,sym b g,sym c g,sym d g,sym e g,sym a g,gb,gc,gd,ge,back h]
    norm_num
  exact ⟨h.bb,h.cc,h.dd,h.ee,gg,h.bc,h.bd,h.be,(sym b g).trans gb,h.cd,h.ce,
    (sym c g).trans gc,h.de,(sym d g).trans gd,(sym e g).trans ge⟩

theorem other (h : Frame a b c d e) (k : Frame b c d e f) (ne : f ≠ a) :
    f = nextV a b c d e := by
  let g := nextV a b c d e
  have j : Frame b c d e g := step h
  have ga : B g a = -10 := back h
  let t := (2 - B f a)/12
  have eq : f = a + t • (g - a) := by
    apply separate h
    funext i
    fin_cases i <;> simp [scan,ga,h.aa,h.ab,h.ac,h.ad,h.ae,sym f b,sym f c,sym f d,sym f e,
      sym g b,sym g c,sym g d,sym g e,k.ae,k.be,k.ce,k.de,j.ae,j.be,j.ce,j.de,t]; ring
  have q : B (a+t • (g-a)) (a+t • (g-a)) = 2 := by rw [← eq,k.ee]
  rw [add,mul,sub,sym a _,sym g _,add,mul,sub,add,mul,sub,sym a g,ga,h.aa,j.ee] at q
  have p : t*(t-1) = 0 := by linarith
  rcases mul_eq_zero.mp p with z | z
  · simp [z] at eq
    contradiction
  · rw [sub_eq_zero.mp z] at eq
    simpa [g] using eq
end
end Bend

