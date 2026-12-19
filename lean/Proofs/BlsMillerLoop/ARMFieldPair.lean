import Proofs.BlsMillerLoop.ARMFieldResult

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

variable {b : Buffers} {k : Stack} {base : Word} {s t : Arm64.State}

theorem SquareArgs.paired (a : SquareArgs b s) (d : SquareArgs b t)
    (frame : Frame b k.full) (fits : k.fits) (room : 2416 ≤ k.depth)
    (sa : s.sp = k.child) (sd : t.sp = k.child)
    (link : s.readReg64 .lr = t.readReg64 .lr)
    (l r : BlsFp12Square.ARM64.Invocation (squareBase base))
    (el : l.cpu = s) (er : r.cpu = t) :
    ∃ u v es, es.length ≤ BlsFp12Square.ARM64.instructionBound ∧
      Path base s es u ∧ Path base t es v ∧
      FieldResult b k s u true ∧ FieldResult b k t v true := by
  have same : BlsFp12Square.ARM64.SamePublic l.cpu r.cpu := by
    rw [el,er]
    exact ⟨sa.trans sd.symm,a.input.trans d.input.symm,a.result.trans d.result.symm,link⟩
  obtain ⟨x,y,es,bound,left,right,resL,resR⟩ := BlsFp12Square.ARM64.paired l r same
  subst s
  subst t
  exact ⟨x,y,es,bound,lift_square left,lift_square right,
    a.post frame fits sa room resL,d.post frame fits sd room resR⟩

theorem MultiplyArgs.paired (a : MultiplyArgs b s) (d : MultiplyArgs b t)
    (frame : Frame b k.full) (fits : k.fits) (room : 1744 ≤ k.depth)
    (sa : s.sp = k.child) (sd : t.sp = k.child)
    (link : s.readReg64 .lr = t.readReg64 .lr)
    (l r : BlsFp12MulLineStandard.ARM64.Invocation (lineBase base))
    (el : l.cpu = s) (er : r.cpu = t) :
    ∃ u v es, es.length ≤ BlsFp12MulLineStandard.ARM64.instructionBound ∧
      Path base s es u ∧ Path base t es v ∧
      FieldResult b k s u false ∧ FieldResult b k t v false := by
  have same : BlsFp12MulLineStandard.ARM64.SamePublic l.cpu r.cpu := by
    rw [el,er]
    exact ⟨sa.trans sd.symm,a.input.trans d.input.symm,a.line.trans d.line.symm,a.result.trans d.result.symm,link⟩
  obtain ⟨x,y,es,bound,left,right,resL,resR⟩ := BlsFp12MulLineStandard.ARM64.paired l r same
  subst s
  subst t
  exact ⟨x,y,es,bound,lift_line left,lift_line right,
    a.post frame fits sa room resL,d.post frame fits sd room resR⟩

#print axioms SquareArgs.paired
#print axioms MultiplyArgs.paired

end Crypto.BlsMillerLoop.ARM64
