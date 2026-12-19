import Proofs.BlsMillerLoop.X86FieldResult
import Proofs.BlsMillerLoop.X86FieldPath

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.Baseline (Authority)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
open Crypto.BlsFp6Mul.X86_64 (restrict)
variable [FeatureProfile] {auth rights : Authority}
variable {start other : X86.Cpu}
variable {b : Buffers} {k : Stack} {base : Word} {s t : X86.Cpu}

theorem SquareArgs.paired (a : SquareArgs b s) (d : SquareArgs b t)
    (frame : Frame b k.full) (fits : k.fits) (room : 2344 ≤ k.depth)
    (sa : s.regs.get .rsp = k.child) (sd : t.regs.get .rsp = k.child)
    (link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp))
    (l r : BlsFp12Square.X86_64.Invocation (squareBase base))
    (p : start.rip = base) (q : other.rip = base)
    (al : l.authority = restrict auth (BlsFp12Square.X86_64.scope s))
    (ar : r.authority = restrict rights (BlsFp12Square.X86_64.scope t))
    (el : l.cpu = s) (er : r.cpu = t) :
    ∃ u v es, es.length ≤ BlsFp12Square.X86_64.instructionBound ∧
      Path start auth s es u ∧ Path other rights t es v ∧
      FieldResult b k s u true ∧ FieldResult b k t v true := by
  have same : BlsFp12Square.X86_64.Public l.cpu r.cpu := by
    rw [el,er]
    exact ⟨a.input.trans d.input.symm,a.result.trans d.result.symm,sa.trans sd.symm,link⟩
  obtain ⟨x,y,es,bound,left,right,resL,resR⟩ := BlsFp12Square.X86_64.paired l r same
  have pcL : l.cpu.rip = squareBase start.rip := by rw [p];exact l.pc
  have pcR : r.cpu.rip = squareBase other.rip := by rw [q];exact r.pc
  subst s
  subst t
  exact ⟨x,y,es,bound,lift_square pcL al left,lift_square pcR ar right,
    a.post frame fits sa room resL,d.post frame fits sd room resR⟩

theorem MultiplyArgs.paired (a : MultiplyArgs b s) (d : MultiplyArgs b t)
    (frame : Frame b k.full) (fits : k.fits) (room : 1704 ≤ k.depth)
    (sa : s.regs.get .rsp = k.child) (sd : t.regs.get .rsp = k.child)
    (link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp))
    (l r : BlsFp12MulLineStandard.X86_64.Invocation (lineBase base))
    (p : start.rip = base) (q : other.rip = base)
    (al : l.authority = restrict auth (BlsFp12MulLineStandard.X86_64.scope s))
    (ar : r.authority = restrict rights (BlsFp12MulLineStandard.X86_64.scope t))
    (el : l.cpu = s) (er : r.cpu = t) :
    ∃ u v es, es.length ≤ BlsFp12MulLineStandard.X86_64.instructionBound ∧
      Path start auth s es u ∧ Path other rights t es v ∧
      FieldResult b k s u false ∧ FieldResult b k t v false := by
  have same : BlsFp12MulLineStandard.X86_64.Public l.cpu r.cpu := by
    rw [el,er]
    exact ⟨a.input.trans d.input.symm,a.line.trans d.line.symm,a.result.trans d.result.symm,sa.trans sd.symm,link⟩
  obtain ⟨x,y,es,bound,left,right,resL,resR⟩ := BlsFp12MulLineStandard.X86_64.paired l r same
  have pcL : l.cpu.rip = lineBase start.rip := by rw [p];exact l.pc
  have pcR : r.cpu.rip = lineBase other.rip := by rw [q];exact r.pc
  subst s
  subst t
  exact ⟨x,y,es,bound,lift_line pcL al left,lift_line pcR ar right,
    a.post frame fits sa room resL,d.post frame fits sd room resR⟩

#print axioms SquareArgs.paired
#print axioms MultiplyArgs.paired

end Crypto.BlsMillerLoop.X86_64
