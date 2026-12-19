import Proofs.BlsMillerLoop.RISCVFieldResult

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

variable {start other : Crypto.RISCV64.CPU}
variable {b : Buffers} {k : Stack} {base : Word} {s t : Crypto.RISCV64.CPU}

theorem SquareArgs.paired (a : SquareArgs b s) (d : SquareArgs b t)
    (frame : Frame b k.full) (fits : k.fits) (room : 2528 ≤ k.depth)
    (sa : s.reg 2 = k.child) (sd : t.reg 2 = k.child)
    (link : s.reg 1 = t.reg 1)
    (l r : BlsFp12Square.RISCV64.Invocation (squareBase base))
    (p : start.pc = base) (q : other.pc = base)
    (el : l.cpu = squareView s) (er : r.cpu = squareView t) :
    ∃ u v es, es.length ≤ BlsFp12Square.RISCV64.instructionBound ∧
      Path start s es u ∧ Path other t es v ∧
      FieldResult b k s u true ∧ FieldResult b k t v true := by
  have same : BlsFp12Square.RISCV64.Public l.cpu r.cpu := by
    rw [el,er]
    exact ⟨a.input.trans d.input.symm,a.result.trans d.result.symm,sa.trans sd.symm,link⟩
  obtain ⟨x,y,es,bound,left,right,resL,resR⟩ := BlsFp12Square.RISCV64.paired l r same
  have pcL : l.cpu.pc = squareBase start.pc := by rw [p];exact l.pc
  have pcR : r.cpu.pc = squareBase other.pc := by rw [q];exact r.pc
  obtain ⟨u,runL,vx,keepL⟩ := restore_square (sc := BlsFp12Square.RISCV64.scope s) left s el
  obtain ⟨v,runR,vy,keepR⟩ := restore_square (sc := BlsFp12Square.RISCV64.scope t) right t er
  rw [vx] at resL
  rw [vy] at resR
  exact ⟨u,v,es,bound,lift_square pcL runL,lift_square pcR runR,
    a.post frame fits sa room el resL keepL,d.post frame fits sd room er resR keepR⟩

theorem MultiplyArgs.paired (a : MultiplyArgs b s) (d : MultiplyArgs b t)
    (frame : Frame b k.full) (fits : k.fits) (room : 1840 ≤ k.depth)
    (sa : s.reg 2 = k.child) (sd : t.reg 2 = k.child)
    (link : s.reg 1 = t.reg 1)
    (l r : BlsFp12MulLineStandard.RISCV64.Invocation (lineBase base))
    (p : start.pc = base) (q : other.pc = base)
    (el : l.cpu = lineView s) (er : r.cpu = lineView t) :
    ∃ u v es, es.length ≤ BlsFp12MulLineStandard.RISCV64.instructionBound ∧
      Path start s es u ∧ Path other t es v ∧
      FieldResult b k s u false ∧ FieldResult b k t v false := by
  have same : BlsFp12MulLineStandard.RISCV64.Public l.cpu r.cpu := by
    rw [el,er]
    exact ⟨a.input.trans d.input.symm,a.line.trans d.line.symm,a.result.trans d.result.symm,sa.trans sd.symm,link⟩
  obtain ⟨x,y,es,bound,left,right,resL,resR⟩ := BlsFp12MulLineStandard.RISCV64.paired l r same
  have pcL : l.cpu.pc = lineBase start.pc := by rw [p];exact l.pc
  have pcR : r.cpu.pc = lineBase other.pc := by rw [q];exact r.pc
  obtain ⟨u,runL,vx,keepL⟩ := restore_line (sc := BlsFp12MulLineStandard.RISCV64.scope s) left s el
  obtain ⟨v,runR,vy,keepR⟩ := restore_line (sc := BlsFp12MulLineStandard.RISCV64.scope t) right t er
  rw [vx] at resL
  rw [vy] at resR
  exact ⟨u,v,es,bound,lift_line pcL runL,lift_line pcR runR,
    a.post frame fits sa room el resL keepL,d.post frame fits sd room er resR keepR⟩

#print axioms SquareArgs.paired
#print axioms MultiplyArgs.paired

end Crypto.BlsMillerLoop.RISCV64
