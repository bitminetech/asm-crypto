import Proofs.Secp256k1Sign.ConstantSlots
import Proofs.Secp256k1Sign.X86SeedBlock

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView)
open ECDH.X86_64 (parentTrace trace_append)

set_option maxHeartbeats 4800000
set_option maxRecDepth 35000

attribute [local irreducible] runOps parentTrace

def primePool (base : BitVec 64) := base + 8408#64

structure ConstantsReady (base : BitVec 64) (s t : Cpu) : Prop where
  loads : ∃ n, ConstantLoads (byteView s.mem) n (s.regs.get .rsp) (primePool base) ∧
    (byteView t.mem) = seedHeader n (s.regs.get .rsp) true
  pc : t.rip = base + 733#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = none
  pool : t.regs.get .r15 = s.regs.get .r15
  output : t.regs.get .r14 = s.regs.get .r14

theorem constants_ready {base : BitVec 64} {s a b c d e t : Cpu}
    (pc : s.rip = base + 365#64) (pool : s.regs.get .r15 = primePool base + 104#64)
     (apart : TableApart (s.regs.get .rsp) (primePool base)) (u : OneReady s a)
    (v : LiteralLoaded .square a b) (w : LiteralLoaded .x b c)
    (x : LiteralLoaded .y c d) (y : LiteralLoaded .z d e)
    (z : HeaderInitialized e t) : ConstantsReady base s t := by
  have a0 : literalPtr a .square = primePool base + 176#64 := by
    simp [literalPtr,literalBase,Literal.delta,Literal.src,u.regs,pool,BitVec.add_assoc]
  have b0 : literalPtr b .x = primePool base + 208#64 := by
    simp [literalPtr,literalBase,Literal.delta,Literal.src,v.pc,u.pc,literalSize,pc,primePool,BitVec.add_assoc]
  have c0 : literalPtr c .y = primePool base + 240#64 := by
    simp [literalPtr,literalBase,Literal.delta,Literal.src,w.next rfl,v.pc,u.pc,literalSize,pc,primePool,BitVec.add_assoc]
  have d0 : literalPtr d .z = primePool base + 40#64 := by
    simp [literalPtr,literalBase,Literal.delta,Literal.src,x.pc,w.pc,v.pc,u.pc,literalSize,pc,primePool,BitVec.add_assoc]
  have a1 := v.relocated (by
    rw [a0,u.stack]
    intro l
    have h := apart (176 + l.val) (by omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at h
    simp only [Literal.slot,Literal.dst]
    bv_omega)
  rw [a0,u.stack] at a1
  have b1 := w.relocated (by
    rw [b0,v.stack,u.stack]
    intro l
    have h := apart (208 + l.val) (by omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at h
    simp only [Literal.slot,Literal.dst]
    bv_omega)
  rw [b0,v.stack,u.stack] at b1
  have c1 := x.relocated (by
    rw [c0,w.stack,v.stack,u.stack]
    intro l
    have h := apart (240 + l.val) (by omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at h
    simp only [Literal.slot,Literal.dst]
    bv_omega)
  rw [c0,w.stack,v.stack,u.stack] at c1
  have d1 := y.relocated (by
    rw [d0,x.stack,w.stack,v.stack,u.stack]
    intro l
    have h := apart (40 + l.val) (by omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at h
    simp only [Literal.slot,Literal.dst]
    bv_omega)
  rw [d0,x.stack,w.stack,v.stack,u.stack] at d1
  constructor
  · refine ⟨(byteView e.mem),⟨(byteView a.mem),(byteView b.mem),(byteView c.mem),(byteView d.mem),u.memory,a1,b1,c1,d1⟩,?_⟩
    rw [z.memory,y.stack,x.stack,w.stack,v.stack,u.stack]
  · simp [z.pc,y.pc,x.pc,w.pc,v.pc,u.pc,pc,literalSize,BitVec.add_assoc]
  · rw [z.stack,y.stack,x.stack,w.stack,v.stack,u.stack]
  · exact z.live
  · rw [z.saved .r15 (by decide),y.saved .r15 (by decide) (by decide),x.saved .r15 (by decide) (by decide),w.saved .r15 (by decide) (by decide),v.saved .r15 (by decide) (by decide),u.regs]
  · rw [z.saved .r14 (by decide),y.saved .r14 (by decide) (by decide),x.saved .r14 (by decide) (by decide),w.saved .r14 (by decide) (by decide),v.saved .r14 (by decide) (by decide),u.regs]

def phase1 (s : Cpu) := runOps storeOne s
def phase2 (s : Cpu) := runOps (loadLiteral .square) (phase1 s)
def phase3 (s : Cpu) := runOps (loadLiteral .x) (phase2 s)
def phase4 (s : Cpu) := runOps (loadLiteral .y) (phase3 s)
def phase5 (s : Cpu) := runOps (loadLiteral .z) (phase4 s)
def phase6 (s : Cpu) := runOps initHeader (phase5 s)

theorem constants_effect {base : BitVec 64} {s : Cpu}
    (pc : s.rip = base + 365#64) (pool : s.regs.get .r15 = primePool base + 104#64)
    (live : s.ms = none) (apart : TableApart (s.regs.get .rsp) (primePool base)) :
    ConstantsReady base s (runOps constantsCode s) := by
  have u : OneReady s (phase1 s) := one_effect s live
  have v : LiteralLoaded .square (phase1 s) (phase2 s) :=
    literal_effect .square _ u.live
  have w : LiteralLoaded .x (phase2 s) (phase3 s) :=
    literal_effect .x _ v.live
  have x : LiteralLoaded .y (phase3 s) (phase4 s) :=
    literal_effect .y _ w.live
  have y : LiteralLoaded .z (phase4 s) (phase5 s) :=
    literal_effect .z _ x.live
  have z : HeaderInitialized (phase5 s) (phase6 s) := init_header_effect _ y.live
  simp only [constantsCode,execute_append]
  exact constants_ready pc pool apart u v w x y z

end Crypto.Secp256k1.Sign.X86_64
