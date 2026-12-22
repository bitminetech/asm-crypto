import Proofs.Secp256k1Sign.ConstantSlots
import Proofs.Secp256k1Sign.RISCVSeedBlock

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.X25519.Invert.RISCV64 (observations observations_append)

set_option maxHeartbeats 4800000
set_option maxRecDepth 35000

attribute [local irreducible] runOps observations

def primePool (base : BitVec 64) := base + 9288#64

structure ConstantsReady (base : BitVec 64) (s t : CPU) : Prop where
  loads : ∃ n, ConstantLoads s.mem n (s.reg 2) (primePool base) ∧
    t.mem = seedHeader n (s.reg 2) false
  pc : t.pc = base + 1414#64
  stack : t.reg 2 = s.reg 2
  pool : t.reg 25 = s.reg 25
  output : t.reg 19 = s.reg 19

theorem constants_ready {base : BitVec 64} {s a b c d e t : CPU}
    (pc : s.pc = base + 1190#64) (pool : s.reg 25 = primePool base + 104#64)
     (apart : TableApart (s.reg 2) (primePool base)) (u : OneReady s a)
    (v : LiteralLoaded .square a b) (w : LiteralLoaded .x b c)
    (x : LiteralLoaded .y c d) (y : LiteralLoaded .z d e)
    (z : HeaderInitialized e t) : ConstantsReady base s t := by
  have a0 : literalPtr a .square = primePool base + 176#64 := by
    have ptr : a.reg 25 = primePool base + 104#64 := (u.saved 25 (by decide)).trans pool
    change a.reg 25 + 72#64 = _
    rw [ptr,BitVec.add_assoc]
    rfl
  have b0 : literalPtr b .x = primePool base + 208#64 := by
    simp [literalPtr,literalBase,Literal.delta,Literal.src,v.pc,u.pc,literalSize,pc,primePool,BitVec.add_assoc]
  have c0 : literalPtr c .y = primePool base + 240#64 := by
    change c.reg 6 + 32#64 = _
    rw [w.next rfl]
    simp [literalBase,v.pc,u.pc,literalSize,pc,primePool,BitVec.add_assoc]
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
  · refine ⟨e.mem,⟨a.mem,b.mem,c.mem,d.mem,u.memory,a1,b1,c1,d1⟩,?_⟩
    rw [z.memory,y.stack,x.stack,w.stack,v.stack,u.stack]
  · simp [z.pc,y.pc,x.pc,w.pc,v.pc,u.pc,pc,literalSize,BitVec.add_assoc]
  · rw [z.stack,y.stack,x.stack,w.stack,v.stack,u.stack]
  · rw [z.saved 25 (by decide),y.saved 25 (by decide),x.saved 25 (by decide),w.saved 25 (by decide),v.saved 25 (by decide),u.saved 25 (by decide)]
  · rw [z.saved 19 (by decide),y.saved 19 (by decide),x.saved 19 (by decide),w.saved 19 (by decide),v.saved 19 (by decide),u.saved 19 (by decide)]

def phase1 (s : CPU) := runOps storeOne s
def phase2 (s : CPU) := runOps (loadLiteral .square) (phase1 s)
def phase3 (s : CPU) := runOps (loadLiteral .x) (phase2 s)
def phase4 (s : CPU) := runOps (loadLiteral .y) (phase3 s)
def phase5 (s : CPU) := runOps (loadLiteral .z) (phase4 s)
def phase6 (s : CPU) := runOps initHeader (phase5 s)

theorem constants_effect {base : BitVec 64} {s : CPU}
    (pc : s.pc = base + 1190#64) (pool : s.reg 25 = primePool base + 104#64)
    (apart : TableApart (s.reg 2) (primePool base)) :
    ConstantsReady base s (runOps constantsCode s) := by
  have u : OneReady s (phase1 s) := one_effect s
  have v : LiteralLoaded .square (phase1 s) (phase2 s) :=
    literal_effect .square _
  have w : LiteralLoaded .x (phase2 s) (phase3 s) :=
    literal_effect .x _
  have x : LiteralLoaded .y (phase3 s) (phase4 s) :=
    literal_effect .y _
  have y : LiteralLoaded .z (phase4 s) (phase5 s) :=
    literal_effect .z _
  have z : HeaderInitialized (phase5 s) (phase6 s) := init_header_effect _
  simp only [constantsCode,run_append]
  exact constants_ready pc pool apart u v w x y z

end Crypto.Secp256k1.Sign.RISCV64
