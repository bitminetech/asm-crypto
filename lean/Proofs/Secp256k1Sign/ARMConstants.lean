import Proofs.Secp256k1Sign.ConstantSlots
import Proofs.Secp256k1Sign.ARMSeedBlock

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded)
open ECDH.ARM64 (Reads run_append)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

set_option maxHeartbeats 4800000
set_option maxRecDepth 35000

attribute [local irreducible] runDecoded decodedEvents

def primePool (base : BitVec 64) := base + 6192#64

structure ConstantsReady (base : BitVec 64) (s t : State) : Prop where
  loads : ∃ n, ConstantLoads s.mem n (s.sp) (primePool base) ∧
    t.mem = seedHeader n (s.sp) true
  pc : t.pc = base + 452#64
  stack : t.sp = s.sp
  live : t.status = .Running
  pool : t.readReg64 .x26 = s.readReg64 .x26
  output : t.readReg64 .x21 = s.readReg64 .x21
  platform : t.readReg64 .x18 = s.readReg64 .x18

theorem constants_ready {base : BitVec 64} {s a b c d e t : State}
    (pc : s.pc = base + 264#64) (pool : s.readReg64 .x26 = primePool base + 104#64)
    (live : s.status = .Running) (u : OneReady s a)
    (v : LiteralLoaded .square a b) (w : LiteralLoaded .x b c)
    (x : LiteralLoaded .y c d) (y : LiteralLoaded .z d e)
    (z : HeaderInitialized e t) : ConstantsReady base s t := by
  have a0 : literalPtr a .square = primePool base + 176#64 := by
    have ptr : a.readReg64 .x26 = primePool base + 104#64 := (u.saved 26 (by decide)).trans pool
    change a.readReg64 .x26 + 72#64 = _
    rw [ptr,BitVec.add_assoc]
    rfl
  have b0 : literalPtr b .x = primePool base + 208#64 := by
    simp [literalPtr,literalBase,Literal.delta,Literal.src,v.pc,u.pc,literalSize,pc,primePool,BitVec.add_assoc]
  have c0 : literalPtr c .y = primePool base + 240#64 := by
    simp [literalPtr,literalBase,Literal.delta,Literal.src,w.next rfl,v.pc,u.pc,literalSize,pc,primePool,BitVec.add_assoc]
  have d0 : literalPtr d .z = primePool base + 40#64 := by
    simp [literalPtr,literalBase,Literal.delta,Literal.src,x.pc,w.pc,v.pc,u.pc,literalSize,pc,primePool,BitVec.add_assoc]
  have a1 := v.relocated
  rw [a0,u.stack] at a1
  have b1 := w.relocated
  rw [b0,v.stack,u.stack] at b1
  have c1 := x.relocated
  rw [c0,w.stack,v.stack,u.stack] at c1
  have d1 := y.relocated
  rw [d0,x.stack,w.stack,v.stack,u.stack] at d1
  constructor
  · refine ⟨e.mem,⟨a.mem,b.mem,c.mem,d.mem,u.memory,a1,b1,c1,d1⟩,?_⟩
    rw [z.memory,y.stack,x.stack,w.stack,v.stack,u.stack]
  · simp [z.pc,y.pc,x.pc,w.pc,v.pc,u.pc,pc,literalSize,BitVec.add_assoc]
  · rw [z.stack,y.stack,x.stack,w.stack,v.stack,u.stack]
  · rw [z.live,y.live,x.live,w.live,v.live,u.live,live]
  · exact (z.saved 26 (by decide)).trans
      ((y.saved 26 (by decide)).trans
      ((x.saved 26 (by decide)).trans
      ((w.saved 26 (by decide)).trans
      ((v.saved 26 (by decide)).trans
      (u.saved 26 (by decide))))))
  · exact (z.saved 21 (by decide)).trans
      ((y.saved 21 (by decide)).trans
      ((x.saved 21 (by decide)).trans
      ((w.saved 21 (by decide)).trans
      ((v.saved 21 (by decide)).trans
      (u.saved 21 (by decide))))))
  · exact (z.saved 18 (by decide)).trans
      ((y.saved 18 (by decide)).trans
      ((x.saved 18 (by decide)).trans
      ((w.saved 18 (by decide)).trans
      ((v.saved 18 (by decide)).trans
      (u.saved 18 (by decide))))))

def phase1 (s : State) := runDecoded storeOne s
def phase2 (s : State) := runDecoded (loadLiteral .square) (phase1 s)
def phase3 (s : State) := runDecoded (loadLiteral .x) (phase2 s)
def phase4 (s : State) := runDecoded (loadLiteral .y) (phase3 s)
def phase5 (s : State) := runDecoded (loadLiteral .z) (phase4 s)
def phase6 (s : State) := runDecoded initHeader (phase5 s)

structure ConstantAccess (s : State) : Prop where
  live : s.status = .Running
  one : WriteBlock s.mem (s.sp + 936#64)
  r0 : Reads (phase1 s).mem (literalPtr (phase1 s) .square)
  w0 : WriteBlock (phase1 s).mem ((phase1 s).sp + Literal.slot .square)
  r1 : Reads (phase2 s).mem (literalPtr (phase2 s) .x)
  w1 : WriteBlock (phase2 s).mem ((phase2 s).sp + Literal.slot .x)
  r2 : Reads (phase3 s).mem (literalPtr (phase3 s) .y)
  w2 : WriteBlock (phase3 s).mem ((phase3 s).sp + Literal.slot .y)
  r3 : Reads (phase4 s).mem (literalPtr (phase4 s) .z)
  w3 : WriteBlock (phase4 s).mem ((phase4 s).sp + Literal.slot .z)
  init : InitWrites (phase5 s)

theorem constants_effect {base : BitVec 64} {s : State}
    (pc : s.pc = base + 264#64) (pool : s.readReg64 .x26 = primePool base + 104#64)
    (access : ConstantAccess s) :
    ConstantsReady base s (runDecoded constantsCode s) := by
  have u : OneReady s (phase1 s) := one_effect s access.one
  have v : LiteralLoaded .square (phase1 s) (phase2 s) :=
    literal_effect .square _ access.r0 access.w0
  have w : LiteralLoaded .x (phase2 s) (phase3 s) :=
    literal_effect .x _ access.r1 access.w1
  have x : LiteralLoaded .y (phase3 s) (phase4 s) :=
    literal_effect .y _ access.r2 access.w2
  have y : LiteralLoaded .z (phase4 s) (phase5 s) :=
    literal_effect .z _ access.r3 access.w3
  have z : HeaderInitialized (phase5 s) (phase6 s) := init_header_effect _ access.init
  simp only [constantsCode,run_append]
  exact constants_ready pc pool access.live u v w x y z

end Crypto.Secp256k1.Sign.ARM64
