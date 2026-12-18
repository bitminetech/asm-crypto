import Proofs.BlsHashToG2.RISCVRejected

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.RISCV64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {base : Address} {a b s t : CPU} {fast : Bool}


open EthLib.Cryptography.Bls (G2)
variable {q : G2} {off : Nat}

structure Cursor (l : Layout) (base : Address) (a : CPU) (q : G2) (off : Nat) (s : CPU) : Prop where
  exit : Exit a s
  effect : Hashed l (a.reg 2) 3392 a.mem s.mem
  result : Computed l s.mem q
  pc : s.pc = base + BitVec.ofNat 64 off
  slot : s.reg 21#5 = l.work.base
  output : s.reg 20#5 = l.output

theorem Cursor.view (h : Cursor l base a q off s) : View l a s :=
  ⟨h.effect.access,fun p z _ k => h.effect.frame p z k⟩

theorem Resumed.ok (h : Resumed l base a s)
    (value : BlsHashToG2Point.reference l.msg l.dst = .ok q) :
    s.reg 10#5 = 0#64 ∧ Cursor l base a q 76 s := by
  have ok := worker_ok h.answer value
  exact ⟨ok.1,h.exit,h.effect,ok.2,h.pc,h.slot,h.output⟩

theorem Cursor.route {second : Bool} (h : Cursor l base a q off s)
    (e : StatusRouted second s t) {k : Nat} (pc : t.pc = base + BitVec.ofNat 64 k) :
    Cursor l base a q k t := by
  refine ⟨e.leave h.exit,?_,?_,pc,?_,?_⟩
  · rw [e.memory];exact h.effect
  · rw [e.memory];exact h.result
  · rw [e.regs,h.slot]
  · rw [e.regs,h.output]

theorem Cursor.scanned (h : Cursor l base a q 78 s) (e : Scanned s t) :
    Cursor l base a q 102 t ∧ (t.reg 5#5 = 0#64 ↔ q.isInfinity = true) := by
  have x := h.exit
  refine ⟨⟨?_,?_,?_,?_,e.input.trans h.slot,e.output.trans h.output⟩,?_⟩

  · refine ⟨x.valid,e.stack.trans x.stack,?_,e.gp.trans x.gp,e.tp.trans x.tp⟩
    rw [e.memory];exact x.saved
  · rw [e.memory];exact h.effect
  · rw [e.memory];exact h.result
  · rw [e.pc,h.pc,BitVec.add_assoc];rfl
  · rw [e.reduced,h.slot];exact h.result.zero

def choice (q : G2) : Nat := if q.isInfinity then 186 else 106

theorem Cursor.branch (h : Cursor l base a q 102 s)
    (zero : s.reg 5#5 = 0#64 ↔ q.isInfinity = true) (e : StatusRouted true s t) :
    Cursor l base a q (choice q) t := by
  apply h.route e
  rw [e.pc,h.pc,BitVec.add_assoc]
  change base + (102#64 + (if s.reg 5#5 = 0#64 then 84#64 else 4#64)) = _
  simp only [choice,zero]
  split <;> rfl

theorem Cursor.success (h : Cursor l base a q 76 s) (e : StatusRouted false s t)
    (ok : s.reg 10#5 = 0#64) : Cursor l base a q 78 t := by
  apply h.route e
  rw [e.pc,h.pc,show checkedReg false = 10#5 from rfl,ok,BitVec.add_assoc]
  rfl

#print axioms Cursor.view
#print axioms Resumed.ok
#print axioms Cursor.route
#print axioms Cursor.scanned
#print axioms Cursor.branch
#print axioms Cursor.success

end Crypto.BlsHashToG2.RISCV64.Stages
