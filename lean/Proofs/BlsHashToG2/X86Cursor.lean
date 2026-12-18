import Proofs.BlsHashToG2.X86Rejected

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.X86_64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open X86
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsXmd.X86_64 (rd)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {base : Address} {a b s t : Cpu} {fast : Bool}


open Crypto.BlsXmd.X86_64 (record)
variable {ra rb : Authority}

open EthLib.Cryptography.Bls (G2)
variable {q : G2} {off : Nat}

structure Cursor (l : Layout) (base : Address) (a : Cpu) (q : G2) (off : Nat) (s : Cpu) : Prop where
  exit : Exit a s
  effect : Hashed l (a.regs.get .rsp) 3064 (byteView a.mem) (byteView s.mem)
  result : Computed l (byteView s.mem) q
  pc : s.rip = base + BitVec.ofNat 64 off
  slot : s.regs.get .r14 = l.work.base
  output : s.regs.get .r13 = l.output

theorem Cursor.view (h : Cursor l base a q off s) : View l a s :=
  ⟨h.effect.access,fun p z _ k => h.effect.frame p z k⟩

theorem Resumed.ok (h : Resumed l base a s)
    (value : BlsHashToG2Point.reference l.msg l.dst = .ok q) :
    s.regs.get .rax = 0#64 ∧ Cursor l base a q 79 s := by
  have ok := worker_ok h.answer value
  exact ⟨ok.1,h.exit,h.effect,ok.2,h.pc,h.slot,h.output⟩

theorem Cursor.route {second : Bool} (h : Cursor l base a q off s)
    (e : Routed second s t) {k : Nat} (pc : t.rip = base + BitVec.ofNat 64 k) :
    Cursor l base a q k t := by
  refine ⟨e.leave h.exit,?_,?_,pc,?_,?_⟩
  · rw [e.memory];exact h.effect
  · rw [e.memory];exact h.result
  · rw [e.registers,h.slot]
  · rw [e.registers,h.output]

theorem Cursor.scanned (h : Cursor l base a q 88 s) (e : Scanned s t) :
    Cursor l base a q 181 t ∧ (t.regs.get .rax = 0#64 ↔ q.isInfinity = true) := by
  have x := h.exit
  refine ⟨⟨?_,?_,?_,?_,e.input.trans h.slot,e.output.trans h.output⟩,?_⟩

  · refine ⟨x.valid,e.stack.trans x.stack,?_,e.live,?_,x.target⟩
    · rw [e.memory];exact x.saved
    · rw [e.memory];exact x.link
  · rw [e.memory];exact h.effect
  · rw [e.memory];exact h.result
  · rw [e.pc,h.pc,BitVec.add_assoc];rfl
  · rw [e.value h.slot];exact h.result.zero

def choice (q : G2) : Nat := if q.isInfinity then 286 else 186

theorem Cursor.branch (h : Cursor l base a q 181 s)
    (zero : s.regs.get .rax = 0#64 ↔ q.isInfinity = true) (e : Routed true s t) :
    Cursor l base a q (choice q) t := by
  apply h.route e
  rw [e.pc,h.pc,BitVec.add_assoc]
  change base + (181#64 + (if s.regs.get .rax = 0#64 then 105#64 else 5#64)) = _
  simp only [choice,zero]
  split <;> rfl

theorem Cursor.success (h : Cursor l base a q 79 s) (e : Routed false s t)
    (ok : s.regs.get .rax = 0#64) : Cursor l base a q 88 t := by
  apply h.route e
  rw [e.pc,h.pc,ok,BitVec.add_assoc]
  rfl

#print axioms Cursor.view
#print axioms Resumed.ok
#print axioms Cursor.route
#print axioms Cursor.scanned
#print axioms Cursor.branch
#print axioms Cursor.success

end Crypto.BlsHashToG2.X86_64.Stages
