import Proofs.BlsHashToG2.ARMRejected

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.ARM64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {base : Address} {a b s t : Arm64.State} {fast : Bool}


open EthLib.Cryptography.Bls (G2)
variable {q : G2} {off : Nat}

structure Cursor (l : Layout) (base : Address) (fast : Bool) (a : Arm64.State) (q : G2) (off : Nat) (s : Arm64.State) : Prop where
  exit : Exit fast a s
  effect : Hashed l a.sp 3296 a.mem s.mem
  result : Computed l s.mem q
  pc : s.pc = base + BitVec.ofNat 64 off
  slot : s.readReg64 .x23 = l.work.base
  output : s.readReg64 .x22 = l.output

theorem Cursor.view (h : Cursor l base fast a q off s) : View l a s :=
  ⟨h.effect.access,fun p z _ k => h.effect.frame p z k⟩

theorem Resumed.ok (h : Resumed l base fast a s)
    (value : BlsHashToG2Point.reference l.msg l.dst = .ok q) :
    s.readReg64 .x0 = 0#64 ∧ Cursor l base fast a q 100 s := by
  have ok := worker_ok h.answer value
  exact ⟨ok.1,h.exit,h.effect,ok.2,h.pc,h.slot,h.output⟩

theorem Cursor.reposition (h : Cursor l base fast a q off s) (k : Nat) :
    Cursor l base fast a q k (s.setPC (base + BitVec.ofNat 64 k)) := by
  have x := h.exit
  exact ⟨⟨x.valid,x.stack,x.saved,x.aligned,x.live,x.read,x.platform,x.vectors,x.scalar,x.fpsr,
    x.threadPointer⟩,h.effect,h.result,rfl,h.slot,h.output⟩

theorem Cursor.scanned (h : Cursor l base fast a q 104 s) (e : ScanFacts s t) :
    Cursor l base fast a q 184 t ∧ (t.readReg64 .x9 = 0#64 ↔ q.isInfinity = true) := by
  have x := h.exit
  refine ⟨⟨?_,?_,?_,?_,e.input.trans h.slot,e.output.trans h.output⟩,
    by rw [e.value h.slot];exact h.result.zero⟩
  · refine ⟨x.valid,e.stack.trans x.stack,?_,x.aligned,e.live.trans x.live,?_,
      e.reserved.trans x.platform,(BlsXmd.ARM64.vector_registers e.vectors).trans x.vectors,
      fun k => e.vectors.trans (x.scalar k),e.flags.trans x.fpsr,e.thread.trans x.threadPointer⟩
    · rw [e.memory];exact x.saved
    · rw [e.memory];exact x.read
  · rw [e.memory];exact h.effect
  · rw [e.memory];exact h.result
  · rw [e.pc,h.pc,BitVec.add_assoc];rfl

def choice (q : G2) : Nat := if q.isInfinity then 288 else 192

theorem Cursor.branch (h : Cursor l base fast a q 184 s)
    (zero : s.readReg64 .x9 = 0#64 ↔ q.isInfinity = true) :
    Cursor l base fast a q (choice q) (zNext s) := by
  have x := h.exit
  have plat : (zNext s).readReg64 .x18 = s.readReg64 .x18 := rfl
  refine ⟨⟨x.valid,x.stack,x.saved,x.aligned,x.live,x.read,plat.trans x.platform,
    x.vectors,x.scalar,x.fpsr,x.threadPointer⟩,h.effect,h.result,?_,h.slot,h.output⟩
  change s.pc + (if s.readReg64 .x9 = 0#64 then 104#64 else 8#64) = _
  simp only [choice,h.pc,zero,BitVec.add_assoc]
  split <;> rfl

#print axioms Cursor.view
#print axioms Resumed.ok
#print axioms Cursor.reposition
#print axioms Cursor.scanned
#print axioms Cursor.branch

end Crypto.BlsHashToG2.ARM64.Stages
