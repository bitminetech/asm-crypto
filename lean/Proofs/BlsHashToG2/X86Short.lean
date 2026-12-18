import Proofs.BlsHashToG2.X86Restore
import Proofs.BlsHashToG2.Publish

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.X86_64.Stages

open Crypto.Baseline (Address)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input)
open Crypto.BlsXmd.ARM64 (Same)

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {a s t : Cpu} {fast : Bool}

abbrev Output (l : Layout) (a s : Cpu) :=
  Answer l (a.regs.get .rsp) 3064 (byteView a.mem) (byteView s.mem) (s.regs.get .rax)

structure Outcome (l : Layout) (a s : Cpu) : Prop where
  answer : Output l a s
  abi : BlsXmd.X86_64.Returned a s

theorem Exit.outcome (h : Exit a s) (answer : Output l a s) :
    Outcome l a (execute finish s) := by
  obtain ⟨status,_,_,memory,_⟩ := return_effect s h.live h.canonical
  refine ⟨?_,h.abi⟩
  unfold Output
  rw [memory,status]
  exact answer

def shortExit (s : Cpu) := {(afterGate s) with
  regs := (afterGate s).regs.set .rax 1#64, rip := (afterGate s).rip + 5#64}

def linkSlot (a : Cpu) : Crypto.Baseline.Region := ⟨a.regs.get .rsp,8⟩

structure Link (l : Layout) (a : Cpu) : Prop where
  valid : (linkSlot a).Valid
  scratch : l.scratch.Disjoint (linkSlot a)
  output : l.out.Disjoint (linkSlot a)
  stack : (stackRegion (a.regs.get .rsp) 3064).Disjoint (linkSlot a)
  target : canonical (a.mem.readSize .q (a.regs.get .rsp)) = true

theorem Inputs.short (p : Inputs l msg dst a) (x : Captured a s) (small : ¬l.fits)
    (link : Link l a) : Exit a (shortExit s) ∧ Output l a (shortExit s) := by
  have f := saved_frame p.room x
  have h : Same (byteView a.mem) (byteView s.mem) (linkSlot a) :=
    fun q hit => f.outside q (fun w => link.stack q ⟨w,hit⟩)
  refine ⟨⟨p.room.smaller (by decide : 48 ≤ 3064),?_,?_,x.live,?_,link.target⟩,?_⟩
  · simp (config := {decide := true}) [shortExit,afterGate,Regs.get_set_ne,x.stack]
  · rw [← x.memory]
    exact fun _ _ => rfl
  · rw [byteView_read64,byteView_read64]
    simpa [linkSlot,BlsXmd.ARM64.addr,shortExit,afterGate] using
      h.word link.valid 0 (by change 0+8 ≤ 8;decide)
  · change Answer l (a.regs.get .rsp) 3064 (byteView a.mem) (byteView s.mem)
      (((afterGate s).regs.set .rax 1#64).get .rax)
    rw [Regs.get_set_same]
    exact Answer.insufficient p.room small f

#print axioms Exit.outcome
#print axioms Inputs.short

end Crypto.BlsHashToG2.X86_64.Stages
