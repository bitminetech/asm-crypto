import Proofs.BlsSign.X86Restore
import Proofs.BlsSign.Result
import Proofs.BlsSkToPk.Input

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.X86_64.Stages

open Crypto.Baseline (Address)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input)
open Crypto.BlsXmd.ARM64 (Same)

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {a s t : Cpu} {fast : Bool}

abbrev Output (l : Layout) (a s : Cpu) :=
  Answer l (Crypto.Kzg.FrFromDigest.digestAt (byteView a.mem) l.key) (a.regs.get .rsp) 2904 (byteView a.mem) (byteView s.mem) (s.regs.get .rax)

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
  stack : (stackRegion (a.regs.get .rsp) 2904).Disjoint (linkSlot a)
  target : canonical (a.mem.readSize .q (a.regs.get .rsp)) = true

#print axioms Exit.outcome

end Crypto.BlsSign.X86_64.Stages
