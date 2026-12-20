import Proofs.BlsFastAggregateVerifyCached.X86StatusReplay

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64

open X86
open Crypto.BlsXmd.X86_64
open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)


def hitGate : List Instr :=
  [⟨.bin .cmp .q (.mem {base := some .r15,disp := 0}) (.imm 2),4⟩,⟨.jcc .e 470,6⟩]

theorem hit_checked (fast : Bool) : checkFragment fast 526 hitGate = true := by
  cases fast <;> decide +kernel

def onHit (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (tag s) 2 s.flags
          rip := if tag s = 2#64 then s.rip+480#64 else s.rip+10#64}

theorem hit_effect (s : Cpu) (live : s.ms = none) (can : canonical (s.rip+480#64) = true) :
    X86.run hitGate s = onHit s := by
  simp (disch := exact live) only [hitGate,X86.run,List.foldl_cons,List.foldl_nil,cmpWord]
  rw [near_branch _ _ _ (by exact live) (by simpa [BitVec.add_assoc] using can)]
  simp (config := {decide := true}) [onHit,tag,Value.trunc_q,Value.isZero,Flags.sub,
    Flags.subResult,Flags.fromResult,Cc.eval,BitVec.add_assoc]
  have e (x : Val) : x - 2#64 = 0#64 ↔ x = 2#64 := by bv_omega
  simp only [e]
  split <;> rfl



theorem hit_events (s : Cpu) (live : s.ms = none) :
    rangeEvents hitGate s = record s.rip hitGate (statusRows s) := by
  simp (disch := exact live) only [hitGate,statusRows,rangeEvents,record,cmpWord]
  simp (config := {decide := true}) [rd,localAccesses,dataAccesses,operandAccess,Ea.addr,Ea.offset,Size.bytes]

#print axioms hit_checked
#print axioms hit_effect
#print axioms hit_events

end Crypto.BlsFastAggregateVerifyCached.X86_64
