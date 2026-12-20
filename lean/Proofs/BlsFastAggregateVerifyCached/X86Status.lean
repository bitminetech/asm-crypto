import Proofs.BlsFastAggregateVerifyCached.X86AheadReplay

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64

open X86
open Crypto.BlsXmd.X86_64
open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)


def statusGate : List Instr :=
  [⟨.bin .cmp .q (.mem {base := some .r15,disp := 0}) (.imm 0),4⟩,⟨.jcc .e 131,6⟩]

theorem status_checked (fast : Bool) : checkFragment fast 400 statusGate = true := by
  cases fast <;> decide +kernel

def tag (s : Cpu) := s.mem.readSize .q (s.regs.get .r15)
def tagged (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (tag s) 0 s.flags
          rip := if tag s = 0#64 then s.rip+141#64 else s.rip+10#64}

theorem status_effect (s : Cpu) (live : s.ms = none) (can : canonical (s.rip+141#64) = true) :
    X86.run statusGate s = tagged s := by
  simp (disch := exact live) only [statusGate,X86.run,List.foldl_cons,List.foldl_nil,cmpWord]
  rw [near_branch _ _ _ (by exact live) (by simpa [BitVec.add_assoc] using can)]
  simp (config := {decide := true}) [tagged,tag,Value.trunc_q,Value.isZero,Flags.sub,
    Flags.subResult,Flags.fromResult,Cc.eval,BitVec.add_assoc]

def statusRows (s : Cpu) := [[rd (s.regs.get .r15)],[]]

theorem status_events (s : Cpu) (live : s.ms = none) :
    rangeEvents statusGate s = record s.rip statusGate (statusRows s) := by
  simp (disch := exact live) only [statusGate,statusRows,rangeEvents,record,cmpWord]
  simp (config := {decide := true}) [rd,localAccesses,dataAccesses,operandAccess,Ea.addr,Ea.offset,Size.bytes]

#print axioms status_checked
#print axioms status_effect
#print axioms status_events

end Crypto.BlsFastAggregateVerifyCached.X86_64
