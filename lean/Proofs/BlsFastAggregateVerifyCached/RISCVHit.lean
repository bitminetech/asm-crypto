import Proofs.BlsFastAggregateVerifyCached.RISCVStatusReplay

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64

open Crypto.RISCV64 (CPU Addr Access Instruction Width)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (add ld ins li br lift)


def hitGate : List Op := [ld 5 26 0,li 6 2,br .eq 5 6 168]
def onHit (s : CPU) := {((s.put 5 (tag s)).put 6 2) with pc := s.pc + if tag s = 2#64 then 174#64 else 10#64}

theorem hit_effect (s : CPU) : execute hitGate s = onHit s := by
  simp (config := {decide := true}) [execute,hitGate,onHit,tag,ld,li,br,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Width.load,BitVec.add_assoc,Crypto.RISCV64.Branch.taken]
  all_goals split <;> simp_all [CPU.advance,CPU.put,BitVec.add_assoc]

def hitLog (s : CPU) : List (List Access) :=
  [[.fetch s.pc 4,.read (s.reg 26) .double],[.fetch (s.pc+4) 2],[.fetch (s.pc+6) 4]]

theorem hit_events (s : CPU) : observations hitGate s = hitLog s := by
  simp (config := {decide := true}) [observations,hitGate,hitLog,ld,li,br,ins,lift,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]

#print axioms hit_effect
#print axioms hit_events

end Crypto.BlsFastAggregateVerifyCached.RISCV64
