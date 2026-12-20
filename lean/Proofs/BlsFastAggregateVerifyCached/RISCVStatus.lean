import Proofs.BlsFastAggregateVerifyCached.RISCVGuardReplay

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64

open Crypto.RISCV64 (CPU Addr Access Instruction Width)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (add ld ins br lift)


def statusGate : List Op := [ld 5 26 0,br .eq 5 0 56]
def tag (s : CPU) := s.mem.read64 (s.reg 26)
def tagged (s : CPU) := {(s.put 5 (tag s)) with pc := s.pc + if tag s = 0#64 then 60#64 else 8#64}

theorem status_effect (s : CPU) : execute statusGate s = tagged s := by
  simp (config := {decide := true}) [execute,statusGate,tagged,tag,ld,br,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Width.load,BitVec.add_assoc,Crypto.RISCV64.Branch.taken]
  all_goals split <;> simp_all [CPU.advance,CPU.put,BitVec.add_assoc]

def statusLog (s : CPU) : List (List Access) :=
  [[.fetch s.pc 4,.read (s.reg 26) .double],[.fetch (s.pc+4) 4]]

theorem status_events (s : CPU) : observations statusGate s = statusLog s := by
  simp (config := {decide := true}) [observations,statusGate,statusLog,ld,br,ins,lift,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step]

#print axioms status_effect
#print axioms status_events

end Crypto.BlsFastAggregateVerifyCached.RISCV64
