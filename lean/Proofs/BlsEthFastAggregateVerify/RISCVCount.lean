import Proofs.BlsEthFastAggregateVerify.RISCVCode
import Proofs.BlsXmd.RISCVProgram
import Proofs.Poly1305.RISCV64TraceFlow

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3200000
namespace Crypto.BlsEthFastAggregateVerify.RISCV64

open Crypto.RISCV64 (CPU Addr Access Instruction Width)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (li ld ins br lift)


def countOps : List Op := [ld 5 10 16, br .eq 5 0 42]

theorem count_shape : (code.drop 19).take 2 = countOps.map Crypto.AES128CTR.RISCV64.Op.core := by
  decide +kernel

def itemCount (s : CPU) := s.mem.read64 (s.reg 10 + 16)
def inspected (s : CPU) :=
  {(s.put 5 (itemCount s)) with pc := s.pc + if itemCount s = 0 then 46#64 else 8#64}

theorem count_effect (s : CPU) : execute countOps s = inspected s := by
  simp (config := {decide := true}) [execute,countOps,inspected,itemCount,ld,br,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Width.load,BitVec.add_assoc,Crypto.RISCV64.Branch.taken]
  all_goals split <;> simp [CPU.advance,CPU.put,BitVec.add_assoc]

def countLog (s : CPU) : List (List Access) :=
  [[.fetch s.pc 4,.read (s.reg 10+16) .double],[.fetch (s.pc+4) 4]]

theorem count_events (s : CPU) : observations countOps s = countLog s := by
  simp (config := {decide := true}) [observations,countOps,countLog,ld,br,ins,lift,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step]

#print axioms count_shape
#print axioms count_effect
#print axioms count_events

end Crypto.BlsEthFastAggregateVerify.RISCV64
