import Proofs.BlsFastAggregateVerifyCached.RISCVGate

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64

open Crypto.RISCV64 (CPU Addr Access Instruction Width)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (add ld ins br lift)

def guardCode : List Op := [ld 5 18 0,add 18 18 8 2,ld 6 19 24,br .geu 5 6 252]

theorem guard_shape : (code.drop 58).take 4 = guardCode.map Crypto.AES128CTR.RISCV64.Op.core := by
  decide +kernel

def indexWord (s : CPU) := s.mem.read64 (s.reg 18)
def limitWord (s : CPU) := s.mem.read64 (s.reg 19+24)
def guarded (s : CPU) :=
  let a := (s.put 5 (indexWord s)).put 18 (s.reg 18+8)
  let b := a.put 6 (limitWord s)
  {b with pc := s.pc + if (indexWord s).toNat < (limitWord s).toNat then 14#64 else 262#64}

theorem guard_effect (s : CPU) : execute guardCode s = guarded s := by
  simp (config := {decide := true}) [execute,guardCode,guarded,indexWord,limitWord,ld,add,br,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Width.load,BitVec.add_assoc,Crypto.RISCV64.Branch.taken,BitVec.ult]
  all_goals split <;> simp_all [CPU.advance,CPU.put,BitVec.add_assoc]

def guardLog (s : CPU) : List (List Access) :=
  [[.fetch s.pc 4,.read (s.reg 18) .double],[.fetch (s.pc+4) 2],
   [.fetch (s.pc+6) 4,.read (s.reg 19+24) .double],[.fetch (s.pc+10) 4]]

theorem guard_events (s : CPU) : observations guardCode s = guardLog s := by
  simp (config := {decide := true}) [observations,guardCode,guardLog,ld,add,br,ins,lift,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]

#print axioms guard_shape
#print axioms guard_effect
#print axioms guard_events

end Crypto.BlsFastAggregateVerifyCached.RISCV64
