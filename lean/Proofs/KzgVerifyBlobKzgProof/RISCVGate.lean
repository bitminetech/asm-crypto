import Proofs.KzgVerifyBlobKzgProof.RISCVMoves
import Proofs.BlsXmd.RISCVProgram
import Proofs.Poly1305.RISCV64TraceFlow

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyBlobKzgProof.RISCV64

open Crypto.RISCV64 (CPU Addr Access Instruction Width)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (li ld ins br lift)


def firstOps : List Op :=
  [lift (.lui 5 2097152), ld 6 21 0, br .ltu 6 5 176]

theorem first_shape : (code.drop 20).take 3 = firstOps.map Crypto.AES128CTR.RISCV64.Op.core := by
  decide +kernel

def firstCount (s : CPU) := s.mem.read64 (s.reg 21)
def firstTest (s : CPU) :=
  let t := (s.put 5 2097152).put 6 (firstCount s)
  {t with pc := s.pc + if (firstCount s).toNat < 2097152 then 184#64 else 12#64}

theorem first_effect (s : CPU) : execute firstOps s = firstTest s := by
  simp (config := {decide := true}) [execute,firstOps,firstTest,firstCount,ld,br,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Width.load,BitVec.add_assoc,Crypto.RISCV64.Branch.taken,BitVec.ult]
  all_goals split <;> simp [CPU.advance,CPU.put,BitVec.add_assoc]

def firstLog (s : CPU) : List (List Access) :=
  [[.fetch s.pc 4],[.fetch (s.pc+4) 4,.read (s.reg 21) .double],[.fetch (s.pc+8) 4]]

theorem first_events (s : CPU) : observations firstOps s = firstLog s := by
  simp (config := {decide := true}) [observations,firstOps,firstLog,ld,br,ins,lift,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]

#print axioms first_shape
#print axioms first_effect
#print axioms first_events

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64
