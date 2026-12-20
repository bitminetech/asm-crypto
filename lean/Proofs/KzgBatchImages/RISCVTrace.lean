import Proofs.KzgBatchImages.RISCVCapacity
import Proofs.KzgVerifyCellKzgProofBatch.RISCVCapacity
import Proofs.Poly1305.RISCV64TraceFlow

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4800000

namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64

open Crypto.RISCV64 (CPU Access Instruction Width)
open Crypto.Poly1305.RISCV64 (Op observations)
open Crypto.BlsXmd.RISCV64 (ld ins br lift)

def guardLog (s : CPU) : List (List Access) :=
  [[.fetch s.pc 4, .read (s.reg 22) .double], [.fetch (s.pc+4) 4],
      [.fetch (s.pc+8) 4], [.fetch (s.pc+12) 4]]

theorem guard_events (s : CPU) :
    observations guardOps s = guardLog s := by
  simp (config := {decide := true}) [observations,guardOps,guardLog,ld,br,ins,lift,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]

theorem guard_same (s t : CPU) (pc : s.pc = t.pc)
    (ptr : s.reg 22 = t.reg 22) :
    observations guardOps s = observations guardOps t := by
  rw [guard_events, guard_events, guardLog, guardLog, pc, ptr]

#print axioms guard_events
#print axioms guard_same

end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64

namespace Crypto.Kzg.BatchImages.RISCV64

open Crypto.RISCV64 (CPU Access Instruction Width)
open Crypto.Poly1305.RISCV64 (Op observations)
open Crypto.BlsXmd.RISCV64 (ld ins br lift)

def guardLog (s : CPU) (blob : Bool) : List (List Access) :=
  [[.fetch s.pc 4], [.fetch (s.pc+4) 4], [.fetch (s.pc+8) 2],
      [.fetch (s.pc+10) 4, .read (s.reg (if blob then 21 else 20)) .double], [.fetch (s.pc+14) 4]]

theorem guard_events (s : CPU) (blob : Bool) :
    observations (ops blob) s = guardLog s blob := by
  cases blob <;> simp (config := {decide := true}) [observations,ops,guardOps,guardLog,ld,br,ins,lift,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]

theorem guard_same (s t : CPU) (blob : Bool) (pc : s.pc = t.pc)
    (ptr : s.reg (if blob then 21 else 20) = t.reg (if blob then 21 else 20)) :
    observations (ops blob) s = observations (ops blob) t := by
  rw [guard_events, guard_events, guardLog, guardLog, pc, ptr]

#print axioms guard_events
#print axioms guard_same

end Crypto.Kzg.BatchImages.RISCV64
