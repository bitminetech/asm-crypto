import Proofs.BlsClearCofactor.RISCVAmbient
import Proofs.BlsPsi.RISCVAmbientSchedule
import Proofs.BlsPsi2.RISCVAmbientSchedule

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsClearCofactor.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsClearCofactorImage
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)

open Crypto.RISCV64 (MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)

variable {scope : BorrowScope} {p : Addr} {P : Addr → Prop}
  {env : MemorySchedule P} {tick : Nat} {m m' : Machine}
  {s t : CPU} {e f : Trace} {base : Addr}


theorem multiply_byte (run : BlsPsi.RISCV64.MultiplySailPath env tick m s e m' t)
    (rights : Permits scope e) (fixed : Fixed env p) (away : ¬scope.exclusive p) :
    t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | segment a _ ih => exact (ih rights.right).trans (aes_byte a rights.left fixed away)

variable {sc : BorrowScope} {sched : MemorySchedule sc.protected}

theorem psi_byte (run : BlsPsi.RISCV64.SailPath sched base tick m s e m' t)
    (rights : Permits scope e) (fixed : Fixed sched p) (away : ¬scope.exclusive p) :
    t.mem.cells p = s.mem.cells p := by
  induction run with
  | wrapper a | negate a => exact aes_byte a rights fixed away
  | affine a => exact affine_byte a rights fixed away
  | multiply a => exact multiply_byte a rights fixed away
  | append _ _ front back => exact (back rights.right).trans (front rights.left)

#print axioms psi_byte
end Crypto.BlsClearCofactor.RISCV64
