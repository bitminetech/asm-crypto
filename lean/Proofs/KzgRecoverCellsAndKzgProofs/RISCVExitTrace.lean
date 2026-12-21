import Proofs.KzgRecoverCellsAndKzgProofs.RISCVDenial

set_option autoImplicit false
set_option maxRecDepth 45000
set_option maxHeartbeats 8000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.ExitTrace

open Crypto.RISCV64 (CPU Access Instruction reg_put reg_advance pc_advance)
open Crypto.Poly1305.RISCV64 (execute callerLeave scalar)
open Crypto.HMACSHA256.RISCV64 (frameSlots FrameSlot)
open Crypto.Kzg.BatchImages.RISCV64 (leave locals)
open Crypto.AES128CTR.RISCV64 (Op observations observations_append runDecoded)
open Crypto.BlsXmd.RISCV64 (li ins lift)

open Blocks (lower)

theorem return_events (s t : CPU) (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations ((leave .recover).map lower) s = observations ((leave .recover).map lower) t := by
  simp (config := {decide := true}) [leave,locals,callerLeave,frameSlots,observations,lower,scalar,
    Op.accesses,Op.step,Crypto.Poly1305.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Op.accesses,Instruction.step,pc,sp,reg_put,pc_advance,reg_advance]

#print axioms return_events
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.ExitTrace
