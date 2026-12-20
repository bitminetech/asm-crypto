import Proofs.KzgBatchImages.RISCVStart

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.BatchImages.RISCV64
open Crypto.RISCV64 (CPU Addr Instruction reg_put reg_advance)
open Crypto.Poly1305.RISCV64 (Op execute callerLeave caller_leave_execution
  caller_return_slot caller_return_stack caller_return_pc caller_return_memory
  frameSlotAddress reloadedFrame reloadSlot)
open Crypto.HMACSHA256.RISCV64 (frameSlots FrameSlot)
open Crypto.BlsXmd.RISCV64 (ins lift)
open Crypto.AES128CTR.RISCV64 (decodeChunk)

def leave (w : Wrapper) := callerLeave (locals w)
def cellJump := ins (.jump (-32#64)) 2

theorem leave_image :
    ((KzgVerifyBlobKzgProofBatch.Image.riscvInstructions.drop 415).take 15).mapM decodeChunk =
      some ((leave .blob).map Crypto.AES128CTR.RISCV64.Op.core) ∧
    ((KzgVerifyCellKzgProofBatch.Image.riscvInstructions.drop 450).take 15).mapM decodeChunk =
      some ((leave .cell).map Crypto.AES128CTR.RISCV64.Op.core) ∧
    ((KzgVerifyCellKzgProofBatch.Image.riscvInstructions.drop 466).take 1).mapM decodeChunk =
      some [Crypto.AES128CTR.RISCV64.Op.core cellJump] ∧
    ((KzgRecoverCellsAndKzgProofs.Image.riscvInstructions.drop 375).take 15).mapM decodeChunk =
      some ((leave .recover).map Crypto.AES128CTR.RISCV64.Op.core) := by
  decide +kernel

theorem jump_effect (s : CPU) :
    execute [cellJump] s = {s with pc := s.pc - 32#64} := by
  rw [BitVec.sub_eq_add_neg]
  rfl

theorem leave_effect (w : Wrapper) (s : CPU) :
    let t := execute (leave w) s
    t.reg 10 = s.reg 10 ∧ t.reg 2 = s.reg 2 + BitVec.ofNat 64 (locals w + 112) ∧
    t.pc = s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (locals w)) &&& ~~~(1#64) ∧
    t.mem = s.mem ∧ ∀ slot ∈ frameSlots, t.reg slot.register =
      s.mem.read64 (frameSlotAddress (locals w) s slot) := by
  refine ⟨?_, caller_return_stack .., caller_return_pc .., caller_return_memory ..,
    caller_return_slot (locals w) s⟩
  rw [leave, caller_leave_execution]
  simp (config := {decide := true}) [reloadedFrame, frameSlots, reloadSlot, CPU.reg,
    CPU.put, CPU.advance]

#print axioms leave_image
#print axioms jump_effect
#print axioms leave_effect
end Crypto.Kzg.BatchImages.RISCV64
