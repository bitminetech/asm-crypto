import Proofs.KzgBatchImages.X86Start

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.BatchImages.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode restored_stack_and_link restored_register
  restored_status restored_live restored_direction)
open Crypto.Poly1305.X86_64 (caller_leave_execution)

def leave (w : Wrapper) := returnCode (locals w) (subWidth w)
def cellJump : Instr := ⟨.jmp (.rel (-25#64)), 2⟩

/-- The blob and recovery short-buffer arms have their own returns. The
cell verifier jumps back to the common epilogue after writing the status. -/
theorem leave_image :
    ((KzgVerifyBlobKzgProofBatch.Image.x86Instructions.drop 558).take 8).mapM decodeChunk = some (leave .blob) ∧
    ((KzgVerifyBlobKzgProofBatch.Image.x86ADXInstructions.drop 558).take 8).mapM decodeChunk = some (leave .blob) ∧
    ((KzgVerifyCellKzgProofBatch.Image.x86Instructions.drop 460).take 8).mapM decodeChunk = some (leave .cell) ∧
    ((KzgVerifyCellKzgProofBatch.Image.x86ADXInstructions.drop 460).take 8).mapM decodeChunk = some (leave .cell) ∧
    ((KzgVerifyCellKzgProofBatch.Image.x86Instructions.drop 469).take 1).mapM decodeChunk = some [cellJump] ∧
    ((KzgVerifyCellKzgProofBatch.Image.x86ADXInstructions.drop 469).take 1).mapM decodeChunk = some [cellJump] ∧
    ((KzgRecoverCellsAndKzgProofs.Image.x86Instructions.drop 286).take 8).mapM decodeChunk = some (leave .recover) ∧
    ((KzgRecoverCellsAndKzgProofs.Image.x86ADXInstructions.drop 286).take 8).mapM decodeChunk = some (leave .recover) := by
  decide +kernel

theorem jump_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip - 23#64) = true) :
    step cellJump s = {s with rip := s.rip - 23#64} := by
  have pc : s.rip + 2#64 + (-25#64) = s.rip - 23#64 := by bv_omega
  unfold cellJump
  rw [step_jmp_rel _ live (by rwa [pc])]
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem leave_effect (w : Wrapper) (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + locals w + 48#64)) = true) :
    let t := execute (leave w) s
    t.regs.get .rax = s.regs.get .rax ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧
    t.regs.get .rsp = s.regs.get .rsp + locals w + 56#64 ∧
    t.rip = s.mem.readSize .q (s.regs.get .rsp + locals w + 48#64) ∧ t.mem = s.mem ∧
    ∀ i : Fin 6, t.regs.get (Crypto.X86_64.savedReg i) =
      s.mem.readSize .q (s.regs.get .rsp + locals w + BitVec.ofNat 64 (8 * (5 - i.val))) := by
  dsimp only [leave]
  rw [caller_leave_execution s _ _ live target]
  obtain ⟨stack,pc,mem⟩ := restored_stack_and_link s (locals w) (subWidth w)
  exact ⟨restored_status .., (restored_live ..).trans live, restored_direction .., stack, pc,
    mem, restored_register s (locals w) (subWidth w)⟩

#print axioms leave_image
#print axioms jump_effect
#print axioms leave_effect
end Crypto.Kzg.BatchImages.X86_64
