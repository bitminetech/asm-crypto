import Proofs.KzgBatchImages.ARMStart

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.BatchImages.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.Poly1305.ARM64 (callerLeave leave_caller releaseLocals)
open Crypto.HMACSHA256.ARM64 (restoreCode return_code restoreState restored_register savedRegister)

def leave : Wrapper → List Instr
  | .blob => callerLeave 80
  | .cell => callerLeave 144
  | .recover => restoreCode 96#64

def cellJump : Instr := .b (-36#64)

theorem leave_image :
    ((KzgVerifyBlobKzgProofBatch.Image.arm64Instructions.drop 367).take 8).mapM decodeChunk = some (leave .blob) ∧
    ((KzgVerifyCellKzgProofBatch.Image.arm64Instructions.drop 460).take 8).mapM decodeChunk = some (leave .cell) ∧
    ((KzgVerifyCellKzgProofBatch.Image.arm64Instructions.drop 469).take 1).mapM decodeChunk = some [cellJump] ∧
    ((KzgRecoverCellsAndKzgProofs.Image.arm64Instructions.drop 277).take 7).mapM decodeChunk = some (leave .recover) := by
  decide +kernel

theorem jump_effect (s : State) :
    runDecoded [cellJump] s = s.setPC (s.pc - 36#64) := by
  rw [BitVec.sub_eq_add_neg]
  rfl

def frameBase (w : Wrapper) (s : State) : BitVec 64 :=
  match w with
  | .blob => s.sp + (80#12).zeroExtend 64
  | .cell => s.sp + (144#12).zeroExtend 64
  | .recover => s.sp

theorem leave_effect (w : Wrapper) (s : State)
    (align : ((frameBase w s &&& 15#64) == 0#64) = true)
    (read : ∀ i : Fin 12, s.mem.canRead (frameBase w s + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let t := runDecoded (leave w) s
    t.readReg64 .x0 = s.readReg64 .x0 ∧ t.status = s.status ∧
    t.sp = frameBase w s + 96#64 ∧ t.pc = s.mem.read64 (frameBase w s + 8#64) ∧
    t.mem = s.mem ∧ ∀ i : Fin 12, t.readReg64 (savedRegister i.val) =
      s.mem.read64 (frameBase w s + BitVec.ofNat 64 (8 * i.val)) := by
  dsimp only
  cases w
  case' blob => rw [leave, leave_caller s 80 align read]
  case' cell => rw [leave, leave_caller s 144 align read]
  case' recover => rw [leave, return_code s _ align read]
  all_goals
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
    exact restored_register _ 96#64

#print axioms leave_image
#print axioms jump_effect
#print axioms leave_effect
end Crypto.Kzg.BatchImages.ARM64
