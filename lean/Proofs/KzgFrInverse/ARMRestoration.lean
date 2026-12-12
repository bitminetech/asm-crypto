import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (restoreCode restoreState return_code restored_register savedRegister)

structure Restoration (saved current : State) : Prop where
  stack : current.sp = saved.sp - 96#64
  aligned : current.spAligned = true
  readable : ∀ i : Fin 12, current.mem.canRead (current.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true
  preserved : ∀ i : Fin 12, current.mem.read64 (current.sp + BitVec.ofNat 64 (8 * i.val)) =
    saved.readReg64 (savedRegister i.val)

theorem restore_effect {saved current : State} (ready : Restoration saved current) :
    let out := runDecoded (restoreCode 96#64) current
    out.pc = saved.readReg64 .lr ∧ out.sp = saved.sp ∧ out.mem = current.mem ∧ out.status = current.status ∧
      ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = saved.readReg64 (savedRegister i.val) := by
  have exactState : runDecoded (restoreCode 96#64) current = restoreState current 96#64 :=
    return_code current _ ready.aligned ready.readable
  dsimp only
  change (runDecoded (restoreCode 96#64) current).pc = _ ∧ _
  rw [exactState]
  refine ⟨ready.preserved 1, ?_, rfl, rfl, fun i => (restored_register current 96#64 i).trans (ready.preserved i)⟩
  change current.sp + 96#64 = saved.sp
  rw [ready.stack, BitVec.sub_add_cancel]

end Crypto.Kzg.FrInverse.ARM64
