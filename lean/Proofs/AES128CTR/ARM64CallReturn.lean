import Proofs.AES128CTR.ARM64Entry
import Proofs.ChaCha20.XorMemory

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.ChaCha20 (atByte)
open Crypto.HMACSHA256.ARM64 (restored_register savedRegister)
open Crypto.Poly1305.ARM64 (callerLeave leave_caller releaseLocals)

theorem caller_restores_with_status (s ready : Arm64.State) (locals : BitVec 12)
    (frameAligned : savedFrame s &&& 15#64 = 0#64)
    (permission : ∀ i : Fin 12, ready.mem.canRead (atByte (savedFrame s) (8 * i.val)) 8 = true)
    (values : ∀ i : Fin 12, ready.mem.read64 (atByte (savedFrame s) (8 * i.val)) = s.readReg64 (savedRegister i.val))
    (sp : ready.sp = savedFrame s - locals.zeroExtend 64) (live : ready.status = s.status) :
    let out := runDecoded (callerLeave locals) ready
    out.readReg64 .x0 = ready.readReg64 .x0 ∧
    out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.mem = ready.mem ∧
    (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) := by
  let released := releaseLocals ready locals
  have top : released.sp = savedFrame s := by
    change ready.sp + locals.zeroExtend 64 = _
    rw [sp, BitVec.sub_add_cancel]
  have aligned : ((ready.sp + locals.zeroExtend 64) &&& 15#64 == 0#64) = true := by
    change (released.sp &&& 15#64 == 0#64) = true
    rw [top, frameAligned]
    rfl
  have grants (i : Fin 12) : ready.mem.canRead (ready.sp + locals.zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    change released.mem.canRead (atByte released.sp (8 * i.val)) 8 = true
    rw [top]
    exact permission i
  have stored (i : Fin 12) : released.mem.read64 (atByte released.sp (8 * i.val)) = s.readReg64 (savedRegister i.val) := by
    rw [top]
    exact values i
  dsimp only
  rw [leave_caller ready locals aligned grants]
  refine ⟨?_, stored 1, ?_, live, rfl, ?_⟩
  · simp (config := {decide := true}) [Crypto.HMACSHA256.ARM64.restoreState,
      Crypto.HMACSHA256.ARM64.restoreRegs, releaseLocals, Arm64.State.readReg64,
      Arm64.State.writeReg64, Arm64.State.setPC, Arm64.State.advancePC, Arm64.RegFile.read,
      Arm64.RegFile.write, Arm64.Reg.x0]
  · change released.sp + 96#64 = _
    rw [top, savedFrame, BitVec.sub_add_cancel]
  · intro i
    exact (restored_register released 96#64 i).trans (stored i)

theorem caller_restores (s ready : Arm64.State) (locals : BitVec 12)
    (frameAligned : savedFrame s &&& 15#64 = 0#64)
    (permission : ∀ i : Fin 12, ready.mem.canRead (atByte (savedFrame s) (8 * i.val)) 8 = true)
    (values : ∀ i : Fin 12, ready.mem.read64 (atByte (savedFrame s) (8 * i.val)) = s.readReg64 (savedRegister i.val))
    (sp : ready.sp = savedFrame s - locals.zeroExtend 64) (live : ready.status = s.status) :
    let out := runDecoded (callerLeave locals) ready
    out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.mem = ready.mem ∧
    (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) :=
  (caller_restores_with_status s ready locals frameAligned permission values sp live).2

end Crypto.AES128CTR.ARM64
