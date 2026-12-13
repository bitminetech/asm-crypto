import Proofs.HMACSHA256.ARM64FinishProfileBody
import Proofs.HMACSHA256.ARM64KeyResources

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference
open Crypto.ARM64.SHA (PreservedVectors)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

/-- The platform state preserved across the two SHA calls and every local span. -/
structure FinishPlatform (s out : Arm64.State) : Prop where
  x18 : out.readReg64 (.gpr 18#5) = s.readReg64 (.gpr 18#5)
  vectors : PreservedVectors s out
  fpsr : out.fpsr = s.fpsr
  tls : out.tpidrEl0 = s.tpidrEl0

theorem FinishPlatform.refl (s : Arm64.State) : FinishPlatform s s :=
  ⟨rfl, fun _ _ _ => rfl, rfl, rfl⟩

theorem FinishPlatform.trans {s mid out : Arm64.State}
    (after : FinishPlatform mid out) (before : FinishPlatform s mid) :
    FinishPlatform s out :=
  ⟨after.x18.trans before.x18, after.vectors.trans before.vectors,
    after.fpsr.trans before.fpsr, after.tls.trans before.tls⟩

private theorem local_platform {s out : Arm64.State} (same : keyPlatform out = keyPlatform s) :
    FinishPlatform s out := by
  refine ⟨congrArg Prod.fst same, ?_, congrArg (fun p => p.2.2.1) same,
    congrArg (fun p => p.2.2.2) same⟩
  intro r _ _
  exact congrArg (fun x => x.2.1.read r) same

private theorem sha_platform {fast s out message} (result : FinishSHAResult fast s out message) :
    FinishPlatform s.cpu out.cpu :=
  ⟨congrFun result.saved ⟨0, by decide⟩, result.vectors, result.fpsr, result.tls⟩

theorem finish_entry_platform (s : Arm64.State) : FinishPlatform s (enteredState s 224#64) := by
  apply local_platform
  simp (config := {decide := true}) [keyPlatform, enteredState, Arm64.Reg.x29, Arm64.Reg.sp,
    Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.setMem, Arm64.State.setPC,
    Arm64.RegFile.read, Arm64.RegFile.write]

theorem finish_exit_platform {s out : Arm64.State} (same : keyPlatform out = keyPlatform s) :
    FinishPlatform s out := local_platform same

private theorem finish_header_platform {s out : Arm64.State}
    (run : runRange finish 0x2c 6 s = some out) : FinishPlatform s out := by
  have decoded : decodeRange finish 0x2c 6 = some [
      .moveWide .W64 .MOVZ .x9 120#16 0, .str .X64 .x9 (.Offset .sp 96#64),
      .moveWide .W64 .MOVZ .x9 24#16 0, .str .X64 .x9 (.Offset .sp 104#64),
      .moveWide .W64 .MOVZ .x9 96#16 0, .str .X64 .x9 (.Offset .sp 112#64)] := by decide +kernel
  have keepMov (v : BitVec 16) (t : Arm64.State) :
      FinishPlatform t (Arm64.execInstWithSvc Arm64.noSyscalls (.moveWide .W64 .MOVZ .x9 v 0) t) := by
    apply local_platform
    simp (config := {decide := true}) [keyPlatform, Arm64.execInstWithSvc, Arm64.execMoveWide,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.advancePC,
      Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x9]
  have keepStore (a : Addr) (t : Arm64.State) :
      FinishPlatform t (Arm64.execInstWithSvc Arm64.noSyscalls (.str .X64 .x9 (.Offset .sp a)) t) := by
    apply local_platform
    simp only [Arm64.execInstWithSvc, Arm64.execStr, Arm64.evalAddrMode]
    split <;> try rfl
    split <;> rfl
  rw [runRange, decoded] at run
  cases run
  exact (keepStore 112#64 _).trans ((keepMov 96#16 _).trans ((keepStore 104#64 _).trans
    ((keepMov 24#16 _).trans ((keepStore 96#64 _).trans (keepMov 120#16 _)))))

private theorem finish_mask_platform {s out : Arm64.State}
    (run : runRange finish 0x44 4 s = some out) : FinishPlatform s out := by
  cases Option.some.inj (run.symm.trans (opad_setup s))
  apply local_platform
  simp (config := {decide := true}) [keyPlatform, opadStart, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x11,
    Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

private def finishPadInstructions (a : Addr) : List Arm64.Instr := [
  .ldp .W64 false .x9 .x10 (.Offset .x19 a),
  .logicalShift .W64 .EOR .x9 .x9 .x11 .LSL 0,
  .logicalShift .W64 .EOR .x10 .x10 .x11 .LSL 0,
  .stp .W64 .x9 .x10 (.Offset .x8 a)]

private theorem finish_pair_platform (s : Arm64.State) (a : Addr) :
    FinishPlatform s (runDecoded (finishPadInstructions a) s) := by
  have ld (t : Arm64.State) :
      FinishPlatform t (Arm64.execInstWithSvc Arm64.noSyscalls (.ldp .W64 false .x9 .x10 (.Offset .x19 a)) t) := by
    apply local_platform
    simp only [Arm64.execInstWithSvc, Arm64.execLdp, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
      Arm64.AddrMode.baseReg]
    split <;> try rfl
    split <;> try contradiction
    split <;> simp (config := {decide := true}) [keyPlatform, Arm64.State.writeReg, Arm64.State.writeReg64,
        Arm64.State.readReg64, Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read,
        Arm64.RegFile.write, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.State.setStatus]
  have st (t : Arm64.State) :
      FinishPlatform t (Arm64.execInstWithSvc Arm64.noSyscalls (.stp .W64 .x9 .x10 (.Offset .x8 a)) t) := by
    apply local_platform
    simp only [Arm64.execInstWithSvc, Arm64.execStp, Arm64.evalAddrMode]
    split <;> try rfl
    split <;> rfl
  have xor (t : Arm64.State) (rd : BitVec 5) (ne : (18#5 : BitVec 5) ≠ rd) :
      FinishPlatform t (Arm64.execInstWithSvc Arm64.noSyscalls
        (.logicalShift .W64 .EOR (.gpr rd) (.gpr rd) .x11 .LSL 0) t) := by
    apply local_platform
    by_cases z : rd = 31#5 <;>
      simp [Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.State.writeReg, keyPlatform,
      Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.advancePC, Arm64.State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write, ne, z]
  exact (st _).trans ((xor _ 10#5 (by decide)).trans ((xor _ 9#5 (by decide)).trans (ld _)))

private theorem finish_platform_append (a b : List Arm64.Instr) (s : Arm64.State) :
    runDecoded (a ++ b) s = runDecoded b (runDecoded a s) := by
  induction a generalizing s <;> simp_all [runDecoded]

private theorem finish_pad_platform {s out : Arm64.State}
    (run : runRange finish 0x54 16 s = some out) : FinishPlatform s out := by
  have decoded : decodeRange finish 0x54 16 = some
      (finishPadInstructions 0#64 ++ finishPadInstructions 16#64 ++
        finishPadInstructions 32#64 ++ finishPadInstructions 48#64) := by decide +kernel
  rw [runRange, decoded] at run
  cases run
  simp only [finish_platform_append]
  exact (finish_pair_platform _ 48#64).trans ((finish_pair_platform _ 32#64).trans
    ((finish_pair_platform _ 16#64).trans (finish_pair_platform _ 0#64)))

theorem ProfileFinishBody.platform {fast os base s out inner key}
    (body : ProfileFinishBody fast os base s out inner key) : FinishPlatform s.cpu out.cpu := by
  have before : FinishPlatform s.cpu (profileInnerCall os fast base s.cpu) := by
    apply local_platform
    simp (config := {decide := true}) [profileInnerCall, innerCallState, keyPlatform, Arm64.Reg.x1,
      Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.lr, Arm64.State.writeReg64, Arm64.State.readReg64,
      Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]
  have after : FinishPlatform body.outerList (profileOuterCall os fast base body.outerList) := by
    apply local_platform
    simp (config := {decide := true}) [profileOuterCall, outerCallState, keyPlatform, Arm64.Reg.x0,
      Arm64.Reg.x1, Arm64.Reg.lr, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write]
  exact (sha_platform body.outerResult).trans (after.trans ((finish_pad_platform body.writePad).trans
    ((finish_mask_platform body.preparePad).trans ((finish_header_platform body.writeHeader).trans
      ((sha_platform body.innerResult).trans before)))))

end Crypto.HMACSHA256.ARM64
