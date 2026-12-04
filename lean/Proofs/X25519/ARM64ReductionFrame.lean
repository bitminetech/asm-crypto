import Proofs.X25519.ARM64Reduction
import Proofs.AES128CTR.ARM64Registers

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame)

theorem reduction_destination (s : Arm64.State) :
    (runDecoded reduction s).readReg64 .x20 = s.readReg64 .x20 := by
  have frame : RegisterFrame nativeSaved s (runDecoded reduction s) := by
    apply decoded_register_frame
    decide +kernel
  exact frame.regs 20 (by decide)

private def ScalarState (before out : Arm64.State) (bytes : BitVec 64) : Prop :=
  out.mem = before.mem ∧ out.sp = before.sp ∧ out.status = before.status ∧ out.pc = before.pc + bytes

private theorem ScalarState.join {s mid out : Arm64.State} {i j : BitVec 64}
    (first : ScalarState s mid i) (later : ScalarState mid out j) :
    ScalarState s out (i + j) := by
  exact ⟨later.1.trans first.1, later.2.1.trans first.2.1, later.2.2.1.trans first.2.2.1,
    later.2.2.2.trans ((congrArg (· + j) first.2.2.2).trans (BitVec.add_assoc _ _ _))⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem fold_state (s : Arm64.State) : ScalarState s (runDecoded fold s) 32 := by
  simp (config := {decide := true}) [ScalarState, fold, Crypto.Ed25519.Freeze.ARM64.fold, runDecoded,
    Arm64.execInstWithSvc, Arm64.execBitfield, Arm64.evalBitfield, Arm64.execLogicalImm, Arm64.evalLogical,
    Arm64.execMoveWide, Arm64.execDataProc3, Arm64.execAddSubShift, Arm64.execAddSubCarry, Arm64.evalAddSub,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPState,
    BitVec.add_assoc, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x14]

private theorem offset_state (s : Arm64.State) : ScalarState s (runDecoded addOffset s) 16 := by
  simp (config := {decide := true}) [ScalarState, addOffset, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.execAddSubCarry, Arm64.evalAddSub, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPState, BitVec.add_assoc,
    Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x16]

private theorem select_state (s : Arm64.State) : ScalarState s (runDecoded select s) 24 := by
  simp (config := {decide := true}) [ScalarState, select, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalImm, Arm64.evalLogical, Arm64.execCondSelect, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPState, BitVec.add_assoc,
    Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x16]

theorem reduction_state (s : Arm64.State) :
    let out := runDecoded reduction s
    out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 104 := by
  simp only [reduction, Crypto.Poly1305.ARM64.run_append]
  exact (((fold_state _).join (fold_state _)).join (offset_state _)).join (select_state _)

end Crypto.X25519.Ladder.ARM64
