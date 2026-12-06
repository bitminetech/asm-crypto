import Proofs.Ed25519PublicKey.ARM64PointSelectTrace

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.Reference.SHA512Block (Word)

def maskTrace (pc sp address : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩, ⟨pc + 4#64, pc + 8#64, sp, sp, [⟨false, address, 1⟩]⟩,
    ⟨pc + 8#64, pc + 12#64, sp, sp, []⟩, ⟨pc + 12#64, pc + 16#64, sp, sp, []⟩,
    ⟨pc + 16#64, pc + 20#64, sp, sp, []⟩, ⟨pc + 20#64, pc + 24#64, sp, sp, []⟩,
    ⟨pc + 24#64, pc + 28#64, sp, sp, []⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem mulMask_observes (s : Arm64.State) (readable : s.mem.canRead (scalarAddress s) 1 = true) :
    observeDecoded mulMaskCode s = maskTrace s.pc s.sp (scalarAddress s) := by
  simp (config := {decide := true}) [scalarAddress, Arm64.State.readReg64, Arm64.RegFile.read] at readable
  simp (config := {decide := true}) [observeDecoded, maskTrace, instructionObservation, dataAccesses,
    mulMaskCode, scalarAddress, Arm64.execInstWithSvc, Arm64.execBitfield, Arm64.evalBitfield,
    Arm64.execLdr, Arm64.execLogicalImm, Arm64.evalLogical, Arm64.evalAddrMode, Arm64.extendVal,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.execDataProc2,
    Arm64.execAddSubShift, Arm64.execMoveWide, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized,
    Arm64.MemWidth.bytes, BitVec.add_assoc, readable]

set_option maxRecDepth 8192 in
theorem mulMask_replaysPublic (base : Word) (s : Arm64.State) (pc : s.pc = base + 236#64)
    (text : (pointMulProgram base).CodeLoaded s.mem) (live : s.status = .Running)
    (readable : s.mem.canRead (scalarAddress s) 1 = true) :
    Replay (pointMulProgram base) s mulMaskCode (maskTrace s.pc s.sp (scalarAddress s)) (maskReady s) := by
  have ran := mulMask_replays base s pc text live readable
  obtain ⟨_, left⟩ := ran.reads
  obtain ⟨_, right⟩ := ran.finish
  have full := left.append (ran.shift.append right)
  have exactTrace : _ = maskTrace s.pc s.sp (scalarAddress s) :=
    (observations_exact full).trans (mulMask_observes s readable)
  rw [exactTrace] at full
  exact full

end Crypto.Ed25519.PublicKey.ARM64
