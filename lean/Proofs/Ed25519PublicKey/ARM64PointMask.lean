import Proofs.Ed25519PublicKey.ARM64PointMulImages
import Proofs.Ed25519PublicKey.ScalarSchedule

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded address_delta instructionObservation loaded_fetch_of_fetch)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt run_append Replay fragment_replay)

def maskLoadCode := mulMaskCode.take 3
def scalarShift : Arm64.Instr := .dataProc2 .W64 .LSRV .x9 .x9 .x10
def maskTailCode := mulMaskCode.drop 4

theorem mask_decodes :
    checkStraightLine pointMulProgram 236 maskLoadCode = true ∧
    decodeAt pointMulProgram 248 = some scalarShift ∧
    checkStraightLine pointMulProgram 252 maskTailCode = true := by decide +kernel

def maskLoaded (s : Arm64.State) := runDecoded maskLoadCode s
def maskShifted (s : Arm64.State) := runDecoded [scalarShift] (maskLoaded s)
def maskReady (s : Arm64.State) := runDecoded maskTailCode (maskShifted s)

def scalarAddress (s : Arm64.State) :=
  s.readReg64 .x20 + (s.readReg64 .x21 >>> (3 : Nat))

def scalarSelected (s : Arm64.State) :=
  (((s.mem.read8 (scalarAddress s)).zeroExtend 64) >>> ((s.readReg64 .x21 &&& 7#64).toNat % 64)).getLsbD 0

structure MaskLoadView (s out : Arm64.State) : Prop where
  octet : out.readReg64 .x9 = (s.mem.read8 (scalarAddress s)).zeroExtend 64
  shift : out.readReg64 .x10 = s.readReg64 .x21 &&& 7#64
  regs : out.readReg64 .x20 = s.readReg64 .x20 ∧ out.readReg64 .x21 = s.readReg64 .x21
  stack : out.sp = s.sp
  status : out.status = s.status
  mem : out.mem = s.mem
  pc : out.pc = s.pc + 12#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem maskLoaded_effect (s : Arm64.State)
    (readable : s.mem.canRead (scalarAddress s) 1 = true) : MaskLoadView s (maskLoaded s) := by
  simp (config := {decide := true}) [scalarAddress, Arm64.State.readReg64, Arm64.RegFile.read] at readable
  constructor <;> simp (config := {decide := true}) [maskLoaded, maskLoadCode, mulMaskCode, scalarAddress,
    runDecoded, Arm64.execInstWithSvc, Arm64.execBitfield, Arm64.evalBitfield, Arm64.execLdr,
    Arm64.execLogicalImm, Arm64.evalLogical, Arm64.evalAddrMode, Arm64.extendVal, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.readReg, Arm64.State.readReg64,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized, BitVec.add_assoc, readable]

theorem scalarShift_effect (s : Arm64.State) :
    runDecoded [scalarShift] s = (s.writeReg64 .x9
      (s.readReg64 .x9 >>> ((s.readReg64 .x10).toNat % 64))).advancePC := rfl

theorem armMask_shape (s : Arm64.State) : runDecoded mulMaskCode s = maskReady s := by
  rw [show mulMaskCode = maskLoadCode ++ [scalarShift] ++ maskTailCode from rfl, run_append, run_append]
  rfl

private theorem fromMaskBit (x : BitVec 64) :
    0#64 - (x &&& 1#64) = if x.getLsbD 0 then -1#64 else 0#64 := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases x.getLsbD 0 <;> decide +kernel

structure MaskTailView (s out : Arm64.State) : Prop where
  mask : out.readReg64 .x9 = if (s.readReg64 .x9).getLsbD 0 then -1#64 else 0#64
  cursor : out.readReg64 .x10 = 0#64
  index : out.readReg64 .x21 = s.readReg64 .x21
  stack : out.sp = s.sp
  status : out.status = s.status
  mem : out.mem = s.mem
  pc : out.pc = s.pc + 12#64

set_option maxRecDepth 8192 in
theorem maskTail_effect (s : Arm64.State) : MaskTailView s (runDecoded maskTailCode s) := by
  constructor <;> simp (config := {decide := true}) [maskTailCode, mulMaskCode, runDecoded,
    Arm64.execInstWithSvc, Arm64.execLogicalImm, Arm64.evalLogical, Arm64.execAddSubShift,
    Arm64.execMoveWide, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg,
    Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc,
    Crypto.ARM64.Imported.addWithCarry64_sub]
  simpa using fromMaskBit (s.regs.regs 9#5)

structure MaskResult (s out : Arm64.State) : Prop where
  mask : out.readReg64 .x9 = if scalarSelected s then -1#64 else 0#64
  cursor : out.readReg64 .x10 = 0#64
  index : out.readReg64 .x21 = s.readReg64 .x21
  stack : out.sp = s.sp
  status : out.status = s.status
  mem : out.mem = s.mem
  pc : out.pc = s.pc + 28#64

private theorem shiftedRegisters (s : Arm64.State) :
    let out := runDecoded [scalarShift] s
    out.readReg64 .x9 = s.readReg64 .x9 >>> ((s.readReg64 .x10).toNat % 64) ∧
    out.readReg64 .x21 = s.readReg64 .x21 ∧ out.sp = s.sp ∧
    out.status = s.status ∧ out.mem = s.mem ∧ out.pc = s.pc + 4#64 := by
  rw [scalarShift_effect]
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]

set_option maxRecDepth 8192 in
theorem mulMask_effect (s : Arm64.State) (readable : s.mem.canRead (scalarAddress s) 1 = true) :
    MaskResult s (maskReady s) := by
  have front := maskLoaded_effect s readable
  have shift := shiftedRegisters (maskLoaded s)
  have tail := maskTail_effect (maskShifted s)
  refine ⟨?_, tail.cursor, tail.index.trans (shift.2.1.trans front.regs.2),
    tail.stack.trans (shift.2.2.1.trans front.stack), tail.status.trans (shift.2.2.2.1.trans front.status),
    tail.mem.trans (shift.2.2.2.2.1.trans front.mem), ?_⟩
  · rw [show (maskReady s).readReg64 .x9 = _ from tail.mask,
      show (maskShifted s).readReg64 .x9 = _ from shift.1, front.octet, front.shift]
    rfl
  · rw [show (maskReady s).pc = _ from tail.pc, show (maskShifted s).pc = _ from shift.2.2.2.2.2,
      front.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl

structure MaskExecution (base : BitVec 64) (s : Arm64.State) : Prop where
  reads : ∃ events, Replay (pointMulProgram base) s maskLoadCode events (maskLoaded s)
  shift : Replay (pointMulProgram base) (maskLoaded s) [scalarShift]
    [instructionObservation scalarShift (maskLoaded s)] (maskShifted s)
  finish : ∃ events, Replay (pointMulProgram base) (maskShifted s) maskTailCode events (maskReady s)

set_option maxRecDepth 8192 in
theorem mulMask_replays (base : BitVec 64) (s : Arm64.State) (pc : s.pc = base + 236#64)
    (text : (pointMulProgram base).CodeLoaded s.mem) (live : s.status = .Running)
    (readable : s.mem.canRead (scalarAddress s) 1 = true) : MaskExecution base s := by
  have first := maskLoaded_effect s readable
  have firstPC : (maskLoaded s).pc = base + 248#64 := by rw [first.pc, pc, BitVec.add_assoc]; rfl
  have da : ((maskLoaded s).pc - base).toNat = 248 := by rw [firstPC, address_delta]; rfl
  have loadText : (pointMulProgram base).CodeLoaded (maskLoaded s).mem := first.mem.symm ▸ text
  have fetched : (pointMulProgram base).fetch (maskLoaded s).pc = some scalarShift := by
    change ((pointMulProgram base).readWordOff ((maskLoaded s).pc - base).toNat).bind Arm64.decode = _
    rw [da]
    exact mask_decodes.2.1
  have shifted := shiftedRegisters (maskLoaded s)
  have shiftedLive : (maskShifted s).status = .Running := shifted.2.2.2.1.trans (first.status.trans live)
  have nextPC : (maskShifted s).pc = base + 252#64 := by
    rw [show (maskShifted s).pc = _ from shifted.2.2.2.2.2, firstPC, BitVec.add_assoc]
    rfl
  have shiftedText : (pointMulProgram base).CodeLoaded (maskShifted s).mem :=
    shifted.2.2.2.2.1.symm ▸ loadText
  have tail := maskTail_effect (maskShifted s)
  exact ⟨fragment_replay mask_decodes.1 pc text (first.status.trans live),
    .step (first.status.trans live) fetched (loaded_fetch_of_fetch loadText fetched) (.nil _ shiftedLive),
    fragment_replay mask_decodes.2.2 nextPC shiftedText (tail.status.trans shiftedLive)⟩

end Crypto.Ed25519.PublicKey.ARM64
