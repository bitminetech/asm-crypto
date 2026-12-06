import Proofs.BlsG1Add.ARMSelectorInfinity
import Proofs.AES128CTR.ARM64Registers

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

namespace Crypto.BlsG1Add.ARM64

open Arm64 (State Reg Instr)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFpSub.ARM64 (Reads)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.AES128CTR.ARM64 (RegisterFrame preservesRegisters decoded_register_frame)

structure ScanEffect (s t : State) (width : Word) : Prop where
  mem : t.mem = s.mem
  sp : t.sp = s.sp
  pc : t.pc = s.pc + width
  live : t.status = s.status

theorem equality_scan_effect (s : State) (left right : BitVec 12) (dst : BitVec 5) (fixed : dst ≠ 31#5)
    (a : Reads s.mem (s.readReg64 .x3 + left.zeroExtend 64))
    (b : Reads s.mem (s.readReg64 .x3 + right.zeroExtend 64)) :
    ScanEffect s (runDecoded (equalityCheck left right (.gpr dst)) s) 92#64 := by
  have a₀ := a 0
  have a₁ := a 1
  have a₂ := a 2
  have a₃ := a 3
  have a₄ := a 4
  have a₅ := a 5
  have b₀ := b 0
  have b₁ := b 1
  have b₂ := b 2
  have b₃ := b 3
  have b₄ := b 4
  have b₅ := b 5
  simp (config := {decide := true}) [State.readReg64, Arm64.RegFile.read, BitVec.add_assoc] at a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅
  constructor <;>
    simp (config := {decide := true}) [equalityCheck, isZero, compare, equalityScan, equalityPair, loadPair, addImm, logic,
    runDecoded, xorWords, Words.orReduce, readWords, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.execCondSelect, State.setPState, Arm64.execMoveWide, Arm64.execLdp, Arm64.execLogicalShift,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Memory.readSized, BitVec.add_assoc, BitVec.or_assoc, addWithCarry64_add,
    a₀, a₁, a₂, a₃, a₄, a₅, b₀, b₁, b₂, b₃, b₄, b₅]

theorem infinity_scan_effect (s : State) (second : Bool) (dst : BitVec 5) (fixed : dst ≠ 31#5)
    (read : Reads s.mem (s.readReg64 (sourceRegister second) + 96#64)) :
    ScanEffect s (runDecoded (infinityCheck (sourceRegister second) (.gpr dst)) s) 52#64 := by
  have r₀ := read 0
  have r₁ := read 1
  have r₂ := read 2
  have r₃ := read 3
  have r₄ := read 4
  have r₅ := read 5
  cases second <;>
    simp (config := {decide := true}) [sourceRegister, State.readReg64, Arm64.RegFile.read, BitVec.add_assoc]
      at r₀ r₁ r₂ r₃ r₄ r₅ <;>
    constructor <;>
    simp (config := {decide := true}) [infinityCheck, isZero, compare, infinityScan, sourceRegister, BlsG1Double.ARM64.testPair,
      addImm, runDecoded, Words.orReduce, readWords, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, Arm64.execCondSelect, State.setPState, Arm64.execMoveWide, Arm64.execLdp, Arm64.execLogicalShift,
      Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, State.readReg, State.readReg64, State.writeReg,
      State.writeReg64, State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Memory.readSized, BitVec.add_assoc, BitVec.or_assoc, addWithCarry64_add,
      r₀, r₁, r₂, r₃, r₄, r₅]

def keepPredicatesExcept (changed r : Nat) : Bool := r != changed && (r ≤ 7 || 18 ≤ r)

theorem equal_s_frame (s : State) :
    RegisterFrame (keepPredicatesExcept 4) s (runDecoded (equalityCheck 192#12 240#12 .x4) s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

theorem equal_u_frame (s : State) :
    RegisterFrame (keepPredicatesExcept 5) s (runDecoded (equalityCheck 96#12 144#12 .x5) s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

theorem second_infinity_frame (s : State) :
    RegisterFrame (keepPredicatesExcept 6) s (runDecoded (infinityCheck .x1 .x6) s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

theorem first_infinity_frame (s : State) :
    RegisterFrame (keepPredicatesExcept 7) s (runDecoded (infinityCheck .x0 .x7) s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

end Crypto.BlsG1Add.ARM64
