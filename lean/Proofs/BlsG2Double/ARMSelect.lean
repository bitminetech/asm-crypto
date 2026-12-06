import Proofs.BlsG2Double.ARMCode

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG2Double.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add subtract_one)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305 (Word)

def original (s : State) : Word := s.readReg64 .x13
def computed (s : State) : Word := s.readReg64 .x11
def target (s : State) : Word := s.readReg64 .x12

def selectedWord (s : State) (offset : Word) : Word :=
  if s.pstate.z then s.mem.read64 (original s + offset) else s.mem.read64 (computed s + offset)

structure SelectionPair (s t : State) : Prop where
  memory : t.mem = (s.mem.write64 (target s) (selectedWord s 0#64)).write64
    (target s + 8#64) (selectedWord s 8#64)
  original : original t = original s + 16#64
  computed : computed t = computed s + 16#64
  target : target t = target s + 16#64
  counter : t.readReg64 .x14 = s.readReg64 .x14 - 1#64
  pc : t.pc = s.pc + 24#64
  sp : t.sp = s.sp
  flag : t.pstate.z = s.pstate.z
  live : t.status = s.status

theorem select_pair (s : State)
    (originalLo : s.mem.canRead (original s) 8 = true)
    (originalHi : s.mem.canRead (original s + 8#64) 8 = true)
    (computedLo : s.mem.canRead (computed s) 8 = true)
    (computedHi : s.mem.canRead (computed s + 8#64) 8 = true)
    (targetLo : s.mem.canWrite (target s) 8 = true)
    (targetHi : s.mem.canWrite (target s + 8#64) 8 = true) :
    SelectionPair s (runDecoded selectPair s) := by
  simp (config := {decide := true}) [original, computed, target, State.readReg64, Arm64.RegFile.read]
    at originalLo originalHi computedLo computedHi targetLo targetHi
  constructor <;>
    simp (config := {decide := true}) [selectPair, selectedWord, original, computed, target, runDecoded,
      Arm64.execInstWithSvc, Arm64.execStp, Arm64.execLdp, Arm64.execCondSelect, Arm64.ConditionHolds,
      Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      State.writeReg, State.writeReg64, State.readReg, State.readReg64, State.advancePC, State.setMem,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.Memory.readSized, Arm64.Memory.writeSized,
      originalLo, originalHi, computedLo, computedHi, targetLo, targetHi, BitVec.add_assoc, subtract_one]

structure PreparedSelection (s t : State) : Prop where
  memory : t.mem = s.mem
  original : original t = s.readReg64 .x20
  computed : computed t = s.sp + 672#64
  target : target t = s.readReg64 .x19
  counter : t.readReg64 .x14 = 18#64
  pc : t.pc = s.pc + 16#64
  sp : t.sp = s.sp
  flag : t.pstate.z = s.pstate.z
  live : t.status = s.status

theorem select_addresses (s : State) : PreparedSelection s (runDecoded selectArgs s) := by
  constructor <;>
    simp (config := {decide := true}) [selectArgs, original, computed, target, addImm, move, runDecoded,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execLogicalShift, Arm64.execMoveWide,
      Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, State.readReg, State.readReg64,
      State.writeReg, State.writeReg64, State.setPC, State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
      addWithCarry64_add, BitVec.add_assoc] <;> rfl

end Crypto.BlsG2Double.ARM64
