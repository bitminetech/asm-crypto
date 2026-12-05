import Proofs.BlsFpPow.ARMTable
import Proofs.BlsFpPow.ARMControl
import Proofs.HMACSHA256.ARM64Return

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Crypto.HMACSHA256.ARM64 (restoreCode restoreState return_code)
open Crypto.Poly1305.ARM64 (addImm run_append)
open Crypto.X25519.Mul.ARM64 (movz)

def selectIndex : List Instr :=
  [movz .x9 48, .dataProc3 .W64 .MADD .x9 .x22 .x9 .xzr, addImm .x9 .x9 48]

def copyPointers : List Instr :=
  [.addSubExt .W64 .ADD .x9 .sp .x9 .UXTX 0, addImm .x11 .x9 0, addImm .x12 .sp 0]

def multiplyPointers : List Instr :=
  [.addSubExt .W64 .ADD .x2 .sp .x9 .UXTX 0, addImm .x0 .sp 0, addImm .x1 .sp 0]

def outputPointers : List Instr := [addImm .x11 .sp 0, addImm .x12 .x19 0]

def leave : List Instr := [addImm .sp .sp 816] ++ restoreCode 96#64

set_option maxRecDepth 10000 in
theorem pointer_sites :
    rangeAt 224 6 = some (selectIndex ++ copyPointers) ∧ rangeAt 248 6 = some copy48 ∧
    rangeAt 368 6 = some (selectIndex ++ multiplyPointers) ∧ rangeAt 404 2 = some outputPointers ∧
    rangeAt 412 6 = some copy48 ∧ rangeAt 436 8 = some leave := by
  decide +kernel

def tableOffset (i : Nat) : Word := BitVec.ofNat 64 (48 + 48 * i)

structure IndexFrame (s t : State) (i : Nat) : Prop where
  offset : t.readReg64 .x9 = tableOffset i
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  status : t.status = s.status
  pc : t.pc = s.pc + 12#64

theorem select_index (s : State) (i : Nat) (index : s.readReg64 .x22 = BitVec.ofNat 64 i) :
    IndexFrame s (runDecoded selectIndex s) i := by
  change s.regs.regs 22#5 = _ at index
  constructor <;>
    simp (config := {decide := true}) [selectIndex, movz, addImm, runDecoded, execInstWithSvc, evalAddSub,
      execMoveWide, execDataProc3, execAddSubImm, State.advancePC, State.readReg64, State.writeReg64,
      State.readReg, State.writeReg, RegFile.read, RegFile.write, Reg.x9, Reg.x22,
      addWithCarry64_add, index, tableOffset, BitVec.add_assoc]
  rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.mul_comm, BitVec.add_comm]

structure CopyPointers (s t : State) (sourceAddress targetAddress : Word) (bytes : Word) : Prop where
  source : pairSource t = sourceAddress
  target : pairTarget t = targetAddress
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  status : t.status = s.status
  pc : t.pc = s.pc + bytes

theorem copy_pointers (s : State) (offset : Word) (index : s.readReg64 .x9 = offset) :
    CopyPointers s (runDecoded copyPointers s) (s.sp + offset) s.sp 12#64 := by
  change s.regs.regs 9#5 = _ at index
  constructor <;>
    simp (config := {decide := true}) [copyPointers, runDecoded, execInstWithSvc, execAddSubExt,
      execAddSubImm, extendVal, evalAddSub, addImm, State.advancePC, State.readReg64, State.writeReg64,
      State.readReg, State.writeReg, RegFile.read, RegFile.write, Reg.x9, Reg.x11, Reg.x12,
      pairSource, pairTarget, addWithCarry64_add, index, BitVec.add_assoc]

theorem multiply_pointers (s : State) (offset : Word) (index : s.readReg64 .x9 = offset) :
    Args s (runDecoded multiplyPointers s) s.sp s.sp (s.sp + offset) := by
  change s.regs.regs 9#5 = _ at index
  constructor <;>
    simp (config := {decide := true}) [multiplyPointers, runDecoded, execInstWithSvc, execAddSubExt,
      execAddSubImm, extendVal, evalAddSub, addImm, State.advancePC, State.readReg64, State.writeReg64,
      State.readReg, State.writeReg, RegFile.read, RegFile.write, Reg.x9, Reg.x0, Reg.x1, Reg.x2,
      addWithCarry64_add, index, BitVec.add_assoc]

theorem output_pointers (s : State) :
    CopyPointers s (runDecoded outputPointers s) s.sp (s.readReg64 .x19) 8#64 := by
  constructor <;>
    simp (config := {decide := true}) [outputPointers, pairSource, pairTarget, addImm, runDecoded,
      execInstWithSvc, execAddSubImm, evalAddSub, State.advancePC, State.readReg64, State.writeReg64,
      State.readReg, State.writeReg, RegFile.read, RegFile.write, Reg.x11, Reg.x12, Reg.x19,
      addWithCarry64_add, BitVec.add_assoc]

private theorem stack_update_memory (s : State) (address : Word) :
    ((s.writeReg64 .sp address).advancePC).mem = s.mem := by
  cases s
  rfl

private theorem stack_update_value (s : State) (address : Word) :
    ((s.writeReg64 .sp address).advancePC).sp = address := by
  cases s
  rfl

set_option maxRecDepth 10000 in
theorem leave_effect (s : State)
    (aligned : (s.sp + 816#64) &&& 15#64 = 0#64)
    (readable : ∀ i : Fin 12, s.mem.canRead (s.sp + 816#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded leave s = restoreState ((s.writeReg64 .sp (s.sp + 816#64)).advancePC) 96#64 := by
  have push : runDecoded [addImm .sp .sp 816] s = (s.writeReg64 .sp (s.sp + 816#64)).advancePC := by
    change (s.writeReg64 .sp (AddWithCarry64 s.sp 816#64 false).1).advancePC = _
    rw [addWithCarry64_add]
  rw [leave, run_append, push]
  let ready := (s.writeReg64 .sp (s.sp + 816#64)).advancePC
  have readyAlignment : ready.spAligned = true := by
    change ((s.sp + 816#64) &&& 15#64 == 0#64) = true
    exact beq_iff_eq.mpr aligned
  have savedMem : ready.mem = s.mem := stack_update_memory s _
  have savedSp : ready.sp = s.sp + 816#64 := stack_update_value s _
  have savedReadable (i : Fin 12) : ready.mem.canRead (ready.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [savedMem, savedSp]
    exact readable i
  exact return_code ready 96#64 readyAlignment savedReadable

end Crypto.BlsFpPow.ARM64
