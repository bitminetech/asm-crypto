import Proofs.BlsFp2Inverse.ARMCode
import Proofs.BlsFpInverse.ARMStandardEntry

namespace Crypto.BlsFp2Inverse.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (addImm subImm call_state)
open Crypto.BlsFp12Conjugate.ARM64 (move)

abbrev Word := BitVec 64

def savedMemory (s : State) : Memory :=
  let address := s.sp - 32#64
  s.mem.write64 address (s.readReg64 .x29)
    |>.write64 (address + 8#64) (s.readReg64 .lr)
    |>.write64 (address + 16#64) (s.readReg64 .x19)
    |>.write64 (address + 24#64) (s.readReg64 .x20)

def captured (s : State) : State := runDecoded enter s

structure Captured (s t : State) : Prop where
  output : t.readReg64 .x19 = s.readReg64 .x1
  input : t.readReg64 .x20 = s.readReg64 .x0
  stack : t.sp = s.sp - 128#64
  memory : t.mem = savedMemory s
  pc : t.pc = s.pc + 24#64
  live : t.status = s.status

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem enter_effect (s : State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp - 32#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 4, s.mem.canWrite (s.sp - 32#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    Captured s (captured s) := by
  have currentAlign : s.sp &&& 15#64 = 0#64 := by simpa [State.spAligned] using aligned
  have savedAlign : s.sp + 18446744073709551584#64 &&& 15#64 = 0#64 := by
    simpa only [BitVec.sub_eq_add_neg, show -32#64 = 18446744073709551584#64 from rfl] using frameAligned
  have w0 : s.mem.canWrite (s.sp + 18446744073709551584#64) 8 = true := by
    simpa [BitVec.sub_eq_add_neg, BitVec.add_assoc] using writable ⟨0, by decide⟩
  have w1 : s.mem.canWrite (s.sp + 18446744073709551592#64) 8 = true := by
    simpa [BitVec.sub_eq_add_neg, BitVec.add_assoc] using writable ⟨1, by decide⟩
  have w2 : s.mem.canWrite (s.sp + 18446744073709551600#64) 8 = true := by
    simpa [BitVec.sub_eq_add_neg, BitVec.add_assoc] using writable ⟨2, by decide⟩
  have w3 : s.mem.canWrite (s.sp + 18446744073709551608#64) 8 = true := by
    simpa [BitVec.sub_eq_add_neg, BitVec.add_assoc] using writable ⟨3, by decide⟩
  have allocate :
      (AddWithCarry64 (s.sp + 18446744073709551584#64) 18446744073709551519#64 true).1 =
        s.sp + 18446744073709551488#64 := by
    have delta : (AddWithCarry64 (s.sp + 18446744073709551584#64) 18446744073709551519#64 true).1 =
        s.sp + 18446744073709551584#64 - 96#64 :=
      addWithCarry64_sub _ 96#64
    rw [delta]
    bv_omega
  constructor <;>
    simp (config := { decide := true, maxDischargeDepth := 64 }) [captured, enter, runDecoded,
      execInstWithSvc, execStp, execAddSubImm, evalAddSub, execLogicalShift, evalLogical, shiftVal,
      shift64, State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.setMem, State.setPC,
      State.advancePC, RegFile.read, RegFile.write, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, MemWidth.bytes, Memory.writeSized, savedMemory, State.spAligned, currentAlign, savedAlign, canWrite_write64,
      BitVec.sub_eq_add_neg, BitVec.add_assoc, addWithCarry64_add, allocate,
      Reg.x0, Reg.x1, Reg.x19, Reg.x20, Reg.x29, Reg.lr, addImm, subImm, move, w0, w1, w2, w3]

def resolved (s : State) (slot : Slot) : Word :=
  s.readReg64 (baseRegister slot) + (byteOffset slot).zeroExtend 64

def entered (site : Site) (s : State) : State :=
  Crypto.ChaCha20.ARM64.execute (call site) (runDecoded (arguments site) s)

structure Entered (site : Site) (s t : State) : Prop where
  registers : ((List.zip [Reg.x0, .x1, .x2] site.arguments).all fun (reg, slot) =>
    t.readReg64 reg == resolved s slot) = true
  output : t.readReg64 .x19 = s.readReg64 .x19
  input : t.readReg64 .x20 = s.readReg64 .x20
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  live : t.status = s.status

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem arguments_effect (site : Site) (s : State) : Entered site s (entered site s) := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [entered, call, call_state, arguments, Site.arguments,
      baseRegister, resolved, byteOffset, runDecoded, addImm, execInstWithSvc, execAddSubImm,
      evalAddSub, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
      State.advancePC, State.setPC, RegFile.read, RegFile.write, Reg.lr, addWithCarry64_add, BitVec.add_assoc]

end Crypto.BlsFp2Inverse.ARM64
