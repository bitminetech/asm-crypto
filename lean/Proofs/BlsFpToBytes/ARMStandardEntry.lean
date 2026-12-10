import Proofs.BlsFpToBytes.ARMStandardCode
import Proofs.BlsFpCanonical.ARMStandardEntry

namespace Crypto.BlsFpToBytes.ARM64.StandardCall

open Arm64 (State)
open Crypto.BlsFpToBytes.Standard
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (enteredState enter_code frameMem)

abbrev Word := BitVec 64

def locals (s : State) : Word := s.sp - 144#64

def prepared (s : State) : State :=
  let address := s.sp - 48#64
  (((s.writeReg64 .sp address).writeReg64 .x19 (s.readReg64 .x1)).writeReg64 .x1 address).setPC (s.pc + 16#64)

def entered (s : State) : State := prepared (enteredState s 96#64)
def called (s : State) : State := runDecoded [call] (entered s)

theorem entry_effect (s : State) (aligned : s.spAligned = true)
    (savedAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded beforeCall s = entered s := by
  rw [beforeCall, Crypto.Poly1305.ARM64.run_append, enter_code _ _ aligned savedAligned write, entered]
  rw [show runDecoded [.addSubImm .W64 .SUB .sp .sp 48 false,
      .logicalShift .W64 .ORR .x19 .xzr .x1 .LSL 0,
      .logicalShift .W64 .ORR .x0 .xzr .x0 .LSL 0,
      .addSubImm .W64 .ADD .x1 .sp 0 false] (enteredState s 96#64) =
      runDecoded [.logicalShift .W64 .ORR .x19 .xzr .x1 .LSL 0,
      .logicalShift .W64 .ORR .x0 .xzr .x0 .LSL 0,
      .addSubImm .W64 .ADD .x1 .sp 0 false]
        (runDecoded [.addSubImm .W64 .SUB .sp .sp 48 false] (enteredState s 96#64)) from rfl,
    Crypto.BlsFpCanonical.ARM64.StandardCall.allocate]
  simp [prepared, runDecoded, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.setPC, Arm64.State.advancePC, Arm64.Reg.x0, Arm64.Reg.x19, Arm64.Reg.xzr,
    Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc,
    Crypto.BlsFpCanonical.ARM64.StandardCall.argumentAddress]
  funext i
  by_cases h : i = 1#5 <;> by_cases j : i = 0#5 <;> simp_all

structure EntryFacts (s : State) : Prop where
  stack : (entered s).sp = locals s
  destination : (entered s).readReg64 .x1 = locals s
  input : (entered s).readReg64 .x0 = s.readReg64 .x0
  retained : (entered s).readReg64 .x19 = s.readReg64 .x1
  pc : (entered s).pc = s.pc + 44#64
  live : (entered s).status = s.status
  memory : (entered s).mem = frameMem s 96#64

theorem entry_facts (s : State) : EntryFacts s := by
  have stack : s.sp - 96#64 - 48#64 = locals s := by rw [BitVec.sub_sub]; rfl
  constructor <;> simp [entered, prepared, enteredState, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setMem, Arm64.State.setPC,
    Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x19, Arm64.Reg.x29, Arm64.RegFile.read, Arm64.RegFile.write,
    stack, BitVec.add_assoc]

def canonicalBase (base : Word) : Word := base + BitVec.ofInt 64 arm64CanonicalDelta

theorem call_effect (base : Word) (s : State) (entry : s.pc = base) :
    called s = ((entered s).writeReg64 .lr (base + 48#64)).setPC (canonicalBase base) := by
  have pc := (entry_facts s).pc
  rw [entry] at pc
  simp [called, call, runDecoded, Arm64.execInstWithSvc, Arm64.State.setPC, Arm64.State.advancePC,
    canonicalBase, pc, arm64CallOffset, arm64CanonicalDelta, BitVec.add_assoc]

end Crypto.BlsFpToBytes.ARM64.StandardCall
