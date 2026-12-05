import Proofs.BlsFpPow.ARMProductMemory
import Proofs.AES128CTR.ARM64Registers

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (RegisterFrame preservesRegisters decoded_register_frame)
open Crypto.BlsFp12Conjugate.ARM64 (move pairSource pairTarget)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem)
open Crypto.Poly1305.ARM64 (addImm)

structure Captured (s t : State) : Prop where
  stack : t.sp = localBase s
  memory : t.mem = frameMem s 96#64
  status : t.status = s.status
  pc : t.pc = s.pc + 40#64
  destination : t.readReg64 .x19 = s.readReg64 .x0
  exponent : t.readReg64 .x20 = s.readReg64 .x2
  input : t.readReg64 .x1 = s.readReg64 .x1

theorem captured_fields (s : State) : Captured s (captured s) := by
  constructor <;>
    simp (config := {decide := true}) [captured, enteredState, State.setMem, State.setPC,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2,
      Reg.x19, Reg.x20, Reg.x29]

def keepArguments (r : Nat) : Bool := decide (r = 1 ∨ r = 19 ∨ r = 20)

theorem one_pointer_frame (s : State) (off : Nat) (whereTo : BitVec 12) :
    RegisterFrame keepArguments s (runDecoded (pointAtOne off whereTo) s) := by
  apply decoded_register_frame
  rfl

theorem base_pointer_frame (s : State) :
    RegisterFrame keepArguments s (runDecoded pointAtBase s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

theorem copy_argument_frame (s : State) : RegisterFrame keepArguments s (runDecoded copy48 s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

theorem base_pointers (s : State) :
    CopyPointers s (runDecoded pointAtBase s) (s.readReg64 .x1) (s.sp + 96#64) 8#64 := by
  constructor <;>
    simp (config := {decide := true}) [pointAtBase, pairSource, pairTarget, addImm, runDecoded,
      execInstWithSvc, execAddSubImm, evalAddSub, State.advancePC, State.readReg64, State.writeReg64,
      State.readReg, State.writeReg, RegFile.read, RegFile.write, Reg.x1, Reg.x11, Reg.x12,
      addWithCarry64_add, BitVec.add_assoc]

theorem one_pointers_full (s : State) (base : Word) (off : Nat) (whereTo : BitVec 12)
    (atSite : s.pc = base + BitVec.ofNat 64 off) (fits : off + 56 ≤ arm64OneDelta) :
    CopyPointers s (runDecoded (pointAtOne off whereTo) s) (oneBase base)
      (s.sp + whereTo.zeroExtend 64) 12#64 := by
  obtain ⟨src, dst, mem, stack, pc⟩ := one_pointers s base off whereTo atSite fits
  exact ⟨src, dst, mem, stack, rfl, pc⟩

end Crypto.BlsFpPow.ARM64
