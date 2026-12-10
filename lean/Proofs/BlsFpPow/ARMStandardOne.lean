import Proofs.BlsFpPow.ARMStandardTopCopy
import Proofs.BlsFpPow.ARMSeedPointers

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Crypto.BlsFpPow.ARM64 (CopyPointers)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)

def pointAtOne (offset : Nat) (target : BitVec 12) : List Instr :=
  [.adr false .x11 (BitVec.ofInt 64 (Crypto.BlsFpPow.Standard.arm64OneDelta - 56 - (offset : Int))),
   addImm .x11 .x11 56, addImm .x12 .sp target]

theorem one_pointer_bytes : Checked 184 (pointAtOne 184 0) := by decide +kernel

theorem one_pointer_frame (s : State) (off : Nat) (whereTo : BitVec 12) :
    RegisterFrame keepSquare s (runDecoded (pointAtOne off whereTo) s) :=
  by apply decoded_register_frame; rfl

theorem one_pointers (s : State) (base : Word) (off : Nat) (whereTo : BitVec 12)
    (atSite : s.pc = base + BitVec.ofNat 64 off) :
    CopyPointers s (runDecoded (pointAtOne off whereTo) s) (oneArea base).base
      (s.sp + whereTo.zeroExtend 64) 12#64 := by
  constructor <;>
    simp (config := {decide := true}) [pointAtOne, oneArea, addImm, runDecoded, execInstWithSvc,
      execAddSubImm, evalAddSub, State.setPC, State.advancePC, State.readReg, State.writeReg,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x11, Reg.x12,
      pairSource, pairTarget, addWithCarry64_add, atSite]
  · change base + BitVec.ofNat 64 off + BitVec.ofInt 64 (Crypto.BlsFpPow.Standard.arm64OneDelta - 56 - (off : Int)) + 56#64 = _
    rw [← BitVec.ofInt_natCast]
    rw [BitVec.add_assoc, BitVec.add_assoc]
    change base + (BitVec.ofInt 64 (off : Int) + (BitVec.ofInt 64 (Crypto.BlsFpPow.Standard.arm64OneDelta - 56 - (off : Int)) + BitVec.ofInt 64 56)) = _
    rw [← BitVec.ofInt_add, ← BitVec.ofInt_add]
    congr 1
    congr 1
    omega
  · bv_omega

end Crypto.BlsFpPow.ARM64.Standard
