import Proofs.BlsFpPow.ARMCode
import Proofs.BlsFp2MulNr.ARMCopy
import Proofs.HMACSHA256.ARM64Frame
import Proofs.BlsFpPow.Storage

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word copiedRegion copyWords)
open Crypto.BlsFp12Conjugate.ARM64 (move copyPair pairSource pairTarget Copied)
open Crypto.BlsFp2MulNr.ARM64 (copy_prefix)
open Crypto.HMACSHA256.ARM64 (saveCode enteredState frameMem enter_code)
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.Poly1305.ARM64 (addImm subImm run_append)

def localBytes : Nat := 816
def callerStack : Nat := 912
def stackBytes : Nat := 944

def localBase (s : State) : Word := s.sp - 912#64
def fullStack (s : State) : Region := ⟨s.sp - 944#64, stackBytes⟩

def capture : List Instr := saveCode 96#64 ++
  [subImm .sp .sp 816, move .x19 .x0, move .x20 .x2]

def copy48 : List Instr := (List.replicate 3 copyPair).flatten

def pointAtOne (offset : Nat) (target : BitVec 12) : List Instr :=
  [.adr false .x11 (BitVec.ofNat 64 (arm64OneDelta - 56 - offset)),
   addImm .x11 .x11 56, addImm .x12 .sp target]

def pointAtBase : List Instr := [addImm .x11 .x1 0, addImm .x12 .sp 96]

def inputSetup : List Instr :=
  capture ++ pointAtOne 40 48 ++ copy48 ++ pointAtBase ++ copy48

def zeroSetup : List Instr := pointAtOne 184 0 ++ copy48

theorem setup_images :
    (arm64Instructions.take (108 / 4)).mapM decodeChunk = some inputSetup ∧
    ((arm64Instructions.drop (184 / 4)).take (36 / 4)).mapM decodeChunk = some zeroSetup := by
  decide +kernel

def captured (s : State) : State :=
  let saved := enteredState s 96#64
  let fields := ((saved.writeReg64 .sp (localBase s)).writeReg64 .x19 (s.readReg64 .x0)).writeReg64 .x20
    (s.readReg64 .x2)
  fields.setPC (s.pc + 40#64)

set_option maxRecDepth 12000 in
theorem capture_effect (s : State)
    (entryAlignment : s.spAligned = true)
    (savedAlignment : (s.sp - 96#64) &&& 15#64 = 0#64)
    (saveSlots : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded capture s = captured s := by
  rw [capture, run_append, enter_code _ _ entryAlignment savedAlignment saveSlots]
  simp (config := {decide := true}) [captured, localBase, enteredState, subImm, move, runDecoded,
    execInstWithSvc, execAddSubImm, execLogicalShift, evalLogical, evalAddSub, shiftVal, shift64,
    State.setMem, State.setPC, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
    State.advancePC, RegFile.read, RegFile.write, Reg.x0, Reg.x2, Reg.x19, Reg.x20, Reg.x29,
    BitVec.add_assoc]
  rw [show 18446744073709550799#64 = ~~~(816#64) from rfl, addWithCarry64_sub, BitVec.sub_sub]
  rfl

theorem copy_words (s : State)
    (destination : (copiedRegion (pairTarget s) 6).Valid)
    (source : (copiedRegion (pairSource s) 6).Valid)
    (placement : pairTarget s = pairSource s ∨
      (copiedRegion (pairTarget s) 6).Disjoint (copiedRegion (pairSource s) 6))
    (readable : ∀ i : Fin 6, s.mem.canRead (pairSource s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (writable : ∀ i : Fin 6, s.mem.canWrite (pairTarget s + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    Copied s (runDecoded copy48 s) 3 :=
  copy_prefix s destination source placement readable writable 3 (by decide)

def oneBase (base : Word) : Word := base + BitVec.ofNat 64 arm64OneDelta

theorem one_pointers (s : State) (base : Word) (off : Nat) (target : BitVec 12)
    (atSite : s.pc = base + BitVec.ofNat 64 off) (fits : off + 56 ≤ arm64OneDelta) :
    let out := runDecoded (pointAtOne off target) s
    pairSource out = oneBase base ∧ pairTarget out = s.sp + target.zeroExtend 64 ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.pc = s.pc + 12#64 := by
  have offset : off + (arm64OneDelta - 56 - off) + 56 = arm64OneDelta := by omega
  simp (config := {decide := true}) [pointAtOne, oneBase, addImm, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, State.setPC, State.advancePC, State.readReg, State.writeReg,
    State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x11, Reg.x12,
    pairSource, pairTarget, addWithCarry64_add, atSite]
  constructor
  · change base + BitVec.ofNat 64 off + BitVec.ofNat 64 (arm64OneDelta - 56 - off) +
      BitVec.ofNat 64 56 = _
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [offset]
  · bv_omega

end Crypto.BlsFpPow.ARM64
