import Proofs.Ed25519PublicKey.ARM64ExpandImages
import Proofs.Ed25519PublicKey.PruningBytes
import Proofs.ARM64.ImportedMemory

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded read8_write8)
open Crypto.Ed25519.PublicKey (pruneByte prunedBytes)

def clampLowCode := expandClamp.take 3
def clampHighCode := expandClamp.drop 3
def clampLowered (s : Arm64.State) := runDecoded clampLowCode s
def clampDone (s : Arm64.State) := runDecoded clampHighCode (clampLowered s)

def clampOutput (s : Arm64.State) := s.readReg64 .x19

structure ClampGrant (s : Arm64.State) (offset : BitVec 64) : Prop where
  read : s.mem.canRead (clampOutput s + offset) 1 = true
  write : s.mem.canWrite (clampOutput s + offset) 1 = true

structure ClampByteView (s out : Arm64.State) (offset : BitVec 64) (adjust : BitVec 8 → BitVec 8)
    (length : BitVec 64) : Prop where
  memory : out.mem = s.mem.write8 (clampOutput s + offset) (adjust (s.mem.read8 (clampOutput s + offset)))
  target : clampOutput out = clampOutput s
  stack : out.sp = s.sp
  status : out.status = s.status
  pc : out.pc = s.pc + length

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem clampLow_effect (s : Arm64.State) (grant : ClampGrant s 0#64) :
    ClampByteView s (clampLowered s) 0#64 (fun b => b &&& 248#8) 12#64 := by
  obtain ⟨r, w⟩ := grant
  simp (config := {decide := true}) only [clampOutput, Arm64.State.readReg64, Arm64.RegFile.read, ↓reduceIte,
    BitVec.add_zero] at r w
  constructor <;> simp (config := {decide := true}) [clampLowered, clampLowCode, expandClamp, runDecoded,
    Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execStr, Arm64.execLogicalImm, Arm64.evalLogical,
    Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.State.readReg, Arm64.State.readReg32, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized,
    Arm64.Memory.writeSized, BitVec.truncate_eq_setWidth, BitVec.add_assoc, clampOutput, r, w]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem clampHigh_effect (s : Arm64.State) (grant : ClampGrant s 31#64) :
    ClampByteView s (runDecoded clampHighCode s) 31#64 (fun b => (b &&& 127#8) ||| 64#8) 16#64 := by
  obtain ⟨r, w⟩ := grant
  simp (config := {decide := true}) only [clampOutput, Arm64.State.readReg64, Arm64.RegFile.read, ↓reduceIte] at r w
  constructor <;> simp (config := {decide := true}) [clampHighCode, expandClamp, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLdr, Arm64.execStr, Arm64.execLogicalImm, Arm64.evalLogical, Arm64.evalAddrMode,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.readReg,
    Arm64.State.readReg32, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setMem,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized, Arm64.Memory.writeSized,
    BitVec.truncate_eq_setWidth, BitVec.add_assoc, clampOutput, r, w]

private theorem clampLoAddress (p : BitVec 64) (i : Fin 32) :
    p + BitVec.ofNat 64 i.val = p ↔ i.val = 0 := by
  have eq : p + BitVec.ofNat 64 i.val = p ↔ BitVec.ofNat 64 i.val = 0#64 := by
    simpa using BitVec.add_right_inj (x := BitVec.ofNat 64 i.val) (y := 0#64) p
  exact eq.trans ((show ∀ j : Fin 32, (BitVec.ofNat 64 j.val = 0#64) ↔ j.val = 0 by decide +kernel) i)

private theorem clampHiAddress (p : BitVec 64) (i : Fin 32) :
    p + BitVec.ofNat 64 i.val = p + 31#64 ↔ i.val = 31 := by
  rw [BitVec.add_right_inj]
  exact (show ∀ j : Fin 32, (BitVec.ofNat 64 j.val = 31#64) ↔ j.val = 31 by decide +kernel) i

private theorem clamp_shape (s : Arm64.State) : runDecoded expandClamp s = clampDone s := rfl

structure ClampAccess (s : Arm64.State) : Prop where
  low : ClampGrant s 0#64
  high : ClampGrant (clampLowered s) 31#64

def clampedMemory (s : Arm64.State) : Arm64.Memory :=
  let base := clampOutput s
  (s.mem.write8 base (s.mem.read8 base &&& 248#8)).write8 (base + 31#64)
    ((s.mem.read8 (base + 31#64) &&& 127#8) ||| 64#8)

theorem clamp_memory (s : Arm64.State) (access : ClampAccess s) :
    (runDecoded expandClamp s).mem = clampedMemory s := by
  have lo := clampLow_effect s access.low
  have hi := clampHigh_effect (clampLowered s) access.high
  rw [clamp_shape, show (clampDone s).mem = _ from hi.memory, lo.target, lo.memory, BitVec.add_zero, read8_write8]
  have apart : clampOutput s + 31#64 ≠ clampOutput s := by
    exact fun e => (by decide : (31 : Nat) ≠ 0) ((clampLoAddress (clampOutput s) ⟨31, by decide⟩).mp e)
  rw [if_neg apart]
  rfl

set_option maxRecDepth 8192 in
theorem clamp_reference (s : Arm64.State) (access : ClampAccess s) (digest : Vector UInt8 64)
    (hash : ∀ i : Fin 64, s.mem.read8 (clampOutput s + BitVec.ofNat 64 i.val) = digest[i.val].toBitVec)
    (i : Fin 32) :
    (runDecoded expandClamp s).mem.read8 (clampOutput s + BitVec.ofNat 64 i.val) = (prunedBytes digest)[i.val].toBitVec := by
  have word := hash (i.castLE (by decide : 32 ≤ 64))
  rw [clamp_memory s access, clampedMemory]
  simp only [read8_write8, clampLoAddress, clampHiAddress, prunedBytes, Vector.getElem_ofFn,
    UInt8.toBitVec_ofBitVec, digestLowerHalf, pruneByte]
  have start : s.mem.read8 (clampOutput s) = digest[0].toBitVec := by simpa using hash ⟨0, by decide⟩
  have tail : s.mem.read8 (clampOutput s + 31#64) = digest[31].toBitVec := hash ⟨31, by decide⟩
  rw [start, tail]
  by_cases first : i.val = 0
  · simp [first]
  · by_cases last : i.val = 31
    · simp [last]
    · simp only [first, last, if_false]
      rw [getElem!_pos digest i.val (by have := i.isLt; omega)]
      exact word

end Crypto.Ed25519.PublicKey.ARM64
