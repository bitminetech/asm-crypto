import Reference.SHA512Digest
import Proofs.SHA512Block.ARM64SeedCompressionCall

namespace Crypto.SHA512OneShot.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.SHA512Block.ARM64
open Crypto.Reference.SHA512Digest (tailCount)

structure MarkerGrants (s : Arm64.State) (count : BitVec 64) : Prop where
  stored : s.mem.read64 (s.readReg64 .x19 + 64#64) = count
  read : s.mem.canRead (s.readReg64 .x19 + 64#64) 8 = true
  write : s.mem.canWrite (s.readReg64 .x21 + (count &&& 127#64)) 1 = true

structure MarkerView (s out : Arm64.State) (length : BitVec 64) : Prop where
  memory : out.mem = s.mem.write8 (s.readReg64 .x21 + (length &&& 127#64)) 128
  context : out.readReg64 .x19 = s.readReg64 .x19
  buffer : out.readReg64 .x21 = s.readReg64 .x21
  output : out.readReg64 .x20 = s.readReg64 .x20
  count : out.readReg64 .x9 = length
  cursor : out.readReg64 .x10 = (length &&& 127#64) + 1#64
  stack : out.sp = s.sp
  pc : out.pc = s.pc + 20#64
  status : out.status = s.status

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem marker_effect (s : Arm64.State) (length : BitVec 64) (access : MarkerGrants s length) :
    MarkerView s (runDecoded seedMarkerCode s) length := by
  obtain ⟨count, read, write⟩ := access
  simp (config := {decide := true}) only [Arm64.State.readReg64, Arm64.RegFile.read, ↓reduceIte] at count read write
  have mask : Arm64.evalLogical .W64 .AND length 127#64 Arm64.PState.zero =
      (length &&& 127#64, none) := rfl
  constructor <;>
    simp (config := {decide := true}) [seedMarkerCode, runDecoded, Arm64.execInstWithSvc, Arm64.execLdr,
      Arm64.execStr, Arm64.execLogicalImm, Arm64.execMoveWide, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.evalAddrMode, Arm64.extendVal, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg,
      Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setMem, Arm64.RegFile.read,
      Arm64.RegFile.write, Arm64.Memory.readSized, Arm64.Memory.writeSized, addWithCarry64_add,
      count, read, write, mask, BitVec.add_assoc]

structure PadBranchView (s out : Arm64.State) (n : Nat) : Prop where
  memory : out.mem = s.mem
  context : out.readReg64 .x19 = s.readReg64 .x19
  buffer : out.readReg64 .x21 = s.readReg64 .x21
  output : out.readReg64 .x20 = s.readReg64 .x20
  stack : out.sp = s.sp
  pc : out.pc = s.pc + (if n < 112 then 48#64 else 12#64)
  status : out.status = s.status

set_option maxHeartbeats 2500000 in
set_option maxHeartbeats 2500000 in
theorem padBranch_effect (s : Arm64.State) (bytes : BitVec 64) (seedCount : s.readReg64 .x9 = bytes) :
    PadBranchView s (runDecoded seedSkipCode s) (bytes.toNat % 128) := by
  have count : s.regs.regs 9#5 = bytes := seedCount
  let n := bytes.toNat % 128
  have fit : n < 128 := Nat.mod_lt _ (by decide)
  have masked : bytes &&& 127#64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    rw [tailCount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)]
  have branch : Arm64.ConditionHolds .CC
      (Arm64.AddWithCarry64 (BitVec.ofNat 64 n) 18446744073709551503#64 true).2 = decide (n < 112) := by
    have each : ∀ i : Fin 128, Arm64.ConditionHolds .CC
        (Arm64.AddWithCarry64 (BitVec.ofNat 64 i.val) 18446744073709551503#64 true).2 = decide (i.val < 112) := by
      decide +kernel
    exact each ⟨n, fit⟩
  change PadBranchView s (runDecoded seedSkipCode s) n
  by_cases short : n < 112 <;> constructor <;>
    simp (config := {decide := true}) [seedSkipCode, runDecoded, Arm64.execInstWithSvc,
      Arm64.execLogicalImm, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.evalLogical, Arm64.State.readReg,
      Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.setPState,
      Arm64.State.setPC, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
      count, masked, branch, short, BitVec.add_assoc]

end Crypto.SHA512OneShot.ARM64
