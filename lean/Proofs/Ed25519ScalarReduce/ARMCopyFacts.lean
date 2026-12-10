import Proofs.Ed25519ScalarReduce.ARMCode
import Proofs.HMACSHA256.ARM64Frame

namespace Crypto.Ed25519.ScalarReduce.ARM64

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.HMACSHA256.ARM64 (writeWords)

def snapshotCoordinate (src : Arm64.Reg) (sourceOffset destOffset : Nat) : List Arm64.Instr :=
  [.addSubImm .W64 .ADD .x13 src (BitVec.ofNat 12 sourceOffset) false,
    .addSubImm .W64 .ADD .x14 .x15 (BitVec.ofNat 12 destOffset) false,
    .ldp .W64 false .x9 .x10 (.Offset .x13 0), .ldp .W64 false .x11 .x12 (.Offset .x13 16#64),
    .stp .W64 .x9 .x10 (.Offset .x14 0), .stp .W64 .x11 .x12 (.Offset .x14 16#64)]

def snapshotSrc (s : Arm64.State) (src : Arm64.Reg) (off : Nat) :=
  s.readReg64 src + (BitVec.ofNat 12 off).zeroExtend 64

def snapshotDst (s : Arm64.State) (off : Nat) :=
  s.readReg64 .x15 + (BitVec.ofNat 12 off).zeroExtend 64

structure CoordinateSnapshotGrant (s : Arm64.State) (src : Arm64.Reg) (sourceOffset destOffset : Nat) : Prop where
  read : ∀ i : Fin 4, s.mem.canRead (snapshotSrc s src sourceOffset + BitVec.ofNat 64 (8*i.val)) 8 = true
  write : ∀ i : Fin 4, s.mem.canWrite (snapshotDst s destOffset + BitVec.ofNat 64 (8*i.val)) 8 = true

def copiedCoordinate (s : Arm64.State) (source target : BitVec 64) : Arm64.Memory :=
  let first := s.mem.write64 target (s.mem.read64 source)
  let second := first.write64 (target + 8#64) (s.mem.read64 (source + 8#64))
  let third := second.write64 (target + 16#64) (s.mem.read64 (source + 16#64))
  third.write64 (target + 24#64) (s.mem.read64 (source + 24#64))

theorem snapshotOffset_normalized (offset : Nat) (fits : offset < 2^12) :
    (BitVec.ofNat 12 offset).zeroExtend 64 = BitVec.ofNat 64 offset := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 12 ≤ 64),
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt (by omega)]


theorem copyAsWords (s : Arm64.State) (source dest : BitVec 64) :
    copiedCoordinate s source dest =
      writeWords s.mem dest (fun j => s.mem.read64 (source + BitVec.ofNat 64 (8 * j))) 4 := by
  simp [copiedCoordinate, writeWords]

def snapshotEvents (pc sp source target : BitVec 64) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩,
    ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩,
    ⟨pc + 8#64, pc + 12#64, sp, sp, [⟨false, source, 8⟩, ⟨false, source + 8#64, 8⟩]⟩,
    ⟨pc + 12#64, pc + 16#64, sp, sp, [⟨false, source + 16#64, 8⟩, ⟨false, source + 24#64, 8⟩]⟩,
    ⟨pc + 16#64, pc + 20#64, sp, sp, [⟨true, target, 8⟩, ⟨true, target + 8#64, 8⟩]⟩,
    ⟨pc + 20#64, pc + 24#64, sp, sp, [⟨true, target + 16#64, 8⟩, ⟨true, target + 24#64, 8⟩]⟩]

end Crypto.Ed25519.ScalarReduce.ARM64
