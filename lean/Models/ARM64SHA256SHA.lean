import Arm64.Trusted.ISA.Semantics
import Models.ARM64SHA256SHAImage

namespace Crypto.ARM64.SHA

/-- The SHA-accelerated linked image, using the pinned ISA without extern hooks. -/
def program (base : BitVec 64) : Arm64.Program :=
  Arm64.Program.ofWords base imageWords.toList [("crypto_sha256", base)] Arm64.noSyscalls

private def isInstructionOffset (offset : Nat) : Bool :=
  offset % 4 == 0 && offset < functionBytes

private def target (offset : Nat) (disp : BitVec 64) : Nat :=
  (BitVec.ofNat 64 offset + disp).toNat

private def closedAt (index : Nat) : Bool :=
  let offset := 4 * index
  let next := isInstructionOffset (offset + 4)
  match Arm64.decode imageWords[index]! with
  | some (.ret .x30) => offset + 4 == functionBytes
  | some (.b disp) => isInstructionOffset (target offset disp)
  | some (.bCond _ disp) | some (.cbz _ _ _ disp) =>
    next && isInstructionOffset (target offset disp)
  | some (.adr ..) | some (.addSubImm ..) | some (.moveWide ..) | some (.bitfield ..) |
    some (.logicalImm ..) | some (.logicalShift ..) | some (.addSubShift ..) |
    some (.addSubExt ..) | some (.dataProc1 ..) | some (.ldr ..) | some (.str ..) | some (.stp ..) |
    some (.simdLdSt1Multi ..) | some (.simdThreeSame ..) | some (.simdTwoRegMisc ..) |
    some (.cryptoSha2Reg ..) | some (.cryptoSha3Reg ..) => next
  | _ => false

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
/-- Every aligned instruction in the image decodes to a leaf operation and
every direct control transfer stays in the instruction range. -/
theorem image_control_closed : (List.range (functionBytes / 4)).all closedAt = true := by
  decide +kernel

theorem fetch_recorded (base pc : BitVec 64) (m : Arm64.Memory) (index : Fin (functionBytes / 4))
    (aligned : pc.toNat % 4 = 0) (exec : m.canExec pc 4 = true)
    (bytes : m.read32 pc = imageWords[index.val]!) :
    (program base).fetchMem m pc = Arm64.decode imageWords[index.val]! := by
  simp [Arm64.Program.fetchMem, Arm64.Program.externAt?, Arm64.Program.hookAtOff?,
    program, Arm64.Program.ofWords, aligned, exec, bytes]

end Crypto.ARM64.SHA
