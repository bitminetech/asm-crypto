import Proofs.Ed25519PublicKey.ARM64CallerEntryReplay
import Proofs.Ed25519PublicKey.ARM64ExpandDescriptor

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (enteredState)
open Crypto.Poly1305.ARM64 (enter_caller reserveLocals)
open Crypto.Reference.SHA512Block (Word)

private theorem expandSave_control (s : Arm64.State) (aligned : s.spAligned = true)
    (bottom : (s.sp - 96#64) &&& 15#64 = 0#64)
    (write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    (expandSaved s).pc = s.pc + 32#64 ∧ (expandSaved s).status = s.status := by
  unfold expandSaved expandSave
  rw [enter_caller s 64#12 aligned bottom write]
  constructor
  · change s.pc + 28#64 + 4#64 = s.pc + 32#64
    rw [BitVec.add_assoc]
    rfl
  · rfl

private theorem expandHeader_control (s : Arm64.State) (grant : ExpandHeaderGrant s) :
    let out := runDecoded expandDescriptorHeader s
    out.pc = s.pc + 24#64 ∧ out.status = s.status := by
  have aligned := grant.aligned
  unfold Arm64.State.spAligned at aligned
  have a : s.mem.canWrite s.sp 8 = true := by simpa using grant.write 0
  have b : s.mem.canWrite (s.sp + 8#64) 8 = true := grant.write 1
  have c : s.mem.canWrite (s.sp + 16#64) 8 = true := grant.write 2
  constructor <;> simp (config := {decide := true}) [expandDescriptorHeader, runDecoded,
    Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
    Arm64.execMoveWide, Arm64.execStp, Arm64.execStr, Arm64.evalAddrMode, Arm64.State.spAligned,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.readReg,
    Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
    Arm64.State.setPC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.writeSized,
    aligned, a, b, c, BitVec.add_assoc]

theorem expand_linkedSaveFromCaller {windows : Bool} {base : Word} {s : Arm64.State}
    (pc : s.pc = base) (running : s.status = .Running) (code : (expandProgram windows base).CodeLoaded s.mem)
    (aligned : s.spAligned = true) (bottom : (s.sp - 96#64) &&& 15#64 = 0#64)
    (write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    ExpandPath windows base s (expandSaved s) ∧
      (expandSaved s).pc = base + 32#64 ∧ (expandSaved s).status = .Running := by
  have cursor := expandSave_control s aligned bottom write
  have live := cursor.2.trans running
  have target := cursor.1.trans (congrArg (· + 32#64) pc)
  exact ⟨ExpandPath.fragment (expand_decodes windows).1 (by simpa using pc) code live, target, live⟩

theorem expand_linkedHeaderFromCaller {windows : Bool} {base : Word} {s : Arm64.State}
    (pc : (expandSaved s).pc = base + 32#64) (running : (expandSaved s).status = .Running)
    (code : (expandProgram windows base).CodeLoaded (expandSaved s).mem)
    (grant : ExpandHeaderGrant (expandSaved s)) :
    ExpandPath windows base (expandSaved s) (expandHeader s) ∧
      (expandHeader s).pc = base + 56#64 ∧ (expandHeader s).status = .Running := by
  have cursor : (expandHeader s).pc = (expandSaved s).pc + 24#64 ∧
      (expandHeader s).status = (expandSaved s).status := expandHeader_control (expandSaved s) grant
  have live := cursor.2.trans running
  have target : (expandHeader s).pc = base + 56#64 := by
    rw [cursor.1, pc, BitVec.add_assoc]
    rfl
  exact ⟨ExpandPath.fragment (expand_decodes windows).2.1 pc code live, target, live⟩

end Crypto.Ed25519.PublicKey.ARM64
