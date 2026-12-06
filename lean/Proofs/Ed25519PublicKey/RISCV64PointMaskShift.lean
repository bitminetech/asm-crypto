import Proofs.Ed25519PublicKey.RISCV64BorrowedSail
import Proofs.Ed25519PublicKey.RISCV64PointMaskImages
import Proofs.Ed25519PublicKey.RISCV64PointPath
import Proofs.RISCV64.SailOperandProof

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.SHA512Block.RISCV64 (unchangedMemory)
open LeanRV64D LeanRV64D.Functions

def maskShiftOp := Crypto.X25519.Invert.RISCV64.Op.shiftRight 5#5 5#5 6#5
def maskShiftAST : instruction := .RTYPE (.Regidx 6, .Regidx 5, .Regidx 5, .SRL)
def maskShiftParcel : List (Array UInt8) := [maskShiftImage]
private def shiftByte (j : Nat) := maskShiftImage[j]!.toBitVec

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem maskShiftCertificate (m : RegisterMachine) (profile : DecodeProfile m) :
    ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction
      (fun bytes => (decodeNative bytes).bind fun op => match op with
        | .core op => some op
        | .orImmediate .. => none) maskShiftParcel m 0 := by
  sail_decode32 (0x0062d2b3#32) in m under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((decodeNative maskShiftImage).bind fun op => match op with
        | .core op => some op
        | .orImmediate .. => none)

private theorem shiftProjection (bytes : Nat) (ast : instruction)
    (projected : Crypto.X25519.Invert.RISCV64.instruction (bytes, ast) = some maskShiftOp) :
    ast = maskShiftAST := by
  unfold Crypto.X25519.Invert.RISCV64.instruction at projected
  split at projected
  next => cases projected
  next =>
    unfold Crypto.X25519.Invert.RISCV64.callerInstruction at projected
    split at projected
    next count src dst eq =>
      have fields := Crypto.X25519.Invert.RISCV64.Op.shiftRight.inj (Option.some.inj projected)
      cases count
      cases src
      cases dst
      simp only [index] at fields
      dsimp only at eq
      rw [eq, fields.1, fields.2.1, fields.2.2]
      rfl
    next => cases result : aesInstruction (bytes, ast) <;> simp [result, maskShiftOp] at projected

private theorem maskShift_decoded (m : RegisterMachine) (profile : DecodeProfile m) :
    decodeResult m shiftByte 0 maskShiftImage.size = some (4, .ok maskShiftAST m) := by
  obtain ⟨width, ast, op, decoded, projected, legacy⟩ := maskShiftCertificate m profile
  have one : (decodeNative maskShiftImage).bind (fun op => match op with
        | .core op => some op
        | .orImmediate .. => none) = some maskShiftOp := by decide +kernel
  change (decodeNative maskShiftImage).bind _ = _ at legacy
  rw [one] at legacy
  obtain rfl := Option.some.inj legacy
  rw [shiftProjection _ _ projected] at decoded
  have code : decodeResult m shiftByte 0 maskShiftImage.size = some (width, .ok maskShiftAST m) := decoded
  have length : width = 4 := by
    change some (4, (encdec_backwards 0x0062d2b3#32).run m) = _ at code
    exact (Prod.mk.inj (Option.some.inj code)).1.symm
  simpa only [length] using code

theorem maskShift_sail (s : CPU) (fetch : FetchPlacement s.mem s.pc)
    (loaded : ∀ j < maskShiftImage.size, s.mem.read8 (s.pc + BitVec.ofNat 64 j) = shiftByte j)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ out, PointPath 0 m s [[.fetch s.pc 4]] out (maskShiftOp.step s) ∧
      StateAgrees out (maskShiftOp.step s) ∧ SystemRegistersAgree m out := by
  let resumed := resumeRAM m s.mem
  have rb : ScalarBoard resumed := board.replaceRAM _
  have ready : StateAgrees resumed s := resumeRAM_registers m s _ view.regs
  have decoded := decodeFetched_of_chunk (chunk := maskShiftImage) loaded (maskShift_decoded resumed rb.decode)
  obtain ⟨out, retired, agrees, preserved⟩ :=
    Crypto.X25519.Invert.RISCV64.shift_retires resumed s ready 5#5 5#5 6#5
  have moved := stepScalar_of_fetch (rb.fetch ready.regs.pc ready.ram fetch) decoded rb.compressed retired
  have stable : SystemRegistersAgree m resumed := fun _ _ => rfl
  have same : s.write (unchangedMemory.advance 0 s) = s := by cases s; rfl
  have reads : unchangedMemory.advance 0 s = s.mem := rfl
  have path : PointPath 0 m s [[.fetch s.pc 4]] out (maskShiftOp.step s) := by
    apply OpSchedule.cons (op := maskShiftOp) (ast := maskShiftAST)
    · change decodeFetched (resumeRAM m (s.write (unchangedMemory.advance 0 s)).mem)
        (instructionBits (s.write (unchangedMemory.advance 0 s)).mem (s.write (unchangedMemory.advance 0 s)).pc) = _
      rw [same]
      exact decoded
    · rfl
    · rw [reads]
      exact moved
    · rw [same]
      exact .nil _ _ _
  exact ⟨out, path, agrees, stable.trans preserved⟩

theorem maskShift_borrowed (s : CPU) (fetch : FetchPlacement s.mem s.pc)
    (loaded : ∀ j < maskShiftImage.size, s.mem.read8 (s.pc + BitVec.ofNat 64 j) = shiftByte j)
    {scope : Crypto.Baseline.BorrowScope} (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s [[.fetch s.pc 4]] (maskShiftOp.step s) :=
  borrowedFetchOnly (op := .core maskShiftOp) fetch rfl rfl
    (fun m board => ⟨maskShiftAST, decodeFetched_of_chunk (chunk := maskShiftImage) loaded
      (maskShift_decoded m board), rfl⟩) rights

end Crypto.Ed25519.PublicKey.RISCV64
