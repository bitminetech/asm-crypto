import Proofs.Ed25519PublicKey.RISCV64BorrowedSail
import Proofs.Ed25519PublicKey.RISCV64ExpandPruneImages
import Proofs.Ed25519PublicKey.RISCV64NativePath

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.SHA512Block.RISCV64 (unchangedMemory)
open LeanRV64D LeanRV64D.Functions

def clampAST : instruction := .ITYPE (0x40#12, .Regidx 5, .Regidx 5, .ORI)
def clampOrParcel : List (Array UInt8) := [clampOrImage]
private def clampOrByte (j : Nat) := clampOrImage[j]!.toBitVec

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem clampOrCertificate (m : RegisterMachine) (profile : DecodeProfile m) :
    ChunkImageDecodeAt nativeInstruction decodeNative clampOrParcel m 0 := by
  sail_decode32 (0x0402e293#32) in m under profile as nativeInstruction
    agrees (decodeNative clampOrImage)

private theorem clampOrProjection (bytes : Nat) (ast : instruction)
    (project : nativeInstruction (bytes, ast) = some clampOr) : ast = clampAST := by
  unfold nativeInstruction at project
  split at project
  next imm src dst equation =>
    have parts := NativeOp.orImmediate.inj (Option.some.inj project)
    cases src
    cases dst
    simp only [index] at parts
    dsimp only at equation
    rw [equation, parts.1, parts.2.1, parts.2.2]
    rfl
  next =>
    cases result : Crypto.X25519.Invert.RISCV64.instruction (bytes, ast) <;>
      simp [result, clampOr] at project

private theorem clampOr_decoded (m : RegisterMachine) (profile : DecodeProfile m) :
    decodeResult m clampOrByte 0 clampOrImage.size = some (4, .ok clampAST m) := by
  obtain ⟨width, ast, op, decoded, projected, legacy⟩ := clampOrCertificate m profile
  have one : decodeNative clampOrImage = some clampOr := by decide +kernel
  change decodeNative clampOrImage = _ at legacy
  rw [one] at legacy
  obtain rfl := Option.some.inj legacy
  rw [clampOrProjection _ _ projected] at decoded
  have same : decodeResult m clampOrByte 0 clampOrImage.size = some (width, .ok clampAST m) := decoded
  have length : width = 4 := by
    change some (4, (encdec_backwards 0x0402e293#32).run m) = _ at same
    exact (Prod.mk.inj (Option.some.inj same)).1.symm
  simpa only [length] using same

theorem clampOr_sail (s : CPU) (fetch : FetchPlacement s.mem s.pc)
    (loaded : ∀ j < clampOrImage.size, s.mem.read8 (s.pc + BitVec.ofNat 64 j) = clampOrByte j)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ out, NativePath 0 m s [[.fetch s.pc 4]] out (clampOr.step s) ∧
      StateAgrees out (clampOr.step s) ∧ SystemRegistersAgree m out := by
  let resumed := resumeRAM m s.mem
  have rb : ScalarBoard resumed := board.replaceRAM _
  have ready : StateAgrees resumed s := resumeRAM_registers m s _ view.regs
  have decoded := decodeFetched_of_chunk (chunk := clampOrImage) loaded (clampOr_decoded resumed rb.decode)
  obtain ⟨out, retired, agrees, preserved⟩ := or_immediate_retires resumed s ready 5#5 5#5 0x40#12
  have moved := stepScalar_of_fetch (rb.fetch ready.regs.pc ready.ram fetch) decoded rb.compressed retired
  have stable : SystemRegistersAgree m resumed := fun _ _ => rfl
  have same : s.write (unchangedMemory.advance 0 s) = s := by cases s; rfl
  have reads : unchangedMemory.advance 0 s = s.mem := rfl
  have path : NativePath 0 m s [[.fetch s.pc 4]] out (clampOr.step s) := by
    apply OpSchedule.cons (op := clampOr) (ast := clampAST)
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

theorem clampOr_borrowed {s : CPU} {scope : Crypto.Baseline.BorrowScope}
    (fetch : FetchPlacement s.mem s.pc)
    (loaded : ∀ j < clampOrImage.size, s.mem.read8 (s.pc + BitVec.ofNat 64 j) = clampOrByte j)
    (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s [[.fetch s.pc 4]] (clampOr.step s) := by
  have code (j : Nat) (bound : j < 4) : scope.protected (s.pc + BitVec.ofNat 64 j) :=
    rights.exec _ ((Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp fetch.2.2 j bound)
  have step : BorrowedInstruction scope.protected s clampOr := by
    refine ⟨code, fetch, ?_, ⟨?_, ?_⟩, ?_, rfl⟩
    · intro m profile
      exact ⟨clampAST, decodeFetched_of_chunk (chunk := clampOrImage) loaded (clampOr_decoded m profile), rfl⟩
    · simp [clampOr, NativeOp.accesses, Crypto.RISCV64.Access.permitted, fetch.1, fetch.2.2]
    · intro a present data
      change a ∈ [Crypto.RISCV64.Access.fetch s.pc 4] at present
      obtain rfl := List.mem_singleton.mp present
      cases data
    · intro a present
      change a ∈ [Crypto.RISCV64.Access.fetch s.pc 4] at present
      obtain rfl := List.mem_singleton.mp present
      exact code
  exact .step step (.nil _)

end Crypto.Ed25519.PublicKey.RISCV64
