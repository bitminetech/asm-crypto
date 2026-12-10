import Proofs.Ed25519ScalarReduce.RISCVLowerRun
import Proofs.Ed25519ScalarReduce.RISCVFirstSail
import Proofs.Ed25519ScalarMul.RISCV64Sail
import Proofs.RISCV64.SailBorrowPlacement

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 16000
set_option maxHeartbeats 4800000

open Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SeedPhase SegmentAccess)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (allPerm_true_iff)

private abbrev mulImage := ScalarMulImage.RISCV64.instructions
private abbrev mulCode := ScalarMul.RISCV64.program

private theorem packed_mul : ∀ c ∈ mulImage, ChunkPacked c := by
  unfold ChunkPacked
  decide +kernel

structure MultiplicationRAM (base : Addr) (s : CPU) : Prop where
  text : RAMWindow (Text.multiply.address base) (Text.multiply.region base).bytes
  borrowed : ∀ p, (scopeAt base s).protected p → RAMWindow p 1

private theorem Invocation.lower_pos {base : Addr} (call : Invocation base) :
    (lowerEntry call.cpu).pc = Text.multiply.address base := call.lower_inputs.pc

private theorem Invocation.lower_even {base : Addr} (call : Invocation base) :
    (lowerEntry call.cpu).pc.toNat % 2 = 0 := by
  rw [call.lower_pos]
  have aligned := call.codeAlign
  change (base + 192#64).toNat % 2 = 0
  rw [BitVec.toNat_add]
  change (base.toNat + 192) % 2 ^ 64 % 2 = 0
  omega

theorem multiplication_segment {base : Addr} {caller child : CPU}
    (ram : MultiplicationRAM base caller) (pc : child.pc = Text.multiply.address base)
    (even : child.pc.toNat % 2 = 0)
    (loadedCode : loaded mulImage (Text.multiply.address base) child)
    (execCode : child.mem.canExec (Text.multiply.address base) (Text.multiply.region base).bytes = true)
    (scopes : ScopedPermissions (scopeAt base caller) child.mem) (grants : DataGrants mulCode child) :
    SegmentAccess mulImage mulCode child (execute mulCode child) := by
  have read : loaded mulImage child.pc child := by rw [pc]; exact loadedCode
  have extended : child.mem.canExec child.pc (byteLength mulImage + 2) = true := by
    rw [pc]
    exact execCode
  have executable : child.mem.canExec child.pc (byteLength mulImage) = true := by
    apply (allPerm_true_iff _ _ _ _).mpr
    intro j fit
    exact (allPerm_true_iff _ _ _ _).mp extended j (by omega)
  have window : RAMWindow child.pc (byteLength mulImage + 2) := by
    rw [pc]
    exact ram.text
  refine ⟨read, ⟨even, executable⟩, grants, ⟨window, extended, packed_mul⟩, ?_⟩
  intro events replay step shown a member kind
  exact data_window_of_scope (replay.borrowed_accesses scopes step shown a member) ram.borrowed kind

theorem Invocation.lower_segment {base : Addr} (call : Invocation base)
    (ram : MultiplicationRAM base call.cpu)
    (permissions : ScopedPermissions (scopeAt base call.cpu) call.cpu.mem) :
    SegmentAccess mulImage mulCode (lowerEntry call.cpu) (afterLower call.cpu) :=
  multiplication_segment ram call.lower_pos call.lower_even (call.lower_code .multiply)
    (call.lower_executable .multiply) (permissions.preserved call.lower_permissions) call.lower_grants

theorem Invocation.lower_sail {base : Addr} (call : Invocation base)
    (ram : MultiplicationRAM base call.cpu)
    (permissions : ScopedPermissions (scopeAt base call.cpu) call.cpu.mem) : SeedPhase (lowerEntry call.cpu) (afterLower call.cpu) :=
  SeedPhase.segment (call.lower_segment ram permissions) ScalarMul.RISCV64.image_checked ScalarMul.RISCV64.operand_forms
    ScalarMul.RISCV64.sail_certificate

theorem Invocation.first_and_lower_sail {base : Addr} (call : Invocation base)
    (first : FirstRAM base call.cpu) (mul : MultiplicationRAM base call.cpu)
    (permissions : ScopedPermissions (scopeAt base call.cpu) call.cpu.mem) :
    SeedPhase call.cpu (afterLower call.cpu) :=
  (call.first_sail first).trans (call.lower_sail mul permissions)

end Crypto.Ed25519.ScalarReduce.RISCV64
