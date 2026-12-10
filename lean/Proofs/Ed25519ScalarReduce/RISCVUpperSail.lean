import Proofs.Ed25519ScalarReduce.RISCVLowerSail
import Proofs.Ed25519ScalarReduce.RISCVUpperGrants
import Proofs.Ed25519ScalarReduce.RISCVUpperRun

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SeedPhase SegmentAccess)
open Crypto.Ed25519.PublicKey.RISCV64 (segmentFromLoadedText)
open Crypto.Keccak256 (byteLength)

private abbrev leading := image.take Fragment.second.start
private abbrev trailing := image.drop (Fragment.second.start + Fragment.second.code.length)

private theorem second_fragment_state (s : CPU) : execute Fragment.second.code (afterLower s) = upperEntry s := by
  change execute (mulUpperArgs ++ [CallSite.upperProduct.op]) (afterLower s) = upperEntry s
  have concat : execute (mulUpperArgs ++ [CallSite.upperProduct.op]) (afterLower s) =
      execute [CallSite.upperProduct.op] (execute mulUpperArgs (afterLower s)) := List.foldl_append
  rw [concat]
  rfl

private theorem second_image_packed : ∀ c ∈ Fragment.second.chunks, ChunkPacked c := by
  unfold ChunkPacked
  decide +kernel

theorem Invocation.second_sail {base : Addr} (call : Invocation base) (ram : FirstRAM base call.cpu) :
    SeedPhase (afterLower call.cpu) (upperEntry call.cpu) := by
  obtain ⟨_, lower⟩ := call.lower_run
  let s := afterLower call.cpu
  have entry : s.pc = base + BitVec.ofNat 64 (byteLength leading) := by
    rw [show byteLength leading = 100 from by decide +kernel]
    exact lower.cursor
  have aligned : s.pc.toNat % 2 = 0 := by
    rw [lower.cursor, BitVec.toNat_add]
    have even := call.codeAlign
    change (base.toNat + 100) % 2 ^ 64 % 2 = 0
    omega
  have exe : s.mem.canExec base (byteLength image + 2) = true := by
    have old := call.upper_executable .entry
    rw [call.upper_inputs.memory] at old
    exact old
  have loadedText : loaded (leading ++ Fragment.second.chunks ++ trailing) base s := by
    rw [show leading ++ Fragment.second.chunks ++ trailing = image by decide +kernel]
    intro i bound
    have old := call.upper_code .entry i bound
    rw [call.upper_inputs.memory] at old
    exact old
  have noData (u : CPU) : dataEvents Fragment.second.code u = [] := rfl
  have segment : SegmentAccess Fragment.second.chunks Fragment.second.code s (execute Fragment.second.code s) :=
    segmentFromLoadedText base leading Fragment.second.chunks trailing Fragment.second.code
      entry aligned loadedText (byteLength image + 2) ram.text exe (by decide +kernel) second_image_packed
      (fun _ h => (List.not_mem_nil (noData s ▸ h)).elim) (fun _ h => (List.not_mem_nil (noData s ▸ h)).elim)
  rw [← second_fragment_state]
  exact Fragment.second.retire segment

theorem Invocation.upper_sail {base : Addr} (call : Invocation base) (ram : MultiplicationRAM base call.cpu)
    (permissions : Crypto.HMACSHA256.RISCV64.ScopedPermissions (scopeAt base call.cpu) call.cpu.mem) :
    SeedPhase (upperEntry call.cpu) (afterUpper call.cpu) := by
  let s := upperEntry call.cpu
  have pc : s.pc = Text.multiply.address base := call.upper_inputs.pc
  have even : s.pc.toNat % 2 = 0 := by
    rw [pc]
    have aligned := call.codeAlign
    change (base + 192#64).toNat % 2 = 0
    rw [BitVec.toNat_add]
    change (base.toNat + 192) % 2 ^ 64 % 2 = 0
    omega
  have segment := multiplication_segment ram pc even (call.upper_code .multiply) (call.upper_executable .multiply)
    (permissions.preserved call.upper_permissions) call.upper_grants
  exact SeedPhase.segment segment ScalarMul.RISCV64.image_checked ScalarMul.RISCV64.operand_forms
    ScalarMul.RISCV64.sail_certificate

theorem Invocation.through_upper_sail {base : Addr} (call : Invocation base) (entry : FirstRAM base call.cpu)
    (mul : MultiplicationRAM base call.cpu)
    (permissions : Crypto.HMACSHA256.RISCV64.ScopedPermissions (scopeAt base call.cpu) call.cpu.mem) : SeedPhase call.cpu (afterUpper call.cpu) :=
  ((call.first_and_lower_sail entry mul permissions).trans (call.second_sail entry)).trans (call.upper_sail mul permissions)

end Crypto.Ed25519.ScalarReduce.RISCV64
