import Proofs.SHA512Final.RISCV64ABI
import Proofs.SHA512Final.RISCV64Chain
import Proofs.SHA512Block.RISCV64SeedOutputReference

namespace Crypto.SHA512Final.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Reference.SHA512Final (Input digestState)
open Crypto.Reference.SHA512Block (State)
open Crypto.Poly1305.RISCV64 (execute caller_return_memory)
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512Blocks.RISCV64.Caller

private theorem native_reset_memory (s : CPU) : (execute resetIndexCode s).mem = s.mem := rfl

private theorem digest_word_transport (start back : Arm64.Memory) (source expected result : Addr)
    (memory : start = back) (pointer : source = expected)
    (value : back.read64 expected = result) : start.read64 source = result :=
  (congrArg (fun m : Arm64.Memory => m.read64 source) memory).trans
    ((congrArg back.read64 pointer).trans value)

set_option maxRecDepth 16384 in
theorem digest_word {base s input} (entry : DigestEntry base s input) (scope : BorrowScope)
    (permission : ScopedPermissions scope s.mem) (initial : ChainLoaded s input) (tail : TailLoaded s input) (i : Fin 8) :
    hashValue (lastDigest (lengthReady s input)) i.val = (digestState input).words.get i := by
  let ready := lengthReady s input
  let back := lastReturned ready
  let start := lastDigest ready
  have geo := digest_geometry entry.toBorrowEntry scope permission
  exact digest_word_transport start.mem back.mem (hashSlot start i.val) (hashAddr s i) _
    (native_reset_memory back) (congrArg (· + wordOffset i.val) geo.hash)
    (last_chain entry.toBorrowEntry scope permission initial tail i)

private theorem digest_emitter (start : CPU) (expected : State) (i : Fin 64) (output : Addr)
    (ptr : start.reg 9#5 = output)
    (index : start.reg 5#5 = 0#64) (apart : DigestDisjoint start)
    (words : ∀ j : Fin 8, hashValue start j.val = expected.words.get j) :
    (emitDigest start 8).mem.read8 (output + BitVec.ofNat 64 i.val) = expected.bytes[i.val].toBitVec :=
  (congrArg (fun p : Addr => (emitDigest start 8).mem.read8 (p + BitVec.ofNat 64 i.val)) ptr).symm.trans
    (digestOutput_reference start (emitDigest start 8) expected (emitDigest_effect start index apart 8 (by decide)) words i)

theorem final_memory (s : CPU) (input : Input) :
    (done s input).mem = (emitted (lengthReady s input)).mem :=
  (caller_return_memory 0 (statusSite s input)).trans (seedFinalizeStatus_effect _).2.2.1

set_option maxRecDepth 16384 in
theorem final_bytes {base s input} (entry : DigestEntry base s input) (scope : BorrowScope)
    (permission : ScopedPermissions scope s.mem) (initial : ChainLoaded s input) (tail : TailLoaded s input) (i : Fin 64) :
    (done s input).mem.read8 (s.reg 11#5 + BitVec.ofNat 64 i.val) = (digestState input).bytes[i.val].toBitVec := by
  have geo := digest_geometry entry.toBorrowEntry scope permission
  have actual := digest_emitter (lastDigest (lengthReady s input)) (digestState input) i _
    geo.output geo.index (digest_memory entry scope permission).disjoint (digest_word entry scope permission initial tail)
  exact (congrArg (fun m : Arm64.Memory => m.read8 (s.reg 11#5 + BitVec.ofNat 64 i.val))
    (final_memory s input)).trans actual

private theorem transport_chain (after emitted back : Arm64.Memory) (p word : Addr)
    (memory : after = emitted)
    (cells : ∀ j : Fin 8, emitted.cells (p + BitVec.ofNat 64 j.val) = back.cells (p + BitVec.ofNat 64 j.val))
    (chain : back.read64 p = word) : after.read64 p = word :=
  (congrArg (fun m : Arm64.Memory => m.read64 p) memory).trans
    ((@read64_eq_of_cells emitted back p cells).trans chain)

private theorem emitted_chain_cell {base s input} (entry : DigestEntry base s input) (scope : BorrowScope)
    (permission : ScopedPermissions scope s.mem) (i j : Fin 8) :
    (emitFinal (lastReturned (lengthReady s input))).mem.cells (hashAddr s i + BitVec.ofNat 64 j.val) =
      (lastReturned (lengthReady s input)).mem.cells (hashAddr s i + BitVec.ofNat 64 j.val) := by
  let p := hashAddr s i + BitVec.ofNat 64 j.val
  have gap : 64 ≤ (p - s.reg 11#5).toNat :=
    caller_outside_delta (digest s) entry.digestValid p
      (fun hit => entry.digestContext p ⟨hit, hash_cell_in_context entry.toMarkerEntry i j⟩)
  exact digest_keeps_cell entry scope permission (hashAddr s i + BitVec.ofNat 64 j.val) gap

set_option maxRecDepth 16384 in
theorem final_chain {base s input} (entry : DigestEntry base s input) (scope : BorrowScope)
    (permission : ScopedPermissions scope s.mem) (initial : ChainLoaded s input) (tail : TailLoaded s input) (i : Fin 8) :
    (done s input).mem.read64 (hashAddr s i) = (digestState input).words.get i :=
  transport_chain (done s input).mem (emitFinal (lastReturned (lengthReady s input))).mem
    (lastReturned (lengthReady s input)).mem (hashAddr s i) ((digestState input).words.get i)
    (final_memory s input) (emitted_chain_cell entry scope permission i)
    (last_chain entry.toBorrowEntry scope permission initial tail i)

end Crypto.SHA512Final.RISCV64
