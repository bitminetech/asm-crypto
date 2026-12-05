import Proofs.BlsFp12Conjugate.X86Copy
import Proofs.BlsFp12CyclotomicPow.X86Code
import Proofs.BlsFp12Conjugate.CopyMemory
import Proofs.X86_64.Memory64

namespace Crypto.BlsFp12CyclotomicPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.HMACSHA256.ARM64 (writeWords)

open Crypto.BlsFp12Conjugate (copiedRegion source_word)
open Crypto.BlsFp12Conjugate.X86_64 (Copied src dst copy_word)

set_option maxRecDepth 10000 in
theorem copy_prefix (s : Cpu) (live : s.ms = none) (total : Nat)
    (d : (copiedRegion (dst s) total).Valid) (r : (copiedRegion (src s) total).Valid)
    (shares : dst s = src s ∨ (copiedRegion (dst s) total).Disjoint (copiedRegion (src s) total))
    (n : Nat) (fits : n ≤ total) :
    Copied s (execute (List.replicate n copyWord).flatten s) n := by
  induction n with
  | zero => exact ⟨rfl, by simp [execute], by simp [execute], by simp [execute], live, rfl, rfl, rfl⟩
  | succ n ih =>
    let mid := execute (List.replicate n copyWord).flatten s
    have earlier := ih (by omega)
    simp only [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, execute_append]
    change Copied s (execute copyWord mid) (n + 1)
    have copy := copy_word mid earlier.live
    obtain ⟨memory, source, target, pc, running, stack, left, right⟩ := copy
    change (execute copyWord mid).mem = _ at memory
    change (execute copyWord mid).rip = _ at pc
    change src (execute copyWord mid) = src mid + 8#64 at source
    change dst (execute copyWord mid) = dst mid + 8#64 at target
    refine ⟨?_, ?_, ?_, ?_, running, stack.trans earlier.stack, left.trans earlier.dstSaved,
      right.trans earlier.srcSaved⟩
    · rw [memory, byteView_write64, byteView_read64]
      change (byteView mid.mem).write64 (dst mid) ((byteView mid.mem).read64 (src mid)) = _
      rw [earlier.source, earlier.target, earlier.memory]
      rw [source_word _ _ _ _ _ _ d r shares (Nat.le_refl _) (by omega)]
      rfl
    · rw [pc, earlier.pc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [source, earlier.source, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [target, earlier.target, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

end Crypto.BlsFp12CyclotomicPow.X86_64
