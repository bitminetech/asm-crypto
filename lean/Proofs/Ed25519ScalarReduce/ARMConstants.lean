import Proofs.Ed25519ScalarReduce.ARMInvocation
import Proofs.ModularAdd.ARMMemory

namespace Crypto.Ed25519.ScalarReduce.ARM64

open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModMul (radix)

def modulusLimbs (first : Nat) : Words :=
  ⟨BitVec.ofNat 64 modulusWords[first]!, BitVec.ofNat 64 modulusWords[first + 1]!,
    BitVec.ofNat 64 modulusWords[first + 2]!, BitVec.ofNat 64 modulusWords[first + 3]!⟩

theorem Invocation.pool_limbs {base : Addr} (call : Invocation base) (first : Nat) (within : first + 4 ≤ 17) :
    readLimbs call.cpu.mem ((poolRegion base).base + BitVec.ofNat 64 (8 * first)) = modulusLimbs first := by
  have known (j : Nat) (bound : j < 4) :
      call.cpu.mem.read64 ((poolRegion base).base + BitVec.ofNat 64 (8 * first) + BitVec.ofNat 64 (8 * j)) =
        BitVec.ofNat 64 modulusWords[first + j]! := by
    have address : (poolRegion base).base + BitVec.ofNat 64 (8 * first) + BitVec.ofNat 64 (8 * j) =
        (poolRegion base).base + BitVec.ofNat 64 (8 * (first + j)) := by
      rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
    rw [address]
    exact call.poolWords ⟨first + j, by omega⟩
  have at0 : call.cpu.mem.read64 ((poolRegion base).base + BitVec.ofNat 64 (8 * first)) =
      BitVec.ofNat 64 modulusWords[first]! := by simpa using known 0 (by decide)
  have at1 := known 1 (by decide)
  have at2 := known 2 (by decide)
  have at3 := known 3 (by decide)
  simp only [readLimbs, modulusLimbs, at0, at1, at2, at3, Nat.reduceMul]

theorem order_words : (modulusLimbs 0).value = order := by decide +kernel
theorem radix_squared_words : (modulusLimbs 9).value = radix ^ 2 % order := by decide +kernel
theorem radix_cubed_words : (modulusLimbs 13).value = radix ^ 3 % order := by decide +kernel

end Crypto.Ed25519.ScalarReduce.ARM64
