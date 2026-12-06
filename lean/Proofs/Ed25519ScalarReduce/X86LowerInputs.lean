import Proofs.Ed25519ScalarReduce.ARMConstants
import Proofs.Ed25519ScalarReduce.X86LowerBorrow

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModMul (radix Modulus)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.Ed25519.ScalarReduce.ARM64 (modulusLimbs)

private theorem word_congr (x y : Mem) (address : Val)
    (same : ∀ j : Fin 8, x.read (address + BitVec.ofNat 64 j.val) =
      y.read (address + BitVec.ofNat 64 j.val)) :
    x.readSize .q address = y.readSize .q address := by
  apply Mem.readN_congr
  intro j fits
  exact same ⟨j, fits⟩

theorem Invocation.lower_pool_word {base : Val} (call : Invocation base) (i : Fin 17) :
    (lowerEntry base call.cpu).mem.readSize .q ((poolRegion base).base + BitVec.ofNat 64 (8 * i.val)) =
      BitVec.ofNat 64 modulusWords[i.val]! := by
  refine (word_congr _ _ _ ?_).trans (call.poolWords i)
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have inPool := caller_region_contains_offset _ call.pool.extent (8 * i.val + j.val) (by
    change 8 * i.val + j.val < 136
    have := i.isLt
    have := j.isLt
    omega)
  exact call.lower_unchanged _ (fun hit => call.scratchPool _ ⟨hit, inPool⟩)

private theorem word_at_zero (m : Mem) (p : Val) :
    m.readSize .q (p + BitVec.ofNat 64 (8 * (0 : Fin 17).val)) = m.readSize .q p := by
  change m.readSize .q (p + 0#64) = m.readSize .q p
  rw [BitVec.add_zero]

attribute [local irreducible] beforeFirst

theorem Invocation.lower_modulus_limbs {base : Val} (call : Invocation base) :
    readLimbs (lowerEntry base call.cpu).mem (poolRegion base).base = modulusLimbs 0 := by
  let mem := (lowerEntry base call.cpu).mem
  let p := (poolRegion base).base
  have w0 : mem.readSize .q p = BitVec.ofNat 64 modulusWords[0]! :=
    (word_at_zero mem p).symm.trans (call.lower_pool_word 0)
  have w1 : mem.readSize .q (p + 8#64) = BitVec.ofNat 64 modulusWords[1]! := call.lower_pool_word 1
  have w2 : mem.readSize .q (p + 16#64) = BitVec.ofNat 64 modulusWords[2]! := call.lower_pool_word 2
  have w3 : mem.readSize .q (p + 24#64) = BitVec.ofNat 64 modulusWords[3]! := call.lower_pool_word 3
  change readLimbs mem p = _
  simp only [readLimbs, w0, w1, w2, w3, modulusLimbs, Nat.reduceAdd]

theorem Invocation.lower_modulus {base : Val} (call : Invocation base) :
    Modulus (readLimbs (lowerEntry base call.cpu).mem (poolRegion base).base).value
      ((lowerEntry base call.cpu).mem.readSize .q ((poolRegion base).base + 32#64)).toNat := by
  have inverseWord : (lowerEntry base call.cpu).mem.readSize .q ((poolRegion base).base + 32#64) =
    BitVec.ofNat 64 modulusWords[4]! := call.lower_pool_word 4
  rw [call.lower_modulus_limbs, inverseWord]
  exact modulus_valid

theorem Invocation.lower_right_limbs {base : Val} (call : Invocation base) :
    readLimbs (lowerEntry base call.cpu).mem ((poolRegion base).base + 72#64) = modulusLimbs 9 := by
  let mem := (lowerEntry base call.cpu).mem
  let p := (poolRegion base).base
  have w0 : mem.readSize .q (p + 72#64) = BitVec.ofNat 64 modulusWords[9]! := call.lower_pool_word 9
  have w1 : mem.readSize .q (p + 72#64 + 8#64) = BitVec.ofNat 64 modulusWords[10]! := by
    rw [show p + 72#64 + 8#64 = p + 80#64 from by bv_omega]
    exact call.lower_pool_word 10
  have w2 : mem.readSize .q (p + 72#64 + 16#64) = BitVec.ofNat 64 modulusWords[11]! := by
    rw [show p + 72#64 + 16#64 = p + 88#64 from by bv_omega]
    exact call.lower_pool_word 11
  have w3 : mem.readSize .q (p + 72#64 + 24#64) = BitVec.ofNat 64 modulusWords[12]! := by
    rw [show p + 72#64 + 24#64 = p + 96#64 from by bv_omega]
    exact call.lower_pool_word 12
  change readLimbs mem (p + 72#64) = _
  simp only [readLimbs, w0, w1, w2, w3, modulusLimbs, Nat.reduceAdd]

theorem Invocation.lower_right_bound {base : Val} (call : Invocation base) :
    (readLimbs (lowerEntry base call.cpu).mem ((poolRegion base).base + 72#64)).value <
      (readLimbs (lowerEntry base call.cpu).mem (poolRegion base).base).value := by
  rw [call.lower_right_limbs, call.lower_modulus_limbs]
  decide +kernel

def Invocation.lower_input {base : Val} (call : Invocation base) :
    ScalarMul.X86_64.Invocation (Text.multiply.address base) :=
  call.lower_child call.lower_modulus call.lower_right_bound

end Crypto.Ed25519.ScalarReduce.X86_64
