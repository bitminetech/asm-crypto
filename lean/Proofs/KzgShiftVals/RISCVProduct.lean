import Proofs.Poly1305.RISCV64TraceFlow
import Proofs.KzgShiftVals.ARMMemory
import Proofs.KzgShiftVals.RISCVPreludePath
import Proofs.KzgFrMul.RISCVSerial
import Proofs.KzgFrMul.RISCVInvocation

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (Replay CodeGrants loaded fragment_replay execute)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs)
open Crypto.Kzg.FrMul.RISCV64 (CallGrants Inputs SerialResult program serial_effect
  poolAddress savedMemory stackRegion call_grants load_limbs_outside read_outside_stack)

theorem product_inputs (s : CPU) (pool right : Region)
    (poolBase : poolAddress s = pool.base) (rightBase : s.reg 12 = right.base)
    (stack : (stackRegion s).Valid)
    (poolValid : pool.Valid) (rightValid : right.Valid)
    (poolSeparate : (stackRegion s).Disjoint pool) (rightSeparate : (stackRegion s).Disjoint right)
    (poolSize : 40 ≤ pool.bytes) (rightSize : 32 ≤ right.bytes)
    (modulus : readLimbs s.mem pool.base = Crypto.Kzg.FrSub.modulusWords)
    (inverse : s.mem.read64 (pool.base + 32#64) = BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse)
    (rightBound : (readLimbs s.mem right.base).value < Crypto.Kzg.FrSub.modulus) :
    Inputs s := by
  constructor
  · rw [poolBase, load_limbs_outside s stack pool poolValid poolSeparate (by omega)]
    exact modulus
  · rw [poolBase]
    exact (read_outside_stack s stack pool poolValid poolSeparate 32 poolSize).trans inverse
  · rw [rightBase, load_limbs_outside s stack right rightValid rightSeparate rightSize]
    exact rightBound

set_option maxRecDepth 12000 in
theorem product_replay {base : Addr} (s : CPU) (atCall : s.pc = Image.address base .product)
    (image : loaded (Image.bytes .product) (Image.address base .product) s)
    (rights : CodeGrants (Image.bytes .product) (Image.address base .product) s)
    (access : CallGrants s) (inputs : Inputs s) :
    ∃ answer, Path base s (Crypto.Poly1305.RISCV64.observations program s) (execute program s) ∧
      SerialResult s (execute program s) answer := by
  have pc : s.pc = Image.address base .product + BitVec.ofNat 64 0 := by
    simpa only [BitVec.add_zero] using atCall
  obtain ⟨trace, native⟩ := fragment_replay Crypto.Kzg.FrMul.RISCV64.image_checked pc image rights
    (call_grants s access)
  obtain ⟨answer, values⟩ := serial_effect s inputs
  exact ⟨answer, native.observations_eq ▸ Path.single .product native, values⟩

open Crypto.Kzg.FrMul.RISCV64 (Footprints resultRegion leftRegion rightRegion savedStack saved_words)
open Crypto.Kzg.ShiftVals.ARM64 (MemoryChange write_words write_scalar)
open Crypto.Kzg.FrInverse (encodeValue encode_mul)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.P256.ModAdd.RISCV64 (wordAt)
open EthLib.Cryptography.Bls (Fr)

theorem product_frame {s t : CPU} {answer : Words} (regions : Footprints s)
    (result : SerialResult s t answer) :
    MemoryChange s.mem t.mem (fun p => (stackRegion s).Contains p ∨ (resultRegion s).Contains p) := by
  have written : (⟨savedStack s, 8 * 9⟩ : Region).Valid := by
    have h := regions.stack
    change (savedStack s).toNat + 80 ≤ 2 ^ 64 at h
    change (savedStack s).toNat + 8 * 9 ≤ 2 ^ 64
    omega
  have spill : MemoryChange s.mem (savedMemory s) (stackRegion s).Contains := by
    rw [saved_words]
    apply (write_words _ _ _ _ written).weaken
    intro p cp
    change (savedStack s).toNat ≤ p.toNat ∧ p.toNat < (savedStack s).toNat + 72 at cp
    change (savedStack s).toNat ≤ p.toNat ∧ p.toNat < (savedStack s).toNat + 80
    exact ⟨cp.1, by omega⟩
  rw [result.memory]
  exact (spill.weaken (fun _ h => Or.inl h)).trans
    ((write_scalar (savedMemory s) (s.reg 10) answer regions.result).weaken (fun _ h => Or.inr h))

theorem product_result {s t : CPU} {answer : Words} (regions : Footprints s)
    (result : SerialResult s t answer) (a b : Fr)
    (left : (readLimbs s.mem (leftRegion s).base).value = encodeValue a)
    (right : (readLimbs s.mem (rightRegion s).base).value = encodeValue b) :
    (readLimbs t.mem (resultRegion s).base).value = encodeValue (a * b) := by
  have a0 := load_limbs_outside s regions.stack (leftRegion s) regions.left regions.leftSeparate (by change 32 ≤ 32; decide)
  have b0 := load_limbs_outside s regions.stack (rightRegion s) regions.right regions.rightSeparate (by change 32 ≤ 32; decide)
  have value := result.refer
  change answer.value = Crypto.Kzg.FrMul.referenceValue (readLimbs (savedMemory s) (leftRegion s).base).value
    (readLimbs (savedMemory s) (rightRegion s).base).value at value
  rw [a0, b0, left, right, encode_mul] at value
  have word (i : Fin 4) :
      t.mem.read64 ((resultRegion s).base + BitVec.ofNat 64 (8 * i.val)) = wordAt answer i.val := by
    rw [result.memory, writeLimbs]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have limbs : readLimbs t.mem (resultRegion s).base = answer := by
    have a := word 0
    have b := word 1
    have d := word 2
    have e := word 3
    cases answer
    simp [readLimbs, wordAt] at a b d e ⊢
    exact ⟨a, b, d, e⟩
  rwa [limbs]

end Crypto.Kzg.ShiftVals.RISCV64
