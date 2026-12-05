import Proofs.KzgFrInverse.RISCVMultiplyLift
import Proofs.KzgFrInverse.Scalar

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (execute fragment_replay CodeGrants)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs wordAt)
open Crypto.Kzg.FrMul (referenceValue)
open Crypto.Kzg.FrMul.RISCV64
  (Inputs Footprints SerialResult CallGrants program resultRegion leftRegion rightRegion stackRegion
   savedMemory load_limbs_outside image_checked call_grants)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open EthLib.Cryptography.Bls (Fr)

private theorem output_words {s t : CPU} {answer : Words} (size : (resultRegion s).Valid)
    (effect : SerialResult s t answer) : readLimbs t.mem (resultRegion s).base = answer := by
  have word (i : Fin 4) :
      t.mem.read64 ((resultRegion s).base + BitVec.ofNat 64 (8 * i.val)) = wordAt answer i.val := by
    rw [effect.memory, writeLimbs]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have a := word 0
  have b := word 1
  have d := word 2
  have e := word 3
  cases answer
  simp [readLimbs, wordAt] at a b d e ⊢
  exact ⟨a, b, d, e⟩

theorem product_value {s out : CPU} {answer : Words} (areas : Footprints s)
    (result : SerialResult s out answer) (a b : Fr)
    (left : (readLimbs s.mem (leftRegion s).base).value = encodeValue a)
    (right : (readLimbs s.mem (rightRegion s).base).value = encodeValue b) :
    (readLimbs out.mem (resultRegion s).base).value = encodeValue (a * b) := by
  have originalL := load_limbs_outside s areas.stack (leftRegion s) areas.left areas.leftSeparate
    (by change 32 ≤ 32; decide)
  have originalR := load_limbs_outside s areas.stack (rightRegion s) areas.right areas.rightSeparate
    (by change 32 ≤ 32; decide)
  have numerical := result.refer
  change answer.value = referenceValue (readLimbs (savedMemory s) (leftRegion s).base).value
    (readLimbs (savedMemory s) (rightRegion s).base).value at numerical
  rw [originalL, originalR, left, right, encode_mul] at numerical
  rw [output_words areas.result result, numerical]

theorem multiply_replays {base : Addr} (s : CPU) (pc : s.pc = Routine.multiply.address base)
    (bound : LinkedCodeLoaded base s.mem) (exec : CodeGrants Routine.multiply.bytes (Routine.multiply.address base) s)
    (grants : CallGrants s) :
    LinkedReplay base s (Crypto.Poly1305.RISCV64.observations program s) (execute program s) := by
  have here : s.pc = Routine.multiply.address base + BitVec.ofNat 64 0 := by simpa using pc
  obtain ⟨events, path⟩ := fragment_replay image_checked here (bound.bytes .multiply) exec (call_grants s grants)
  exact path.observations_eq ▸ of_multiply bound path

end Crypto.Kzg.FrInverse.RISCV64
