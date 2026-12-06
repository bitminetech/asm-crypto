import Proofs.Ed25519PublicKey.RISCV64PowerEntryGeometry

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (Op execute execute_keeps_register)
open Crypto.X25519.Add (Words FieldElement)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (write64_cells_outside address_delta)
open EthLib.Base.ByteOrder (ofLE)

private def identityWords : Words := ⟨1, 0, 0, 0⟩
def identityLimb (i : Nat) : Addr := if i = 0 then 1 else 0

theorem powerSetAccumulator_words (s : CPU) :
    (execute powerSetAccumulator s).mem = writeWords s.mem (s.reg 2#5 + 32#64) identityLimb 4 := by
  rw [accumulator_memory]
  simp only [writeWords, identityLimb]
  simp only [BitVec.add_assoc]
  rfl

private theorem identityWord (s : CPU) (i : Fin 4) :
    (execute powerSetAccumulator s).mem.read64 (s.reg 2#5 + 32#64 + BitVec.ofNat 64 (8 * i.val)) =
      identityLimb i.val := by
  rw [powerSetAccumulator_words]
  exact writeWords_word _ _ _ 4 i.val i.isLt (by decide)

private theorem powerSetAccumulator_identity (s : CPU) :
    memoryWords (execute powerSetAccumulator s) ((execute powerSetAccumulator s).reg 2#5 + 32#64) =
      identityWords := by
  have stack : (execute powerSetAccumulator s).reg 2#5 = s.reg 2#5 :=
    execute_keeps_register _ _ _ (by decide +kernel)
  rw [stack]
  have a : (execute powerSetAccumulator s).mem.read64 (s.reg 2#5 + 32#64) = 1#64 := by
    simpa [identityLimb] using identityWord s ⟨0, by decide⟩
  have b := identityWord s ⟨1, by decide⟩
  have c := identityWord s ⟨2, by decide⟩
  have d := identityWord s ⟨3, by decide⟩
  unfold memoryWords
  rw [a, show (execute powerSetAccumulator s).mem.read64 (s.reg 2#5 + 32#64 + 8) = 0#64 from b,
    show (execute powerSetAccumulator s).mem.read64 (s.reg 2#5 + 32#64 + 16) = 0#64 from c,
    show (execute powerSetAccumulator s).mem.read64 (s.reg 2#5 + 32#64 + 24) = 0#64 from d]
  rfl

set_option maxRecDepth 8192 in
theorem powerEntered_identity (s : CPU) : ofLE (powerAccumulator (powerEntered s)) = 1 := by
  rw [powerEntryShape]
  unfold powerAccumulator fieldAt
  rw [powerSetAccumulator_identity]
  decide +kernel

end Crypto.Ed25519.PublicKey.RISCV64
