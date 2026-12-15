import Proofs.BlsAggregateKeys.X86Prefix
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
namespace Crypto.BlsAggregateKeys.X86_64
open Crypto.BlsG1Add.ARM64 (storeWords stores_outside)
open Crypto.BlsG1Double (pointRegion)
open X86

def reverseCopy (m : Arm64.Memory) (dst src : Val) :=
  storeWords dst m (reverseWrites (inputWord m src) 18)

theorem reverse_outside (m : Arm64.Memory) (dst src : Val) (d : (pointRegion dst).Valid)
    (p : Val) (away : ¬(pointRegion dst).Contains p) :
    (reverseCopy m dst src).cells p = m.cells p := stores_outside d m (reverseWrites (inputWord m src) 18) p away

open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Conjugate (copyWords copied_word)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFpNeg.ARM64 (readWords)

theorem reverse_field (m : Arm64.Memory) (dst src : Word) (field : Nat)
    (fits : field * 6 + 6 ≤ 18) (d : (pointRegion dst).Valid) :
    fieldValue (reverseCopy m dst src) (dst + BitVec.ofNat 64 (48*field)) =
      fieldValue m (src + BitVec.ofNat 64 (48*field)) := by
  have word (i : Fin 6) :
      (reverseCopy m dst src).read64 (dst + BitVec.ofNat 64 (48*field) + BitVec.ofNat 64 (8 * i.val)) =
        m.read64 (src + BitVec.ofNat 64 (48*field) + BitVec.ofNat 64 (8 * i.val)) := by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have address : 48*field + 8 * i.val = 8*(6*field + i.val) := by omega
    rw [address]
    exact reverse_word m dst (inputWord m src) d ⟨6*field + i.val,by have := i.isLt;omega⟩
  apply congrArg Crypto.BlsFpNeg.Words.value
  unfold readWords
  rw [show (reverseCopy m dst src).read64 (dst + BitVec.ofNat 64 (48*field)) =
      m.read64 (src + BitVec.ofNat 64 (48*field)) from by simpa using word 0]
  have numeral (i : Nat) (bound : i < 6) :
      (reverseCopy m dst src).read64 (dst + BitVec.ofNat 64 (48*field) + BitVec.ofNat 64 (8 * i)) =
        m.read64 (src + BitVec.ofNat 64 (48*field) + BitVec.ofNat 64 (8 * i)) := word ⟨i,bound⟩
  exact congr (congr (congr (congr (congr rfl (numeral 1 (by decide))) (numeral 2 (by decide)))
    (numeral 3 (by decide))) (numeral 4 (by decide))) (numeral 5 (by decide))

theorem reverse_point (m : Arm64.Memory) (dst src : Word) (d : (pointRegion dst).Valid) :
    BlsG1Double.pointValue (reverseCopy m dst src) dst = BlsG1Double.pointValue m src := by
  have x := reverse_field m dst src 0 (by decide) d
  have y := reverse_field m dst src 1 (by decide) d
  have z := reverse_field m dst src 2 (by decide) d
  rw [show BitVec.ofNat 64 (48 * 0) = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero] at x
  exact Prod.ext x (Prod.ext y z)

end Crypto.BlsAggregateKeys.X86_64
