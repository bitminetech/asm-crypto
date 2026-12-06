import Proofs.SHA512Block.RISCV64InputWord
import Reference.SHA512Block

namespace Crypto.SHA512OneShot

open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.RISCV64 (inputBytes)

theorem inputOctets (m : Arm64.Memory) (p : Word) (n : Nat) :
    inputBytes m p n =
      (List.range n).map (fun j => UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 j))) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    unfold inputBytes
    rw [ih]
    congr 1
    · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    · apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply, BitVec.add_assoc]
      rw [BitVec.add_comm 1#64, ← show BitVec.ofNat 64 1 = 1#64 from rfl, ← BitVec.ofNat_add]

end Crypto.SHA512OneShot
