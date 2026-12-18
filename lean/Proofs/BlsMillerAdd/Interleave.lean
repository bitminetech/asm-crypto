import Proofs.BlsMillerAdd.One
import Proofs.Keccak256.WordFrame

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 5200000

namespace Crypto.BlsMillerAdd

open Crypto.Poly1305 (Word)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.ARM64.Imported (address_reconstruct write64_cells_outside)

private theorem write64_cell (m : Arm64.Memory) (p v : Word) (i : Fin 8) :
    let a := p + BitVec.ofNat 64 i.val
    (m.write64 p v).cells a =
      some ((m.rawPerm a).map (fun perm => { perm with lazyFree := false }), v.extractLsb' (8 * i.val) 8) := by
  obtain ⟨i, hi⟩ := i
  interval_cases i <;>
    simp (config := {decide := true}) [Arm64.Memory.write64, Arm64.Memory.write8, Arm64.Memory.rawPerm,
      BitVec.add_right_inj, Nat.reduceMul, BitVec.add_zero, Option.map]
  all_goals split <;> simp_all

private theorem write64_comm (m : Arm64.Memory) (p q v w : Word)
    (apart : ∀ i j : Fin 8, p + BitVec.ofNat 64 i.val ≠ q + BitVec.ofNat 64 j.val) :
    (m.write64 p v).write64 q w = (m.write64 q w).write64 p v := by
  apply Arm64.Memory.ext
  funext a
  by_cases close : (a - p).toNat < 8
  · let i : Fin 8 := ⟨(a - p).toNat, close⟩
    have atP : p + BitVec.ofNat 64 i.val = a := address_reconstruct _ _
    have far : 8 ≤ (a - q).toNat := by
      by_contra! near
      let j : Fin 8 := ⟨(a - q).toNat, near⟩
      exact apart i j (atP.trans (address_reconstruct q a).symm)
    rw [write64_cells_outside _ _ _ _ far, ← atP, write64_cell, write64_cell]
    rw [Arm64.Memory.rawPerm, Arm64.Memory.rawPerm, atP, write64_cells_outside _ _ _ _ far]
  · have far : 8 ≤ (a - p).toNat := Nat.le_of_not_gt close
    rw [write64_cells_outside _ _ _ _ far]
    by_cases near : (a - q).toNat < 8
    · let j : Fin 8 := ⟨(a - q).toNat, near⟩
      have atQ : q + BitVec.ofNat 64 j.val = a := address_reconstruct _ _
      rw [← atQ, write64_cell, write64_cell, Arm64.Memory.rawPerm, Arm64.Memory.rawPerm,
        atQ, write64_cells_outside _ _ _ _ far]
    · rw [write64_cells_outside _ _ _ _ (Nat.le_of_not_gt near),
        write64_cells_outside _ _ _ _ far, write64_cells_outside _ _ _ _ (Nat.le_of_not_gt near)]


private theorem move_past_zeroes (m : Arm64.Memory) (p v : Word) (i n : Nat)
    (short : i < 6) (bound : n ≤ 6) :
    (writeWords m (p + 48#64) (fun _ => 0) n).write64 (p + BitVec.ofNat 64 (8*i)) v =
    writeWords (m.write64 (p + BitVec.ofNat 64 (8*i)) v) (p + 48#64) (fun _ => 0) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [writeWords, writeWords, ← ih (by omega)]
    apply write64_comm
    intro a b
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc,
      ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add]
    intro eq
    rw [BitVec.add_right_inj] at eq
    have bits := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at bits
    omega

theorem interleave (m : Arm64.Memory) (p src : Word) (i : Nat) (small : i < 6) :
    ((fill m p src i).write64 (p + BitVec.ofNat 64 (8*i))
      (m.read64 (src + BitVec.ofNat 64 (8*i)))).write64 (p + BitVec.ofNat 64 (8*i) + 48#64) 0 =
    fill m p src (i+1) := by
  rw [fill, move_past_zeroes _ _ _ i i small (by omega), fill, writeWords]
  rw [show p + BitVec.ofNat 64 (8*i) + 48#64 = p + 48#64 + BitVec.ofNat 64 (8*i) by bv_omega]
  rfl

#print axioms interleave

end Crypto.BlsMillerAdd
