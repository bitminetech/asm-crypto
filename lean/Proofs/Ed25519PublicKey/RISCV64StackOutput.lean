import Proofs.Ed25519PublicKey.RISCV64PointSnapshot

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells)
open Crypto.SHA512Block.RISCV64 (wordOffset)

def stackOutputStorage (s : CPU) (offset : Nat) (i : Nat) : Addr :=
  s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 offset + wordOffset i)

def stackOutputWord (offset i : Nat) : List Op :=
  [scalar (.load .double 5 2 (BitVec.ofNat 64 (offset + 8 * i))) 2,
    scalar (.store .double 5 8 (wordOffset i)) 4]

def writeStackOutput (s : CPU) (offset n : Nat) := execute ((List.range n).flatMap (stackOutputWord offset)) s

private theorem stackOutputWord_effect (s : CPU) (offset i : Nat) :
    let out := execute (stackOutputWord offset i) s
    out.mem = s.mem.write64 (s.reg 8#5 + wordOffset i) (stackOutputStorage s offset i) ∧
      (∀ r, r ≠ 5#5 → out.reg r = s.reg r) := by
  let got := (s.advance 2).put 5#5 (stackOutputStorage s offset i)
  have storeAddr : s.reg 2#5 + BitVec.ofNat 64 (offset + 8 * i) = s.reg 2#5 + BitVec.ofNat 64 offset + wordOffset i := by
    rw [wordOffset, BitVec.ofNat_add, BitVec.add_assoc]
  have fetch : (scalar (.load .double 5 2 (BitVec.ofNat 64 (offset + 8 * i))) 2).step s = got := by
    change (s.advance 2).put 5#5 (s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 (offset + 8 * i))) = _
    rw [storeAddr]
    rfl
  have put : (scalar (.store .double 5 8 (wordOffset i)) 4).step got =
      (got.advance 4).write (s.mem.write64 (s.reg 8#5 + wordOffset i) (stackOutputStorage s offset i)) := by
    change (got.advance 4).write (got.mem.write64 (got.reg 8#5 + wordOffset i) (got.reg 5#5)) = _
    simp (config := {decide := true}) [got]
  simp only [stackOutputWord, execute, List.foldl_cons, List.foldl_nil, show BitVec.ofNat 64 (8 * i) = wordOffset i from rfl, fetch, put]
  refine ⟨rfl, ?_⟩
  intro r keep
  rw [Crypto.RISCV64.reg_write, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put, if_neg keep,
    Crypto.RISCV64.reg_advance]
  split
  · rename_i zero
    rw [zero, Crypto.RISCV64.reg_zero]
  · rfl

structure StackOutputAccess (s : CPU) (offset : Nat) : Prop where
  apart : ∀ (i : Fin 4) (j : Fin 8),
    32 ≤ (s.reg 2#5 + BitVec.ofNat 64 offset + wordOffset i.val + BitVec.ofNat 64 j.val - s.reg 8#5).toNat

set_option maxRecDepth 8192 in
theorem stackOutput_effect (s : CPU) (offset : Nat) (access : StackOutputAccess s offset) (n : Nat) (bound : n ≤ 4) :
    let out := writeStackOutput s offset n
    out.mem = Crypto.HMACSHA256.ARM64.writeWords s.mem (s.reg 8#5) (stackOutputStorage s offset) n ∧
      ∀ r, r ≠ 5#5 → out.reg r = s.reg r := by
  induction n with
  | zero => exact ⟨rfl, fun _ _ => rfl⟩
  | succ n ih =>
    let mid := writeStackOutput s offset n
    have before := ih (by omega)
    have after := stackOutputWord_effect mid offset n
    have original : stackOutputStorage mid offset n = stackOutputStorage s offset n := by
      unfold stackOutputStorage
      rw [before.2 2#5 (by decide)]
      apply read64_eq_of_cells
      intro j
      rw [before.1]
      exact writeWords_outside _ _ _ n _ ((show 8 * n ≤ 32 by omega).trans (access.apart ⟨n, by omega⟩ j))
    have equal : writeStackOutput s offset (n + 1) = execute (stackOutputWord offset n) mid := by
      simp only [writeStackOutput, List.range_succ, List.flatMap_append, List.flatMap_singleton, execute_append]
      rfl
    dsimp only
    rw [equal]
    refine ⟨?_, fun r keep => (after.2 r keep).trans (before.2 r keep)⟩
    rw [after.1, before.1, before.2 8#5 (by decide), original]
    rfl

end Crypto.Ed25519.PublicKey.RISCV64
