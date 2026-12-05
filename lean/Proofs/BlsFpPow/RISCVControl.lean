import Proofs.BlsFpPow.RISCVFetched

namespace Crypto.BlsFpPow.RISCV64

open Crypto.RISCV64 (Addr CPU pc_put pc_advance reg_put reg_advance reg_zero)
open Crypto.RISCV64.SailPort (branchTaken)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.Keccak256 (byteLength decodeSequence instructionAt)

def parse (off : Nat) : Option Op :=
  instructionAt (decodeSequence decodeChunk Op.width (byteLength riscvInstructions) 0 riscvInstructions) off

inductive LatchSite where
  | scan | first | round

def LatchSite.offset : LatchSite → Nat
  | .scan => 184
  | .first => 266
  | .round => 364

def LatchSite.displacement : LatchSite → BitVec 13
  | .scan => -30#13
  | .first => 102
  | .round => -94#13

def LatchSite.nonnegative : LatchSite → Bool
  | .first => false
  | _ => true

def LatchSite.taken (site : LatchSite) (index : Nat) : Bool :=
  if site.nonnegative then decide (0 < index) else index == 0

def decrement : Op := .core (scalar (.addi 19 19 (-1#64)) 2)

def LatchSite.jump (site : LatchSite) : Op := .branchSigned site.nonnegative site.displacement

theorem LatchSite.fetched (site : LatchSite) :
    parse site.offset = some decrement ∧ parse (site.offset + 2) = some site.jump := by
  cases site <;> decide +kernel

private theorem latch_condition (site : LatchSite) (i : Fin 96) :
    branchTaken (Op.branchCode site.nonnegative) (BitVec.ofNat 64 i.val - 1#64) 0#64 = site.taken i.val := by
  have signed : ∀ i : Fin 96,
      branchTaken (Op.branchCode true) (BitVec.ofNat 64 i.val - 1#64) 0#64 = decide (0 < i.val) ∧
      branchTaken (Op.branchCode false) (BitVec.ofNat 64 i.val - 1#64) 0#64 = (i.val == 0) := by decide +kernel
  cases site
  · exact (signed i).1
  · exact (signed i).2
  · exact (signed i).1

structure Latched (s t : CPU) (site : LatchSite) (index : Nat) : Prop where
  pc : t.pc = (if site.taken index then s.pc + 2#64 + site.displacement.signExtend 64 else s.pc + 6#64)
  counter : t.reg 19 = s.reg 19 - 1#64
  regs : ∀ r, r ≠ 19#5 → t.reg r = s.reg r
  memory : t.mem = s.mem

set_option maxRecDepth 12000 in
theorem latch_effect (s : CPU) (site : LatchSite) (i : Fin 96)
    (counter : s.reg 19 = BitVec.ofNat 64 i.val) :
    Latched s (site.jump.step (decrement.step s)) site i.val := by
  let ready := (s.advance 2).put 19 (s.reg 19 - 1#64)
  have staged : decrement.step s = ready := by
    change (s.advance 2).put 19 (s.reg 19 + (-1#64)) = _
    rw [← BitVec.sub_eq_add_neg]
  have value : ready.reg 19 = s.reg 19 - 1#64 := by
    simp [ready, reg_put]
  have active : branchTaken (Op.branchCode site.nonnegative) (ready.reg 19) (ready.reg 0) = site.taken i.val := by
    rw [value, counter, reg_zero]
    exact latch_condition site i
  rw [staged]
  change Latched s (if branchTaken (Op.branchCode site.nonnegative) (ready.reg 19) (ready.reg 0)
    then { ready with pc := ready.pc + site.displacement.signExtend 64 } else ready.advance 4) site i.val
  rw [active]
  have other (r : BitVec 5) (different : r ≠ 19#5) : ready.reg r = s.reg r := by
    by_cases zero : r = 0#5
    · subst r
      change ready.reg 0 = s.reg 0
      exact (reg_zero ready).trans (reg_zero s).symm
    · simp [ready, reg_put, zero, different]
  cases taken : site.taken i.val
  · change Latched s (ready.advance 4) site i.val
    refine ⟨?_, value, other, rfl⟩
    simp [taken, ready, BitVec.add_assoc]
  · change Latched s { ready with pc := ready.pc + site.displacement.signExtend 64 } site i.val
    refine ⟨?_, value, other, rfl⟩
    simp [taken, ready, BitVec.add_assoc]

end Crypto.BlsFpPow.RISCV64
