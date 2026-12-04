import Proofs.X25519Invert.RISCV64EntryValue

namespace Crypto.X25519.Invert.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (address_delta caller_outside_delta caller_region_contains_offset caller_region_read)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word read64_eq_of_cells writeWords_canRead)
open Crypto.X25519.Mul.RISCV64 (nthWord)

def InputSaved (s : CPU) (p : Addr) : Prop :=
  ∃ n : Nat, n < 104 ∧ p = (fullStack s).base + BitVec.ofNat 64 (128 + n)

private theorem local_stack (s : CPU) (r : EntryRegions s) : (entryHead s).reg 2#5 = (fullStack s).base + 64#64 := by
  have before := (saved_effect s).2.1
  have after := (initialization_effect (execute save s) (input_separation s r)).2.1
  exact (after.trans before).trans (local_base s).symm

private theorem saved_offset {s : CPU} (p : Addr) (saved : InputSaved s p) (offset : Nat) (fits : offset ≤ 128) :
    (p - ((fullStack s).base + BitVec.ofNat 64 offset)).toNat = 128 - offset + (p - ((fullStack s).base + 128#64)).toNat := by
  obtain ⟨n, hn, rfl⟩ := saved
  rw [ARM64.translated_difference, ARM64.translated_difference]
  have a : BitVec.ofNat 64 (128 + n) - BitVec.ofNat 64 offset = BitVec.ofNat 64 (128 - offset + n) := by
    have shape : 128 + n = 128 - offset + n + offset := by omega
    rw [shape, BitVec.ofNat_add, BitVec.add_sub_cancel]
  have b : BitVec.ofNat 64 (128 + n) - 128#64 = BitVec.ofNat 64 n := by
    rw [Nat.add_comm, BitVec.ofNat_add, BitVec.add_sub_cancel]
  rw [a, b, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64),
    Nat.mod_eq_of_lt (by omega : 128 - offset + n < 2^64)]

theorem frame_cells (s out : CPU) (r : EntryRegions s) (body : BodyFrame (entryHead s) out)
    (p : Addr) (saved : InputSaved s p) : out.mem.cells p = (execute save s).mem.cells p := by
  have stack := local_stack s r
  have init := (initialization_effect (execute save s) (input_separation s r)).1
  have loc : (execute save s).reg 2#5 = (fullStack s).base + 64#64 := ((saved_effect s).2.1).trans (local_base s).symm
  have product : (p - ((fullStack s).base + 64#64 + 32#64)).toNat ≥ 32 := by
    rw [BitVec.add_assoc]
    change 32 ≤ (p - ((fullStack s).base + BitVec.ofNat 64 96)).toNat
    rw [saved_offset p saved 96 (by decide)]
    omega
  have localInput : 32 ≤ (p - ((fullStack s).base + 64#64)).toNat := by
    change 32 ≤ (p - ((fullStack s).base + BitVec.ofNat 64 64)).toNat
    rw [saved_offset p saved 64 (by decide)]
    omega
  have scratch : 64 ≤ (p - ((fullStack s).base + 64#64 - 64#64)).toNat := by
    rw [BitVec.add_sub_cancel]
    have distance := saved_offset p saved 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at distance
    omega
  have outside : OutsideBody ((entryHead s).reg 2#5) p := by
    unfold OutsideBody
    rw [stack]
    exact ⟨scratch, product⟩
  have head : (entryHead s).mem.cells p = (execute save s).mem.cells p := by
    unfold entryHead
    rw [init, initializationWrites, loc, writeWords_outside _ _ _ _ _ product, writeWords_outside _ _ _ _ _ localInput]
  exact (body.outside p outside).trans head

theorem saved_address_inside (s current : CPU) (r : EntryRegions s)
    (sp : current.reg 2#5 = s.reg 2#5 - 176#64) (i : Nat) (fits : i < 13) (j : Fin 8) :
    InputSaved s (savedAddress current i + BitVec.ofNat 64 j.val) := by
  refine ⟨8 * i + j.val, by have := j.isLt; omega, ?_⟩
  unfold savedAddress
  rw [sp, BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 64 = 64#64 from rfl, saved_base]
  simp only [BitVec.ofNat_add, BitVec.add_assoc]

theorem restore_values (s current : CPU) (r : EntryRegions s) (body : BodyFrame (entryHead s) current)
    (i : Fin 13) : current.mem.read64 (savedAddress current i.val) = s.reg savedRegs[i.val]! := by
  have sp : current.reg 2#5 = s.reg 2#5 - 176#64 := (body.stack.trans (local_stack s r)).trans (local_base s)
  have loc : savedAddress current i.val = (s.reg 2#5 - 176#64 + 64#64) + BitVec.ofNat 64 (8 * i.val) := by
    unfold savedAddress
    rw [sp, BitVec.ofNat_add, ← BitVec.add_assoc]
  have same : current.mem.read64 (savedAddress current i.val) = (execute save s).mem.read64 (savedAddress current i.val) :=
    read64_eq_of_cells _ (fun j => frame_cells s current r body _ (saved_address_inside s current r sp i.val i.isLt j))
  rw [same, loc, (saved_effect s).2.2.1]
  exact writeWords_word s.mem _ _ _ _ i.isLt (by decide)

end Crypto.X25519.Invert.RISCV64
