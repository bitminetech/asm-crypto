import Proofs.Secp256k1Verify.RISCVScope

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.Baseline (BorrowScope Authority CallAccess)
open Crypto.RISCV64 (CPU MemorySchedule BorrowAgreement memoryEvent)
open Crypto.HMACSHA256.RISCV64
open PointAdd.RISCV64 (fieldCode fieldImage)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 26000
set_option maxHeartbeats 3800000
open Crypto.Baseline (KeepsBorrowed Region)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
attribute [local irreducible] expected tested framed

structure Published (base : BitVec 64) (s t : CPU) : Prop where
  status : t.reg 10 = Verify.status (expected s)
  pc : t.pc = s.reg 1
  stack : t.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  unchanged : expected s = none → ∀ i : Fin 8,
    t.mem.cells (s.reg 13 + BitVec.ofNat 64 i.val) =
      s.mem.cells (s.reg 13 + BitVec.ofNat 64 i.val)
  result : ∀ b, expected s = some b → t.mem.read64 (s.reg 13) = Sign.bit64 b
  platform : PreservesPointers s t
  frame : ∀ p, (borrowScope base s).protected p → ¬ (borrowScope base s).exclusive p →
    t.mem.cells p = s.mem.cells p
  stackValid : (privateStack s).Valid
  stackLimit : (privateStack s).bytes = stackBytes
  capacity : (resultBuffer s).Valid ∧ (resultBuffer s).bytes = 8
  failure : Verify.status (expected s) ≠ 0 → ∀ i : Fin 8,
    t.mem.cells (s.reg 13 + BitVec.ofNat 64 i.val) =
      s.mem.cells (s.reg 13 + BitVec.ofNat 64 i.val)

variable {base } {s t u : CPU}

theorem Invocation.publish_result (c : Invocation base s) (cert : VerifyResult s t)
    (platform : PreservesPointers s t)
    (agreement : BorrowAgreement (borrowScope base s).protected t u) :
    Published base s u := by
  have reg (r : BitVec 5) : u.reg r = t.reg r := by simp only [CPU.reg,agreement.registers]
  have cell (p) (hit : (borrowScope base s).protected p) :
      u.mem.cells p = t.mem.cells p := by
    exact (agreement.memory p hit).symm
  obtain ⟨v,cert,same⟩ := cert
  have valid : (resultBuffer s).Valid := c.outputArea.valid
  have inside (i : Nat) (hi : i < 8) : (borrowScope base s).protected (s.reg 13 + BitVec.ofNat 64 i) :=
    .inr (.inr (caller_region_contains_offset _ valid i hi))
  have keep (p) (away : ¬ stackFootprint s p) : v.mem.cells p = s.mem.cells p := by
    rw [same p (fun hit => away (.inr hit))]
    exact framed_outside c.initial p (fun hit => away (.inl hit))
  have unchanged (bad : expected s = none) (i : Fin 8) :
      u.mem.cells (s.reg 13 + BitVec.ofNat 64 i.val) = s.mem.cells (s.reg 13 + BitVec.ofNat 64 i.val) := by
    have hit := caller_region_contains_offset _ valid i.val i.isLt
    rw [cell _ (inside i.val i.isLt),cert.memory,bad,answer]
    exact keep _ (fun h => h.elim (fun y => c.outFrame _ ⟨y,hit⟩) (fun y => c.outWork _ ⟨y,hit⟩))
  refine ⟨(reg _).trans cert.status,agreement.pc.symm.trans cert.pc,
    (reg _).trans cert.stack,fun i => (reg _).trans (cert.saved i),
    unchanged,?_,fun i h => (reg _).trans (platform i h),?_,
    c.stack_extent.1,c.stack_extent.2,⟨valid,rfl⟩,?_⟩
  · intro b h
    have read : u.mem.read64 (s.reg 13) = t.mem.read64 (s.reg 13) :=
      Crypto.HMACSHA256.ARM64.read64_eq_of_cells _ (fun i => cell _ (inside i.val i.isLt))
    rw [read,cert.memory,h,answer_read]
  · intro p hp off
    have away : 8 ≤ (p - s.reg 13).toNat := caller_outside_delta _ valid p (fun hit => off (.inr hit))
    rw [cell p hp,cert.memory,answer_away _ _ _ _ away]
    exact keep p (fun hit => off (.inl ((c.stack_bound.2.2 p).mp hit)))
  · intro nonzero
    apply unchanged
    cases h : expected s <;> simp [h,Verify.status] at nonzero ⊢

end Crypto.Secp256k1.Verify.RISCV64
