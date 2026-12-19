import Proofs.Secp256k1Sign.RISCVScope

namespace Crypto.Secp256k1.Sign.RISCV64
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
  status : t.reg 10 = BitVec.ofNat 64 (expected s).status
  pc : t.pc = s.reg 1
  stack : t.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  unchanged : (expected s).output = none → ∀ i : Fin 64,
    t.mem.cells (s.reg 12 + BitVec.ofNat 64 i.val) =
      s.mem.cells (s.reg 12 + BitVec.ofNat 64 i.val)
  length : ∀ b, (expected s).output = some b → b.size = 64
  byte : ∀ b, (expected s).output = some b → ∀ i : Fin b.size,
    t.mem.read8 (s.reg 12 + BitVec.ofNat 64 i.val) = (b[i.val]).toBitVec
  platform : PreservesPointers s t
  frame : ∀ p, (borrowScope base s).protected p → ¬ (borrowScope base s).exclusive p →
    t.mem.cells p = s.mem.cells p
  stackValid : (privateStack s).Valid
  stackLimit : (privateStack s).bytes = stackBytes
  capacity : (resultBuffer s).Valid ∧ (resultBuffer s).bytes = 64
  failure : (expected s).status ≠ 0 → ∀ i : Fin 64,
    t.mem.cells (s.reg 12 + BitVec.ofNat 64 i.val) =
      s.mem.cells (s.reg 12 + BitVec.ofNat 64 i.val)

variable {base } {s t u : CPU}

theorem Invocation.publish_result (c : Invocation base s) (cert : SignResult s t)
    (platform : PreservesPointers s t)
    (agreement : BorrowAgreement (borrowScope base s).protected t u) :
    Published base s u := by
  have reg (r : BitVec 5) : u.reg r = t.reg r := by simp only [CPU.reg,agreement.registers]
  have cell (p) (hit : (borrowScope base s).protected p) :
      u.mem.cells p = t.mem.cells p := by
    exact (agreement.memory p hit).symm
  have valid : (resultBuffer s).Valid := c.area.valid
  have inside (i : Nat) (hi : i < 64) : (borrowScope base s).protected (s.reg 12 + BitVec.ofNat 64 i) :=
    .inr (.inr (caller_region_contains_offset _ valid i hi))
  have unchanged := fun bad (i : Fin 64) => (cell _ (inside i.val i.isLt)).trans (cert.unchanged bad i)
  refine ⟨(reg _).trans cert.status,agreement.pc.symm.trans cert.pc,
    (reg _).trans cert.stack,fun i => (reg _).trans (cert.saved i),
    unchanged,cert.length,?_,fun i h => (reg _).trans (platform i h),?_,
    c.stack_extent.1,c.stack_extent.2,⟨valid,rfl⟩,?_⟩
  · intro bytes h i
    have fit : i.val < 64 := by rw [← cert.length bytes h]; exact i.isLt
    exact (read8_of_cell _ (cell _ (inside i.val fit))).trans (cert.byte bytes h i)
  · intro p hp off
    exact (cell p hp).trans (cert.outside _ (fun hit => off (.inl ((c.stack_bound.2.2 p).mp hit)))
      (caller_outside_delta _ valid p (fun hit => off (.inr hit))))
  · intro nonzero
    apply unchanged
    cases h : expected s <;> simp [h,Result.status,Result.output] at nonzero ⊢

end Crypto.Secp256k1.Sign.RISCV64
