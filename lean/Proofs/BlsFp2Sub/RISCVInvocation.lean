import Proofs.BlsFp2Sub.RISCVSchedule
import Proofs.HMACSHA256.RISCV64SailCall

namespace Crypto.BlsFp2Sub.RISCV64

open Crypto.Baseline
open Crypto.BlsFp2Add (Coefficients)
open Crypto.RISCV64 (CPU Addr Access Reg BorrowAgreement MemorySchedule memoryEvent)
open Crypto.AES128CTR.RISCV64 (observations_length)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions OwnedTiming PlacedSailTransfer frameSlot)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord writeWords)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsFp2Add.ARM64 (lowOutside original_words words_from_read)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_read caller_region_write)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.RISCV64.SailPort

def codeRegion (s : CPU) (image : Image) : Region :=
  ⟨image.addr s, byteLength image.bytes + 2⟩

def scopeAt (s : CPU) : BorrowScope where
  shared p := (∃ image, (codeRegion s image).Contains p) ∨
    ((left s).Contains p ∨ (right s).Contains p ∨ (constants s).Contains p) ∧
      ¬(destination s).Contains p ∧ ¬(stack s).Contains p
  exclusive p := (destination s).Contains p ∨ (stack s).Contains p

def Aligned (r : Region) (n : Nat) : Prop := r.base.toNat % n = 0

def Readable (r : Region) (m : Crypto.RISCV64.Memory) : Prop :=
  ∀ p, r.Contains p → m.canRead p 1 = true

def Writable (r : Region) (m : Crypto.RISCV64.Memory) : Prop :=
  ∀ p, r.Contains p → m.canWrite p 1 = true

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  boundary : Boundary cpu
  placed : Placed cpu cpu
  codeExtent : ∀ r, (codeRegion cpu r).Valid
  separateResult : ∀ r, (destination cpu).Disjoint (codeRegion cpu r)
  separateStack : ∀ r, (stack cpu).Disjoint (codeRegion cpu r)
  leftAligned : Aligned (left cpu) 8
  rightAligned : Aligned (right cpu) 8
  tableAligned : Aligned (constants cpu) 8
  resultAligned : Aligned (destination cpu) 8
  stackAligned : Aligned (stack cpu) 16
  readableLeft : Readable (left cpu) cpu.mem
  readableRight : Readable (right cpu) cpu.mem
  readableTable : Readable (constants cpu) cpu.mem
  readableStack : Readable (stack cpu) cpu.mem
  writableResult : Writable (destination cpu) cpu.mem
  writableStack : Writable (stack cpu) cpu.mem
  permissions : ScopedPermissions (scopeAt cpu) cpu.mem

structure Invocation.Environment {base : Addr} (call : Invocation base) where
  schedule : MemorySchedule (scopeAt call.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scopeAt call.cpu) (event tick state)

theorem Invocation.held {base : Addr} (c : Invocation base) : HoldsImage c.cpu (scopeAt c.cpu) := by
  constructor
  intro image i hi
  exact .inl (.inl ⟨image, caller_region_contains_offset _ (c.codeExtent image) _ hi⟩)

private theorem read_grant {m : Crypto.RISCV64.Memory} {r : Region} (valid : r.Valid)
    (reading : Readable r m) (aligned : Aligned r 8) : ReadWindow r m := by
  intro off offsetAligned fits
  simp only [Access.permitted, Crypto.RISCV64.Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, caller_region_read _ _ valid reading off 8 fits⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold Aligned at aligned
  omega

private theorem write_grant {m : Crypto.RISCV64.Memory} {r : Region} (valid : r.Valid)
    (writing : Writable r m) (aligned : Aligned r 8) : WriteWindow r m := by
  intro off offsetAligned fits
  simp only [Access.permitted, Crypto.RISCV64.Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, caller_region_write _ _ valid writing off 8 fits⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold Aligned at aligned
  omega

theorem Invocation.access {base : Addr} (c : Invocation base) : Permissions c.cpu c.cpu := by
  have aligned := c.stackAligned
  have stack8 : Aligned (stack c.cpu) 8 := by
    unfold Aligned at aligned ⊢
    omega
  exact ⟨read_grant c.boundary.leftValid c.readableLeft c.leftAligned,
    read_grant c.boundary.rightValid c.readableRight c.rightAligned,
    read_grant c.boundary.tableValid c.readableTable c.tableAligned,
    write_grant c.boundary.dstValid c.writableResult c.resultAligned,
    read_grant c.boundary.stackValid c.readableStack stack8,
    write_grant c.boundary.stackValid c.writableStack stack8⟩

def expected (s : CPU) : Nat × Nat :=
  reference (readCoefficients s.mem (left s).base).bytes (readCoefficients s.mem (right s).base).bytes

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  fieldValue : (readCoefficients out.mem (destination c.cpu).base).values = expected c.cpu
  returns : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  frame : ∀ p, (scopeAt c.cpu).protected p → ¬(destination c.cpu).Contains p → ¬(Crypto.BlsFp2Sub.RISCV64.stack c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

end Crypto.BlsFp2Sub.RISCV64
