import Proofs.BlsClearCofactor.RISCVPsiResources

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsClearCofactor.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsClearCofactorImage
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)

open Crypto.RISCV64 (MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.Linked (Loaded Replay Scheduled)
open Crypto.Keccak256 (byteLength)

variable {scope : BorrowScope} {p : Addr} {P : Addr → Prop}
  {env : MemorySchedule P} {tick : Nat} {m m' : Machine}
  {s t : CPU} {e f : Trace} {base : Addr}

variable {entry u v a b : CPU} {ctx : Ambient scope} {last : Machine}

open Crypto.BlsG2Double (pointRegion readPoint decode)
open Crypto.BlsG2Mul (Holds Canonical)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)
open Crypto.BlsG2Mul.Standard.RISCV64 (Suffix)

open Crypto.RISCV64 (InRegion)
open Crypto.BlsG2Add.RISCV64 (ReadWindow WriteWindow)
variable {c : Resources base} {k : Callee} {i : Slot} {r : Region}

theorem read_window (valid : r.Valid) (aligned : r.base.toNat % 8 = 0)
    (grants : ∀ p, r.Contains p → s.mem.canRead p 1 = true) : ReadWindow r s.mem := by
  intro off alg fit
  have inside : InRegion r.base r.bytes (r.base + BitVec.ofNat 64 off) .double := ⟨off,fit,alg,rfl⟩
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true,beq_iff_eq]
  exact ⟨inside.aligned aligned,caller_region_read _ _ valid grants off 8 fit⟩

theorem write_window (valid : r.Valid) (aligned : r.base.toNat % 8 = 0)
    (grants : ∀ p, r.Contains p → s.mem.canWrite p 1 = true) : WriteWindow r s.mem := by
  intro off alg fit
  have inside : InRegion r.base r.bytes (r.base + BitVec.ofNat 64 off) .double := ⟨off,fit,alg,rfl⟩
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true,beq_iff_eq]
  exact ⟨inside.aligned aligned,caller_region_write _ _ valid grants off 8 fit⟩

theorem Nested.child_alignment (h : Nested c s k) : (child s k).base.toNat % 8 = 0 := by
  have a := h.aligned
  have b := h.available
  have d : usage k % 8 = 0 := by cases k <;> decide
  have f : usage k < 2^64 := by have := within k;omega
  change (s.reg 2 - BitVec.ofNat 64 (usage k)).toNat % 8 = 0
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt f]
  omega

theorem Nested.stackRead (h : Nested c s k) : ReadWindow (child s k) s.mem :=
  read_window (s := s) h.valid h.child_alignment h.readStack

theorem Nested.stackWrite (h : Nested c s k) : WriteWindow (child s k) s.mem :=
  write_window (s := s) h.valid h.child_alignment h.writeStack

theorem Nested.slotRead (h : Nested c s k) (i : Slot) : ReadWindow (slot c.cpu i) s.mem :=
  read_window (s := s) (r := slot c.cpu i) (c.layout.valid i) (c.layout.aligned i) (h.readSlot i)

theorem Nested.slotWrite (h : Nested c s k) (x : i ≠ .input) : WriteWindow (slot c.cpu i) s.mem :=
  write_window (s := s) (r := slot c.cpu i) (c.layout.valid i) (c.layout.aligned i) (h.writeSlot x)

theorem Nested.poolRead (h : Nested c s k) (valid : r.Valid) (align : r.base.toNat % 8 = 0)
    (a : ∀ p, r.Contains p → cofactorPools (target c.cpu.pc k) s p k) :
    ReadWindow r s.mem :=
  read_window (s := s) valid align (fun p x => h.readPool p (a p x))

#print axioms Nested.stackRead
end Crypto.BlsClearCofactor.RISCV64
