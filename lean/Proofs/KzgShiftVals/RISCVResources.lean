import Proofs.KzgShiftVals.RISCVCalls

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.Kzg.FrMul.RISCV64 (CallGrants Footprints savedStack poolAddress stackRegion resultRegion leftRegion rightRegion constantRegion)
open Crypto.Kzg.ShiftVals.ARM64 (MemoryChange)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid stackRegion_aligned)

structure ReadWindow (s : CPU) (r : Region) : Prop where
  valid : r.Valid
  alignment : r.base.toNat % 8 = 0
  allowed : ∀ p, r.Contains p → s.mem.canRead p 1 = true

structure WriteWindow (s : CPU) (r : Region) : Prop where
  valid : r.Valid
  alignment : r.base.toNat % 8 = 0
  allowed : ∀ p, r.Contains p → s.mem.canWrite p 1 = true

def childArea (s : CPU) : Region := ⟨(stackArea s).base, 80⟩

private theorem child_slice (s : CPU) : regionSlice (stackArea s) 0 80 = childArea s := by
  simp [regionSlice, childArea]

theorem child_member {base : Addr} (c : Invocation base) (p : Addr) (h : (childArea c.cpu).Contains p) :
    (stackArea c.cpu).Contains p := by
  rw [← child_slice] at h
  exact regionSlice_inside _ _ _ (stack_valid c) (by change 80 ≤ 256; decide) p h

theorem child_valid {base : Addr} (c : Invocation base) : (childArea c.cpu).Valid := by
  rw [← child_slice]
  exact regionSlice_valid _ _ _ (stack_valid c) (by change 80 ≤ 256; decide)

theorem child_aligned {base : Addr} (c : Invocation base) : (childArea c.cpu).base.toNat % 8 = 0 := by
  have h := stackRegion_aligned _ 256 c.stackAlign (by decide) c.stackRoom
  change (childArea c.cpu).base.toNat % 16 = 0 at h
  omega

theorem child_at {base : Addr} (c : Invocation base) (s : CPU) (sp : s.reg 2#5 = (localPower c.cpu).base) :
    stackRegion s = childArea c.cpu := by
  change (⟨s.reg 2#5 - 80#64, 80⟩ : Region) = childArea c.cpu
  rw [sp]
  change (⟨c.cpu.reg 2#5 - 176#64 - 80#64, 80⟩ : Region) = ⟨c.cpu.reg 2#5 - 256#64, 80⟩
  rw [BitVec.sub_sub]
  rfl

theorem child_rights {base : Addr} (c : Invocation base) {s : CPU}
    (memory : MemoryChange c.cpu.mem s.mem (scope base c.cpu c.n).exclusive)
    (sp : s.reg 2#5 = (localPower c.cpu).base) :
    ReadWindow s (stackRegion s) ∧ WriteWindow s (stackRegion s) := by
  rw [child_at c s sp]
  exact ⟨⟨child_valid c, child_aligned c, fun p h => memory.readings p 1 (c.stackRead p (child_member c p h))⟩,
    ⟨child_valid c, child_aligned c, fun p h => (memory.writings p 1).trans (c.stackWrite p (child_member c p h))⟩⟩

theorem temporary_slice (s : CPU) :
    regionSlice (stackArea s) 112 32 = temporaryArea s :=
  Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)

theorem temporary_valid {base : Addr} (c : Invocation base) : (temporaryArea c.cpu).Valid := by
  rw [← temporary_slice]
  exact regionSlice_valid _ _ _ (stack_valid c) (by change 112 + 32 ≤ 256; decide)

theorem temporary_inside {base : Addr} (c : Invocation base) (p : Addr)
    (inside : (temporaryArea c.cpu).Contains p) : (stackArea c.cpu).Contains p := by
  rw [← temporary_slice] at inside
  exact regionSlice_inside _ _ _ (stack_valid c) (by change 112 + 32 ≤ 256; decide) p inside

theorem child_temporary_apart {base : Addr} (c : Invocation base) :
    (childArea c.cpu).Disjoint (temporaryArea c.cpu) := by
  rw [← child_slice, ← temporary_slice]
  exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ (stack_valid c) (by decide)
    (by change 112 + 32 ≤ 256; decide)

theorem power_temporary_apart {base : Addr} (c : Invocation base) :
    (localPower c.cpu).Disjoint (temporaryArea c.cpu) := by
  rw [← power_slice, ← temporary_slice]
  exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ (stack_valid c) (by decide)
    (by change 112 + 32 ≤ 256; decide)

theorem temporary_address (s : CPU) : (localPower s).base + 32#64 = (temporaryArea s).base := by
  change s.reg 2#5 - 176#64 + 32#64 = s.reg 2#5 - 144#64
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem temporary_windows {base : Addr} (c : Invocation base) {s : CPU}
    (memory : MemoryChange c.cpu.mem s.mem (scope base c.cpu c.n).exclusive) :
    ReadWindow s (temporaryArea c.cpu) ∧ WriteWindow s (temporaryArea c.cpu) := by
  have aligned : (temporaryArea c.cpu).base.toNat % 8 = 0 := by
    have zero := Crypto.HMACSHA256.stackRegion_aligned (c.cpu.reg 2#5) 144 c.stackAlign (by decide)
      (Nat.le_trans (by decide : 144 ≤ 256) c.stackRoom)
    change (c.cpu.reg 2#5 - 144#64).toNat % 8 = 0
    change (c.cpu.reg 2#5 - 144#64).toNat % 16 = 0 at zero
    omega
  exact ⟨⟨temporary_valid c, aligned, fun p h => memory.readings p 1 (c.stackRead p (temporary_inside c p h))⟩,
    ⟨temporary_valid c, aligned, fun p h => (memory.writings p 1).trans
      (c.stackWrite p (temporary_inside c p h))⟩⟩

theorem product_grants (s : CPU)
    (left : ReadWindow s (leftRegion s)) (right : ReadWindow s (rightRegion s))
    (table : ReadWindow s (constantRegion s)) (out : WriteWindow s (resultRegion s))
    (stack : ReadWindow s (stackRegion s)) (write : WriteWindow s (stackRegion s)) :
    CallGrants s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact read_window s _ left.valid left.alignment left.allowed
  · exact read_window s _ right.valid right.alignment right.allowed
  · exact read_window s _ table.valid table.alignment table.allowed
  · exact write_window s _ out.valid out.alignment out.allowed
  · intro off multiple fits
    exact read_window s _ stack.valid stack.alignment stack.allowed off multiple (by change _ ≤ 80; omega)
  · intro off multiple fits
    exact write_window s _ write.valid write.alignment write.allowed off multiple (by change _ ≤ 80; omega)

end Crypto.Kzg.ShiftVals.RISCV64
