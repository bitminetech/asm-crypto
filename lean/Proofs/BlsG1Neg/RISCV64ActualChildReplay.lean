import Proofs.BlsG1Neg.RISCV64ActualEpilogue
import Proofs.BlsFpNeg.RISCV64StandardGenericPath

namespace Crypto.BlsG1Neg.RISCV64Actual
open Crypto.RISCV64 (CPU Addr Access InRegion)
open Crypto.Poly1305.RISCV64 (Op DataGrants Replay CodeGrants execute fragment_replay loaded)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead)
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsG1Neg.ARM64 (coordinate coordinateRegion coordinate_valid)
open Crypto.BlsFpNeg.RISCV64.Standard.Actual (fullCode genericCode EntryGrants)

private theorem grants_core (ops : List Op) (s : CPU) :
    Crypto.AES128CTR.RISCV64.DataGrants (ops.map .core) s ↔ DataGrants ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    change (_ ∧ Crypto.AES128CTR.RISCV64.DataGrants (tail.map .core) (op.step s)) ↔
      (_ ∧ DataGrants tail (op.step s))
    rw [ih]
    rfl

theorem field_checked : Crypto.Poly1305.RISCV64.checkFragment
    Crypto.BlsFpNeg.StandardImage.riscvInstructions 0 fullCode = true := by decide +kernel

private theorem aligned_coordinate (p : Addr) (h : p.toNat % 8 = 0) :
    (coordinate p 1).toNat % 8 = 0 :=
  InRegion.aligned (width := .double) (size := 144) ⟨48, by decide, by decide, rfl⟩ h

private theorem aligned_frame {base : Addr} (c : Invocation base) : (frameBase c.cpu).toNat % 8 = 0 := by
  rw [frameBase, BitVec.sub_eq_add_neg, BitVec.toNat_add,
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod]
  have even : (c.cpu.reg 2#5).toNat % 8 = 0 := by have := c.stackAligned; omega
  rw [even]; rfl

private theorem Invocation.child_input_grants {base : Addr} (c : Invocation base) :
    ∀ off, off % 8 = 0 → off + 8 ≤ 48 →
      (Access.read ((called c.cpu).reg 10#5 + BitVec.ofNat 64 off) .double).permitted (called c.cpu).mem = true := by
  have r := c.ready
  have frameRead : c.cpu.mem.canRead (frameBase c.cpu) 48 = true := by
    simpa only [BitVec.add_zero] using caller_region_read _ _ c.frameExtent
      (fun p h => c.readable p (.inr (.inl h))) 0 48 (show 0 + 48 ≤ 160 by decide)
  intro off align fit
  have inside : InRegion (frameBase c.cpu) 48 (frameBase c.cpu + BitVec.ofNat 64 off) .double := ⟨off, fit, align, rfl⟩
  rw [r.source, r.memory, c.memory_prepared]
  apply inside.permitted_read (aligned_frame c)
  unfold writeCoordinate frameMemory
  exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _
    (writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ frameRead)))

private theorem Invocation.pool_readable {base : Addr} (c : Invocation base) : c.cpu.mem.canRead (poolRegion base).base 48 = true := by
  simpa only [BitVec.add_zero] using caller_region_read _ _ c.poolExtent
    (fun p h => c.readable p (.inr (.inr h))) 0 48 (show 0 + 48 ≤ 48 by decide)

private theorem Invocation.pool_aligned {base : Addr} (c : Invocation base) :
    (poolRegion base).base.toNat % 8 = 0 := by
  have address : (poolRegion base).base = base + 44856#64 := by
    simp [poolRegion, Crypto.BlsFpNeg.RISCV64.Standard.Actual.modulusRegion,
      Crypto.BlsFpNeg.RISCV64.Standard.Actual.entryConstantAddr,
      Crypto.BlsFpNeg.StandardImage.riscvModulusOffset, calleeBase, BitVec.add_assoc]
  rw [address, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64),
    Nat.add_mod, c.baseAligned]
  decide +kernel

private theorem Invocation.child_pool_grants {base : Addr} (c : Invocation base) :
    ∀ off, off % 8 = 0 → off + 8 ≤ 48 →
      (Access.read ((called c.cpu).pc + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.riscvModulusOffset + BitVec.ofNat 64 off) .double).permitted (called c.cpu).mem = true := by
  have r := c.ready
  have poolRead := c.pool_readable
  have poolAligned := c.pool_aligned
  intro off align fit
  have inside : InRegion (poolRegion base).base 48 ((poolRegion base).base + BitVec.ofNat 64 off) .double := ⟨off, fit, align, rfl⟩
  rw [r.pc]
  have poolEq : calleeBase base + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.riscvModulusOffset = (poolRegion base).base := rfl
  rw [poolEq, r.memory, c.memory_prepared]
  apply inside.permitted_read poolAligned
  unfold writeCoordinate frameMemory
  exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _
    (writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ poolRead)))

private theorem Invocation.child_output_grants {base : Addr} (c : Invocation base) :
    ∀ off, off % 8 = 0 → off + 8 ≤ 48 →
      (Access.write ((called c.cpu).reg 11#5 + BitVec.ofNat 64 off) .double).permitted (called c.cpu).mem = true := by
  have r := c.ready
  intro off align fit
  have inside : InRegion (coordinate (destination c.cpu) 1) 48 (coordinate (destination c.cpu) 1 + BitVec.ofNat 64 off) .double := ⟨off, fit, align, rfl⟩
  rw [r.destination, r.memory, c.memory_prepared]
  apply inside.permitted_write (aligned_coordinate _ c.outputAligned)
  simpa only [writeCoordinate, frameMemory, Crypto.HMACSHA256.ARM64.writeWords_canWrite] using c.coordinate_write 1

private theorem Invocation.child_entry_grants {base : Addr} (c : Invocation base) : EntryGrants (called c.cpu) :=
  ⟨c.child_input_grants, c.child_pool_grants, c.child_output_grants⟩

theorem Invocation.field_grants {base : Addr} (c : Invocation base) : DataGrants fullCode (called c.cpu) := by
  apply (grants_core fullCode _).mp
  exact Crypto.BlsFpNeg.RISCV64.Standard.Actual.entry_grants c.child_entry_grants

end Crypto.BlsG1Neg.RISCV64Actual
