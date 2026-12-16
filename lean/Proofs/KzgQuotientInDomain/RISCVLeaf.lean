import Proofs.KzgFrAdd.RISCVEqual
import Proofs.KzgFrSub.RISCVEqual

namespace Crypto.Kzg.FrAdd.RISCV64.Quotient
open Crypto.Baseline Crypto.P256.ModAdd
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs wordAt)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_read caller_region_write allPerm_true_iff)
open Crypto.AES128CTR.RISCV64 (Op observations observations_length run_keeps_register)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions PlacedSailTransfer OwnedTiming within_scope aligned_link)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64 (CPU Addr Reg Access MemorySchedule BorrowAgreement memoryEvent Width)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp6Mul.RISCV64
  (restrictMem restricted_read8 restricted_read64 restricted_read restricted_write restricted_exec restricted_scope)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
set_option maxRecDepth 15000
set_option maxHeartbeats 2400000

private theorem read_grant {m : Crypto.RISCV64.Memory} {r : Region} (reading : Readable r m)
    (aligned : r.base.toNat % 8 = 0) (off : Nat) (offsetAligned : off % 8 = 0) (fits : off + 8 ≤ r.bytes) :
    (Access.read (r.base + BitVec.ofNat 64 off) .double).permitted m = true := by
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, caller_region_read _ _ reading.extent reading.read off 8 fits⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem write_grant {m : Crypto.RISCV64.Memory} {r : Region} (valid : r.Valid)
    (writing : ∀ p, r.Contains p → m.canWrite p 1 = true) (aligned : r.base.toNat % 8 = 0)
    (off : Nat) (offsetAligned : off % 8 = 0) (fits : off + 8 ≤ r.bytes) :
    (Access.write (r.base + BitVec.ofNat 64 off) .double).permitted m = true := by
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, caller_region_write _ _ valid writing off 8 fits⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

def clobbers : List Reg := [6, 7, 10, 13, 14, 15, 16, 28, 29, 30]

theorem preserves_registers (s : CPU) (r : Reg) (kept : r ∉ clobbers) : (Crypto.P256.ModAdd.RISCV64.execute code s).reg r = s.reg r := by
  have checked : code.all (fun op => op.registerTarget.all clobbers.contains) = true := by decide +kernel
  apply run_keeps_register
  intro op member bad
  have included := List.all_eq_true.mp checked op member
  rw [bad, Option.all_some] at included
  exact kept (List.contains_iff_mem.mp included)

theorem access {base : Addr} (c : Invocation base) :
    CodeGrants riscvInstructions base c.cpu ∧ Crypto.AES128CTR.RISCV64.DataGrants code c.cpu := by
  have exec : c.cpu.mem.canExec base (byteLength riscvInstructions) = true :=
    (allPerm_true_iff _ _ _ _).mpr (fun i hi => (allPerm_true_iff _ _ _ _).mp c.executable i (by omega))
  have entry : CodeGrants riscvInstructions base c.cpu := ⟨c.baseAligned, exec⟩
  have grants : CallGrants c.cpu := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro off aligned fits; exact read_grant c.left c.leftAligned off aligned fits
    · intro off aligned fits; exact read_grant c.right c.rightAligned off aligned fits
    · intro off aligned fits
      rw [c.pc]
      exact read_grant c.modulus c.modulusAligned off aligned fits
    · intro off aligned fits; exact write_grant c.resultValid c.writable c.resultAligned off aligned fits

  exact ⟨entry,call_grants grants⟩

end Crypto.Kzg.FrAdd.RISCV64.Quotient

namespace Crypto.Kzg.FrSub.RISCV64.Quotient
open Crypto.Baseline Crypto.P256.ModAdd
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs wordAt)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_read caller_region_write allPerm_true_iff)
open Crypto.AES128CTR.RISCV64 (Op observations observations_length run_keeps_register)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions PlacedSailTransfer OwnedTiming within_scope aligned_link)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64 (CPU Addr Reg Access MemorySchedule BorrowAgreement memoryEvent Width)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp6Mul.RISCV64
  (restrictMem restricted_read8 restricted_read64 restricted_read restricted_write restricted_exec restricted_scope)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
set_option maxRecDepth 15000
set_option maxHeartbeats 2400000

private theorem read_grant {m : Crypto.RISCV64.Memory} {r : Region} (reading : Readable r m)
    (aligned : r.base.toNat % 8 = 0) (off : Nat) (offsetAligned : off % 8 = 0) (fits : off + 8 ≤ r.bytes) :
    (Access.read (r.base + BitVec.ofNat 64 off) .double).permitted m = true := by
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, caller_region_read _ _ reading.extent reading.read off 8 fits⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem write_grant {m : Crypto.RISCV64.Memory} {r : Region} (valid : r.Valid)
    (writing : ∀ p, r.Contains p → m.canWrite p 1 = true) (aligned : r.base.toNat % 8 = 0)
    (off : Nat) (offsetAligned : off % 8 = 0) (fits : off + 8 ≤ r.bytes) :
    (Access.write (r.base + BitVec.ofNat 64 off) .double).permitted m = true := by
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, caller_region_write _ _ valid writing off 8 fits⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

def clobbers : List Reg := [6, 7, 10, 11, 13, 14, 15, 16, 28, 29, 30]

theorem preserves_registers (s : CPU) (r : Reg) (kept : r ∉ clobbers) : (Crypto.P256.ModAdd.RISCV64.execute code s).reg r = s.reg r := by
  have checked : code.all (fun op => op.registerTarget.all clobbers.contains) = true := by decide +kernel
  apply run_keeps_register
  intro op member bad
  have included := List.all_eq_true.mp checked op member
  rw [bad, Option.all_some] at included
  exact kept (List.contains_iff_mem.mp included)

theorem access {base : Addr} (c : Invocation base) :
    CodeGrants riscvInstructions base c.cpu ∧ Crypto.AES128CTR.RISCV64.DataGrants code c.cpu := by
  have exec : c.cpu.mem.canExec base (byteLength riscvInstructions) = true :=
    (allPerm_true_iff _ _ _ _).mpr (fun i hi => (allPerm_true_iff _ _ _ _).mp c.executable i (by omega))
  have entry : CodeGrants riscvInstructions base c.cpu := ⟨c.baseAligned, exec⟩
  have grants : CallGrants c.cpu := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro off aligned fits; exact read_grant c.left c.leftAligned off aligned fits
    · intro off aligned fits; exact read_grant c.right c.rightAligned off aligned fits
    · intro off aligned fits
      rw [c.pc]
      exact read_grant c.modulus c.modulusAligned off aligned fits
    · intro off aligned fits; exact write_grant c.resultValid c.writable c.resultAligned off aligned fits

  exact ⟨entry,call_grants grants⟩

end Crypto.Kzg.FrSub.RISCV64.Quotient
