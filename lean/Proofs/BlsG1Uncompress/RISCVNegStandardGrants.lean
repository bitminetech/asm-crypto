import Proofs.BlsG1Uncompress.RISCVNegStandardGeometry
import Proofs.BlsFpAdd.RISCVStandardEqual

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.Baseline (Region)
open Crypto.BlsFpAdd.RISCV64.Standard (Readable)
open Crypto.BlsFpNeg.RISCV64.Standard (entryMoves memoryWords riscvModulusOffset prefix_effect)
open Crypto.BlsFpNeg.RISCV64.Standard.Actual (EntryGrants)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)

private theorem neg_read_grant {m : Crypto.RISCV64.Memory} {r : Region} (reading : Readable r m)
    (aligned : r.base.toNat % 8 = 0) (off : Nat) (offsetAligned : off % 8 = 0) (fits : off + 8 ≤ r.bytes) :
    (Access.read (r.base + BitVec.ofNat 64 off) .double).permitted m = true := by
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, caller_region_read _ _ reading.extent reading.read off 8 fits⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem neg_write_grant {m : Crypto.RISCV64.Memory} {r : Region} (valid : r.Valid)
    (writing : ∀ p, r.Contains p → m.canWrite p 1 = true) (aligned : r.base.toNat % 8 = 0)
    (off : Nat) (offsetAligned : off % 8 = 0) (fits : off + 8 ≤ r.bytes) :
    (Access.write (r.base + BitVec.ofNat 64 off) .double).permitted m = true := by
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, caller_region_write _ _ valid writing off 8 fits⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem neg_entry_grants (s : CPU)
    (input : Readable ⟨s.reg 10#5, 48⟩ s.mem)
    (pool : Readable ⟨s.pc + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.riscvModulusOffset, 48⟩ s.mem)
    (resultValid : (Region.mk (s.reg 11#5) 48).Valid)
    (resultWrite : ∀ p, (Region.mk (s.reg 11#5) 48).Contains p → s.mem.canWrite p 1 = true)
    (inputAligned : (s.reg 10#5).toNat % 8 = 0)
    (resultAligned : (s.reg 11#5).toNat % 8 = 0)
    (poolAligned : (s.pc + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.riscvModulusOffset).toNat % 8 = 0) :
    EntryGrants s := by
  refine ⟨?_, ?_, ?_⟩
  · intro off align fits; exact neg_read_grant input inputAligned off align fits
  · intro off align fits; exact neg_read_grant pool poolAligned off align fits
  · intro off align fits; exact neg_write_grant resultValid resultWrite resultAligned off align fits

end Crypto.BlsG1Uncompress.RISCV64
