import Proofs.BlsFpAdd.RISCVStandardEqual
import Proofs.BlsG1Uncompress.RISCVAddStandardSetup

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.BlsFpAdd.RISCV64.Standard
open Crypto.BlsFpAdd (addResidues)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.Baseline (Region)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.AES128CTR.RISCV64 (observations runDecoded)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_read caller_region_write)

structure StandardAddActual (base : Addr) (s : CPU) where
  pc : s.pc = base
  code : Crypto.P256.ModAdd.RISCV64.Linked.Loaded Crypto.BlsFpAdd.StandardImage.riscvInstructions base s.mem
  baseAligned : base.toNat % 2 = 0
  executable : s.mem.canExec base (Crypto.Keccak256.byteLength Crypto.BlsFpAdd.StandardImage.riscvInstructions + 2) = true
  left : Readable (leftRegion s) s.mem
  right : Readable (rightRegion s) s.mem
  modulus : Readable (modulusRegion base) s.mem
  resultValid : (resultRegion s).Valid
  resultWrite : ∀ p, (resultRegion s).Contains p → s.mem.canWrite p 1 = true
  leftAligned : (s.reg 10#5).toNat % 8 = 0
  rightAligned : (s.reg 11#5).toNat % 8 = 0
  resultAligned : (s.reg 12#5).toNat % 8 = 0
  modulusAligned : (entryConstantAddr base).toNat % 8 = 0
  constants : readLimbs s.mem (entryConstantAddr base) = modulusWords
  leftBound : (readLimbs s.mem (s.reg 10#5)).value < Crypto.BlsFpNeg.modulus
  rightBound : (readLimbs s.mem (s.reg 11#5)).value < Crypto.BlsFpNeg.modulus

private theorem add_read_grant {m : Crypto.RISCV64.Memory} {r : Region} (reading : Readable r m)
    (aligned : r.base.toNat % 8 = 0) (off : Nat) (offsetAligned : off % 8 = 0) (fits : off + 8 ≤ r.bytes) :
    (Access.read (r.base + BitVec.ofNat 64 off) .double).permitted m = true := by
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, caller_region_read _ _ reading.extent reading.read off 8 fits⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem add_write_grant {m : Crypto.RISCV64.Memory} {r : Region} (valid : r.Valid)
    (writing : ∀ p, r.Contains p → m.canWrite p 1 = true) (aligned : r.base.toNat % 8 = 0)
    (off : Nat) (offsetAligned : off % 8 = 0) (fits : off + 8 ≤ r.bytes) :
    (Access.write (r.base + BitVec.ofNat 64 off) .double).permitted m = true := by
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, caller_region_write _ _ valid writing off 8 fits⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

attribute [local irreducible] runDecoded fullCode readLimbs addResidues Crypto.BlsFpNeg.ARM64.writeWords
theorem standard_add_replay {base : Addr} {s : CPU} (h : StandardAddActual base s) :
    Crypto.P256.ModAdd.RISCV64.Linked.Replay Crypto.BlsFpAdd.StandardImage.riscvInstructions base s
      (observations fullCode s) (runDecoded fullCode s) ∧
    (runDecoded fullCode s).mem = Crypto.BlsFpNeg.ARM64.writeWords s.mem (s.reg 12#5)
      (addResidues (readLimbs s.mem (s.reg 10#5)) (readLimbs s.mem (s.reg 11#5))) ∧
    (runDecoded fullCode s).pc = s.reg 1#5 &&& 18446744073709551614#64 ∧
    (runDecoded fullCode s).reg 2#5 = s.reg 2#5 ∧ (runDecoded fullCode s).reg 10#5 = 0#64 := by
  have executable : s.mem.canExec base (Crypto.Keccak256.byteLength Crypto.BlsFpAdd.StandardImage.riscvInstructions) = true :=
    (allPerm_true_iff _ _ _ _).mpr (fun i hi => (allPerm_true_iff _ _ _ _).mp h.executable i (by omega))
  have entry : CodeGrants Crypto.BlsFpAdd.StandardImage.riscvInstructions base s := ⟨h.baseAligned, executable⟩
  have grants : EntryGrants s := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro off aligned fits; exact add_read_grant h.left h.leftAligned off aligned fits
    · intro off aligned fits; exact add_read_grant h.right h.rightAligned off aligned fits
    · intro off aligned fits
      rw [h.pc]
      exact add_read_grant h.modulus h.modulusAligned off aligned fits
    · intro off aligned fits; exact add_write_grant h.resultValid h.resultWrite h.resultAligned off aligned fits
  have machine := Crypto.P256.ModAdd.RISCV64.Linked.fragment_replay (bytes := Crypto.BlsFpAdd.StandardImage.riscvInstructions)
    (ops := fullCode) checked_image (by simpa using h.pc) h.code entry (entry_grants grants)
  have constants : readLimbs s.mem (s.pc + BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.riscvModulusOffset) = modulusWords := by
    rw [h.pc]; exact h.constants
  have same : Crypto.P256.ModAdd.RISCV64.execute fullCode s = runDecoded fullCode s := by
    unfold Crypto.P256.ModAdd.RISCV64.execute runDecoded
    rfl
  rw [same] at machine
  exact ⟨machine, entry_serial s constants h.leftBound h.rightBound⟩


def standardAddClobbers : List Crypto.RISCV64.Reg := [5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31]

theorem standard_add_saved (s : CPU) (r : Crypto.RISCV64.Reg) (kept : r ∉ standardAddClobbers) :
    (runDecoded fullCode s).reg r = s.reg r := by
  have checked : fullCode.all (fun op => op.registerTarget.all standardAddClobbers.contains) = true := by decide +kernel
  apply Crypto.AES128CTR.RISCV64.run_keeps_register
  intro op member bad
  have included := List.all_eq_true.mp checked op member
  rw [bad, Option.all_some] at included
  exact kept (List.contains_iff_mem.mp included)

theorem standard_add_paired {base : Addr} {s t : CPU}
    (hs : StandardAddActual base s) (ht : StandardAddActual base t) (shared : EntryPublic s t) :
    ∃ events,
      events.length ≤ 5000 ∧ Crypto.P256.ModAdd.RISCV64.Linked.Replay Crypto.BlsFpAdd.StandardImage.riscvInstructions base s events (runDecoded fullCode s) ∧
      Crypto.P256.ModAdd.RISCV64.Linked.Replay Crypto.BlsFpAdd.StandardImage.riscvInstructions base t events (runDecoded fullCode t) ∧
      (runDecoded fullCode s).mem = Crypto.BlsFpNeg.ARM64.writeWords s.mem (s.reg 12#5)
        (addResidues (readLimbs s.mem (s.reg 10#5)) (readLimbs s.mem (s.reg 11#5))) ∧
      (runDecoded fullCode t).mem = Crypto.BlsFpNeg.ARM64.writeWords t.mem (t.reg 12#5)
        (addResidues (readLimbs t.mem (t.reg 10#5)) (readLimbs t.mem (t.reg 11#5))) ∧
      (runDecoded fullCode s).pc = s.reg 1#5 &&& 18446744073709551614#64 ∧
      (runDecoded fullCode t).pc = t.reg 1#5 &&& 18446744073709551614#64 ∧
      (runDecoded fullCode s).reg 2#5 = s.reg 2#5 ∧ (runDecoded fullCode t).reg 2#5 = t.reg 2#5 ∧
      (runDecoded fullCode s).reg 10#5 = 0#64 ∧ (runDecoded fullCode t).reg 10#5 = 0#64 := by
  obtain ⟨left, ls, lp, lsp, lstatus⟩ := standard_add_replay hs
  obtain ⟨right, rs, rp, rsp, rstatus⟩ := standard_add_replay ht
  rw [← entry_public shared] at right
  exact ⟨_, (by rw [Crypto.AES128CTR.RISCV64.observations_length]; decide +kernel), left, right, ls, rs, lp, rp, lsp, rsp, lstatus, rstatus⟩

end Crypto.BlsG1Uncompress.RISCV64
