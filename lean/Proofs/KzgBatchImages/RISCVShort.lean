import Proofs.KzgBatchImages.RISCVTrace

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4800000

namespace Crypto.Kzg.BatchImages.RISCV64

open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.BatchResult (required)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.BlsXmd.RISCV64 (li ins lift)
open Crypto.AES128CTR.RISCV64 (decodeChunk)

def reportShort : Op := li 10 1

def report (s : CPU) := reportShort.step s

theorem report_effect (s : CPU) :
    (report s).reg 10 = 1 ∧ (report s).pc = s.pc + 2#64 ∧ (report s).mem = s.mem := by
  simp (config := {decide := true}) [report, reportShort, li, ins, lift, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, CPU.advance, CPU.put, CPU.reg]

open Crypto.KzgVerifyBlobKzgProofBatch.Image in
theorem blob_landing :
    byteLength (riscvInstructions.take 18) = 38 ∧
    byteLength (riscvInstructions.take 414) = 1276 ∧
    ((riscvInstructions.drop 414).take 1).mapM decodeChunk = some [Crypto.AES128CTR.RISCV64.Op.core reportShort] := by
  decide +kernel

theorem blob_short_path (v : VerifyBlobKzgProofBatch.Input) (s : CPU) (base : BitVec 64)
    (entry : s.pc = base + 38#64) (capacity_eq : v.capacity = (capacity s true).toNat)
    (n : v.blobs.size = (count s true).toNat)
    (fits : BlobCount (count s true))
    (shortage : v.capacity < required v.blobs.size) :
    let t := execute (ops true) s
    t.pc = base + 1276#64 ∧ VerifyBlobKzgProofBatch.reference v = ((report t).reg 10, none) ∧
    (report t).pc = base + 1278#64 ∧ (report t).mem = s.mem := by
  have ref : VerifyBlobKzgProofBatch.reference v = (1, none) := BatchResult.short _ shortage
  have reject : (capacity s true).toNat < required (count s true).toNat := by
    rw [capacity_eq, n] at shortage
    exact shortage
  obtain ⟨pc,mem⟩ := guard_effect s true fits
  have landing : (execute (ops true) s).pc = base + 1276#64 := by
    rw [pc, if_pos reject, entry, BitVec.add_assoc]
    rfl
  obtain ⟨status,stepPc,memory⟩ := report_effect (execute (ops true) s)
  dsimp only
  rw [landing, status, ref, stepPc, landing, BitVec.add_assoc, memory, mem]
  exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms blob_landing
#print axioms blob_short_path

open Crypto.KzgVerifyCellKzgProofBatch.Image in
theorem cell_landing :
    byteLength (riscvInstructions.take 22) = 46 ∧
    byteLength (riscvInstructions.take 465) = 1366 ∧
    ((riscvInstructions.drop 465).take 1).mapM decodeChunk = some [Crypto.AES128CTR.RISCV64.Op.core reportShort] := by
  decide +kernel

theorem cell_short_path (v : VerifyCellKzgProofBatch.Input) (s : CPU) (base : BitVec 64)
    (entry : s.pc = base + 46#64) (capacity_eq : v.capacity = (VerifyCellKzgProofBatch.RISCV64.capacity s).toNat)
    (n : v.commitments.size = (s.reg 24).toNat)
    (fits : VerifyCellKzgProofBatch.CountFits (s.reg 24))
    (shortage : v.capacity < required v.commitments.size) :
    let t := execute (VerifyCellKzgProofBatch.RISCV64.guardOps) s
    t.pc = base + 1366#64 ∧ VerifyCellKzgProofBatch.reference v = ((report t).reg 10, none) ∧
    (report t).pc = base + 1368#64 ∧ (report t).mem = s.mem := by
  have ref : VerifyCellKzgProofBatch.reference v = (1, none) := BatchResult.short _ shortage
  have reject : (VerifyCellKzgProofBatch.RISCV64.capacity s).toNat < required (s.reg 24).toNat := by
    rw [capacity_eq, n] at shortage
    exact shortage
  have eq := VerifyCellKzgProofBatch.RISCV64.guard_effect s fits
  have pc : (execute (VerifyCellKzgProofBatch.RISCV64.guardOps) s).pc = s.pc + (if (VerifyCellKzgProofBatch.RISCV64.capacity s).toNat < required (s.reg 24).toNat then 1320#64 else 16#64) := by
    rw [eq]
    rfl
  have mem : (execute (VerifyCellKzgProofBatch.RISCV64.guardOps) s).mem = s.mem := by rw [eq]; rfl
  have landing : (execute (VerifyCellKzgProofBatch.RISCV64.guardOps) s).pc = base + 1366#64 := by
    rw [pc, if_pos reject, entry, BitVec.add_assoc]
    rfl
  obtain ⟨status,stepPc,memory⟩ := report_effect (execute (VerifyCellKzgProofBatch.RISCV64.guardOps) s)
  dsimp only
  rw [landing, status, ref, stepPc, landing, BitVec.add_assoc, memory, mem]
  exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms cell_landing
#print axioms cell_short_path

open Crypto.KzgRecoverCellsAndKzgProofs.Image in
theorem recovery_landing :
    byteLength (riscvInstructions.take 20) = 40 ∧
    byteLength (riscvInstructions.take 374) = 1134 ∧
    ((riscvInstructions.drop 374).take 1).mapM decodeChunk = some [Crypto.AES128CTR.RISCV64.Op.core reportShort] := by
  decide +kernel

theorem recovery_short_path (v : RecoverCellsAndKzgProofs.Input) (s : CPU) (base : BitVec 64)
    (entry : s.pc = base + 40#64) (capacity_eq : v.capacity = (capacity s false).toNat)
    (shortage : v.capacity < required 0) :
    let t := execute (ops false) s
    t.pc = base + 1134#64 ∧ RecoverCellsAndKzgProofs.reference v = ((report t).reg 10, none) ∧
    (report t).pc = base + 1136#64 ∧ (report t).mem = s.mem := by
  have ref : RecoverCellsAndKzgProofs.reference v = (1, none) := BatchResult.short _ shortage
  have fits : BlobCount (count s false) := by simp [BlobCount, count]
  have reject : (capacity s false).toNat < required (count s false).toNat := by
    rw [capacity_eq] at shortage
    exact shortage
  obtain ⟨pc,mem⟩ := guard_effect s false fits
  have landing : (execute (ops false) s).pc = base + 1134#64 := by
    rw [pc, if_pos reject, entry, BitVec.add_assoc]
    rfl
  obtain ⟨status,stepPc,memory⟩ := report_effect (execute (ops false) s)
  dsimp only
  rw [landing, status, ref, stepPc, landing, BitVec.add_assoc, memory, mem]
  exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms recovery_landing
#print axioms recovery_short_path

end Crypto.Kzg.BatchImages.RISCV64
