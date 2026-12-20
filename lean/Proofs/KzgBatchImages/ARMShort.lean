import Proofs.KzgBatchImages.ARMTrace

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4800000

namespace Crypto.Kzg.BatchImages.ARM64

open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.BatchResult (required)

open Arm64 Crypto.ARM64.Imported
open Crypto.Keccak256.ARM64 (decodeChunk)

def reportShort : Instr := .moveWide .W64 .MOVZ .x0 1 0

def report (s : State) := runDecoded [reportShort] s

theorem report_effect (s : State) :
    (report s).readReg64 .x0 = 1 ∧ (report s).pc = s.pc + 4#64 ∧ (report s).mem = s.mem ∧
    (report s).status = s.status := by
  simp (config := {decide := true}) [report, reportShort, runDecoded, execInstWithSvc, execMoveWide,
    State.writeReg, State.writeReg64, State.readReg64, State.advancePC, RegFile.read, RegFile.write]

open Crypto.KzgVerifyBlobKzgProofBatch.Image in
theorem blob_landing :
    byteLength (arm64Instructions.take 12) = 48 ∧
    byteLength (arm64Instructions.take 366) = 1464 ∧
    ((arm64Instructions.drop 366).take 1).mapM decodeChunk = some [reportShort] := by
  decide +kernel

theorem blob_short_path (v : VerifyBlobKzgProofBatch.Input) (s : State) (base : BitVec 64)
    (entry : s.pc = base + 48#64) (capacity_eq : v.capacity = (capacity s true).toNat)
    (n : v.blobs.size = (count s true).toNat)
    (read : s.mem.canRead (s.readReg64 .x23) 8 = true)
    (fits : BlobCount (count s true))
    (shortage : v.capacity < required v.blobs.size) :
    let t := runDecoded (guardOps true) s
    t.pc = base + 1464#64 ∧ VerifyBlobKzgProofBatch.reference v = ((report t).readReg64 .x0, none) ∧
    (report t).pc = base + 1468#64 ∧ (report t).mem = s.mem ∧ (report t).status = s.status := by
  have ref : VerifyBlobKzgProofBatch.reference v = (1, none) := BatchResult.short _ shortage
  have reject : (capacity s true).toNat < required (count s true).toNat := by
    rw [capacity_eq, n] at shortage
    exact shortage
  obtain ⟨pc,mem,ok⟩ := guard_effect s true fits read
  have landing : (runDecoded (guardOps true) s).pc = base + 1464#64 := by
    rw [pc, if_pos reject, entry, BitVec.add_assoc]
    rfl
  obtain ⟨status,stepPc,memory,health⟩ := report_effect (runDecoded (guardOps true) s)
  dsimp only
  rw [landing, status, ref, stepPc, landing, BitVec.add_assoc, memory, mem, health, ok]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms blob_landing
#print axioms blob_short_path

open Crypto.KzgVerifyCellKzgProofBatch.Image in
theorem cell_landing :
    byteLength (arm64Instructions.take 16) = 64 ∧
    byteLength (arm64Instructions.take 468) = 1872 ∧
    ((arm64Instructions.drop 468).take 1).mapM decodeChunk = some [reportShort] := by
  decide +kernel

theorem cell_short_path (v : VerifyCellKzgProofBatch.Input) (s : State) (base : BitVec 64)
    (entry : s.pc = base + 64#64) (capacity_eq : v.capacity = (VerifyCellKzgProofBatch.ARM64.capacity s).toNat)
    (n : v.commitments.size = (s.readReg64 .x26).toNat)
    (read : s.mem.canRead (s.readReg64 .x24) 8 = true)
    (fits : VerifyCellKzgProofBatch.CountFits (s.readReg64 .x26))
    (shortage : v.capacity < required v.commitments.size) :
    let t := runDecoded (VerifyCellKzgProofBatch.ARM64.guardOps) s
    t.pc = base + 1872#64 ∧ VerifyCellKzgProofBatch.reference v = ((report t).readReg64 .x0, none) ∧
    (report t).pc = base + 1876#64 ∧ (report t).mem = s.mem ∧ (report t).status = s.status := by
  have ref : VerifyCellKzgProofBatch.reference v = (1, none) := BatchResult.short _ shortage
  have reject : (VerifyCellKzgProofBatch.ARM64.capacity s).toNat < required (s.readReg64 .x26).toNat := by
    rw [capacity_eq, n] at shortage
    exact shortage
  obtain ⟨pc,mem,ok⟩ := VerifyCellKzgProofBatch.ARM64.guard_effect s fits read
  have landing : (runDecoded (VerifyCellKzgProofBatch.ARM64.guardOps) s).pc = base + 1872#64 := by
    rw [pc, if_pos reject, entry, BitVec.add_assoc]
    rfl
  obtain ⟨status,stepPc,memory,health⟩ := report_effect (runDecoded (VerifyCellKzgProofBatch.ARM64.guardOps) s)
  dsimp only
  rw [landing, status, ref, stepPc, landing, BitVec.add_assoc, memory, mem, health, ok]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms cell_landing
#print axioms cell_short_path

open Crypto.KzgRecoverCellsAndKzgProofs.Image in
theorem recovery_landing :
    byteLength (arm64Instructions.take 13) = 52 ∧
    byteLength (arm64Instructions.take 276) = 1104 ∧
    ((arm64Instructions.drop 276).take 1).mapM decodeChunk = some [reportShort] := by
  decide +kernel

theorem recovery_short_path (v : RecoverCellsAndKzgProofs.Input) (s : State) (base : BitVec 64)
    (entry : s.pc = base + 52#64) (capacity_eq : v.capacity = (capacity s false).toNat)
    (read : s.mem.canRead (s.readReg64 .x22) 8 = true)
    (shortage : v.capacity < required 0) :
    let t := runDecoded (guardOps false) s
    t.pc = base + 1104#64 ∧ RecoverCellsAndKzgProofs.reference v = ((report t).readReg64 .x0, none) ∧
    (report t).pc = base + 1108#64 ∧ (report t).mem = s.mem ∧ (report t).status = s.status := by
  have ref : RecoverCellsAndKzgProofs.reference v = (1, none) := BatchResult.short _ shortage
  have fits : BlobCount (count s false) := by simp [BlobCount, count]
  have reject : (capacity s false).toNat < required (count s false).toNat := by
    rw [capacity_eq] at shortage
    exact shortage
  obtain ⟨pc,mem,ok⟩ := guard_effect s false fits read
  have landing : (runDecoded (guardOps false) s).pc = base + 1104#64 := by
    rw [pc, if_pos reject, entry, BitVec.add_assoc]
    rfl
  obtain ⟨status,stepPc,memory,health⟩ := report_effect (runDecoded (guardOps false) s)
  dsimp only
  rw [landing, status, ref, stepPc, landing, BitVec.add_assoc, memory, mem, health, ok]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms recovery_landing
#print axioms recovery_short_path

end Crypto.Kzg.BatchImages.ARM64
