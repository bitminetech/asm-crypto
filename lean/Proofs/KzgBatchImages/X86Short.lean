import Proofs.KzgBatchImages.X86Trace

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4800000

namespace Crypto.Kzg.BatchImages.X86_64

open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.BatchResult (required)

open X86
open Crypto.ChaCha20.X86_64 (execute)

def reportShort : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩

def report (s : Cpu) := step reportShort s

theorem report_effect (s : Cpu) (live : s.ms = none) :
    (report s).regs.get .rax = 1 ∧ (report s).rip = s.rip + 5#64 ∧ (report s).mem = s.mem ∧
    (report s).ms = none := by
  rw [report, reportShort, step_mov_reg_imm .d .rax _ (show Live s from live)]
  exact ⟨rfl,rfl,rfl,live⟩

open Crypto.KzgVerifyBlobKzgProofBatch.Image in
theorem blob_landing :
    byteLength (x86Instructions.take 11) = 27 ∧
    byteLength (x86Instructions.take 557) = 2288 ∧
    ((x86Instructions.drop 557).take 1).mapM decodeChunk = some [reportShort] ∧
    byteLength (x86ADXInstructions.take 11) = 27 ∧
    byteLength (x86ADXInstructions.take 557) = 2288 ∧
    ((x86ADXInstructions.drop 557).take 1).mapM decodeChunk = some [reportShort] := by
  decide +kernel

theorem blob_short_path (v : VerifyBlobKzgProofBatch.Input) (s : Cpu) (base : BitVec 64)
    (entry : s.rip = base + 27#64) (capacity_eq : v.capacity = (capacity s true).toNat)
    (n : v.blobs.size = (count s true).toNat)
    (live : s.ms = none) (target : canonical (base + 2288#64) = true)
    (fits : BlobCount (count s true))
    (shortage : v.capacity < required v.blobs.size) :
    let t := execute (guardOps true) s
    t.rip = base + 2288#64 ∧ VerifyBlobKzgProofBatch.reference v = ((report t).regs.get .rax, none) ∧
    (report t).rip = base + 2293#64 ∧ (report t).mem = s.mem ∧ (report t).ms = none := by
  have ref : VerifyBlobKzgProofBatch.reference v = (1, none) := BatchResult.short _ shortage
  have reject : (capacity s true).toNat < required (count s true).toNat := by
    rw [capacity_eq, n] at shortage
    exact shortage
  have dst : canonical (s.rip + 2261#64) = true := by rw [entry, BitVec.add_assoc]; exact target
  obtain ⟨pc,mem,ok⟩ := guard_effect s true live fits dst
  have landing : (execute (guardOps true) s).rip = base + 2288#64 := by
    rw [pc, if_pos reject, entry, BitVec.add_assoc]
    rfl
  obtain ⟨status,stepPc,memory,health⟩ := report_effect (execute (guardOps true) s) ok
  dsimp only
  rw [landing, status, ref, stepPc, landing, BitVec.add_assoc, memory, mem, health]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms blob_landing
#print axioms blob_short_path

open Crypto.KzgVerifyCellKzgProofBatch.Image in
theorem cell_landing :
    byteLength (x86Instructions.take 15) = 44 ∧
    byteLength (x86Instructions.take 468) = 2345 ∧
    ((x86Instructions.drop 468).take 1).mapM decodeChunk = some [reportShort] ∧
    byteLength (x86ADXInstructions.take 15) = 44 ∧
    byteLength (x86ADXInstructions.take 468) = 2345 ∧
    ((x86ADXInstructions.drop 468).take 1).mapM decodeChunk = some [reportShort] := by
  decide +kernel

theorem cell_short_path (v : VerifyCellKzgProofBatch.Input) (s : Cpu) (base : BitVec 64)
    (entry : s.rip = base + 44#64) (capacity_eq : v.capacity = (VerifyCellKzgProofBatch.X86_64.capacity s).toNat)
    (n : v.commitments.size = (s.regs.get .rax).toNat)
    (live : s.ms = none) (target : canonical (base + 2345#64) = true)
    (fits : VerifyCellKzgProofBatch.CountFits (s.regs.get .rax))
    (shortage : v.capacity < required v.commitments.size) :
    let t := execute (VerifyCellKzgProofBatch.X86_64.guardOps) s
    t.rip = base + 2345#64 ∧ VerifyCellKzgProofBatch.reference v = ((report t).regs.get .rax, none) ∧
    (report t).rip = base + 2350#64 ∧ (report t).mem = s.mem ∧ (report t).ms = none := by
  have ref : VerifyCellKzgProofBatch.reference v = (1, none) := BatchResult.short _ shortage
  have reject : (VerifyCellKzgProofBatch.X86_64.capacity s).toNat < required (s.regs.get .rax).toNat := by
    rw [capacity_eq, n] at shortage
    exact shortage
  have dst : canonical (s.rip + 2301#64) = true := by rw [entry, BitVec.add_assoc]; exact target
  obtain ⟨pc,mem,ok⟩ := VerifyCellKzgProofBatch.X86_64.guard_effect s live fits dst
  have landing : (execute (VerifyCellKzgProofBatch.X86_64.guardOps) s).rip = base + 2345#64 := by
    rw [pc, if_pos reject, entry, BitVec.add_assoc]
    rfl
  obtain ⟨status,stepPc,memory,health⟩ := report_effect (execute (VerifyCellKzgProofBatch.X86_64.guardOps) s) ok
  dsimp only
  rw [landing, status, ref, stepPc, landing, BitVec.add_assoc, memory, mem, health]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms cell_landing
#print axioms cell_short_path

open Crypto.KzgRecoverCellsAndKzgProofs.Image in
theorem recovery_landing :
    byteLength (x86Instructions.take 13) = 32 ∧
    byteLength (x86Instructions.take 285) = 1354 ∧
    ((x86Instructions.drop 285).take 1).mapM decodeChunk = some [reportShort] ∧
    byteLength (x86ADXInstructions.take 13) = 32 ∧
    byteLength (x86ADXInstructions.take 285) = 1354 ∧
    ((x86ADXInstructions.drop 285).take 1).mapM decodeChunk = some [reportShort] := by
  decide +kernel

theorem recovery_short_path (v : RecoverCellsAndKzgProofs.Input) (s : Cpu) (base : BitVec 64)
    (entry : s.rip = base + 32#64) (capacity_eq : v.capacity = (capacity s false).toNat)
    (live : s.ms = none) (target : canonical (base + 1354#64) = true)
    (shortage : v.capacity < required 0) :
    let t := execute (guardOps false) s
    t.rip = base + 1354#64 ∧ RecoverCellsAndKzgProofs.reference v = ((report t).regs.get .rax, none) ∧
    (report t).rip = base + 1359#64 ∧ (report t).mem = s.mem ∧ (report t).ms = none := by
  have ref : RecoverCellsAndKzgProofs.reference v = (1, none) := BatchResult.short _ shortage
  have fits : BlobCount (count s false) := by simp [BlobCount, count]
  have reject : (capacity s false).toNat < required (count s false).toNat := by
    rw [capacity_eq] at shortage
    exact shortage
  have dst : canonical (s.rip + 1322#64) = true := by rw [entry, BitVec.add_assoc]; exact target
  obtain ⟨pc,mem,ok⟩ := guard_effect s false live fits dst
  have landing : (execute (guardOps false) s).rip = base + 1354#64 := by
    rw [pc, if_pos reject, entry, BitVec.add_assoc]
    rfl
  obtain ⟨status,stepPc,memory,health⟩ := report_effect (execute (guardOps false) s) ok
  dsimp only
  rw [landing, status, ref, stepPc, landing, BitVec.add_assoc, memory, mem, health]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms recovery_landing
#print axioms recovery_short_path

end Crypto.Kzg.BatchImages.X86_64
