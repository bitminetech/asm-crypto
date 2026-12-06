import Proofs.KzgCellChallenge.ARMPrepareTrace

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (Reg State)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append writeWords_canRead writeWords_canWrite)
open Crypto.Poly1305.ARM64 (run_append local_running_before)

def pairHead := cellPair.take 3
def pairTail := cellPair.drop 3

private theorem pair_middle {s : State} (grants : CopyBlockGrants s) :
    let mid := runDecoded pairHead s
    mid.pc = s.pc + 12#64 ∧ mid.sp = s.sp ∧ mid.status = s.status := by
  have load := block_load s grants.readLow grants.readHigh
  have store := block_store (blockLoad s) (show (blockLoad s).mem.canWrite ((blockLoad s).readReg64 .x24) 8 = true from grants.writeLow)
    (show (blockLoad s).mem.canWrite ((blockLoad s).readReg64 .x24 + 8#64) 8 = true from grants.writeHigh)
  change let mid := (Arm64.execInstWithSvc Arm64.noSyscalls
      (.addSubImm .W64 .SUBS .x12 .x12 1 false)
      (Arm64.execInstWithSvc Arm64.noSyscalls (.stp .W64 .x10 .x11 (.PostIndex .x24 16))
        (Arm64.execInstWithSvc Arm64.noSyscalls (.ldp .W64 false .x10 .x11 (.PostIndex .x9 16)) s)))
    mid.pc = s.pc + 12#64 ∧ mid.sp = s.sp ∧ mid.status = s.status
  rw [load, store]
  refine ⟨?_, rfl, rfl⟩
  change s.pc + 4#64 + 4#64 + 4#64 = _
  bv_omega

set_option maxRecDepth 8192 in
theorem pair_public (s t : State)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (source : s.readReg64 .x9 = t.readReg64 .x9) (dest : s.readReg64 .x24 = t.readReg64 .x24)
    (count : s.readReg64 .x12 = t.readReg64 .x12)
    (grantsS : CopyBlockGrants s) (grantsT : CopyBlockGrants t) :
    decodedEvents cellPair s = decodedEvents cellPair t := by
  have mids := pair_middle grantsS
  have midt := pair_middle grantsT
  have head (u : State) (h : CopyBlockGrants u) :
      decodedEvents pairHead u =
        [⟨u.pc, u.pc + 4#64, u.sp, u.sp, [⟨false, u.readReg64 .x9, 8⟩, ⟨false, u.readReg64 .x9 + 8#64, 8⟩]⟩,
         ⟨u.pc + 4#64, u.pc + 8#64, u.sp, u.sp, [⟨true, u.readReg64 .x24, 8⟩, ⟨true, u.readReg64 .x24 + 8#64, 8⟩]⟩,
         ⟨u.pc + 8#64, u.pc + 12#64, u.sp, u.sp, []⟩] := by
    have load := block_load u h.readLow h.readHigh
    have store := block_store (blockLoad u)
      (show (blockLoad u).mem.canWrite ((blockLoad u).readReg64 .x24) 8 = true from h.writeLow)
      (show (blockLoad u).mem.canWrite ((blockLoad u).readReg64 .x24 + 8#64) 8 = true from h.writeHigh)
    simp only [pairHead, cellPair, List.take, decodedEvents, Crypto.ChaCha20.ARM64.execute,
      instructionObservation, load, store]
    simp [dataAccesses, Arm64.evalAddrMode, Arm64.AddrMode.baseReg, pairSize, pairStep, blockLoad, blockStore,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
      Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]
  have first : decodedEvents pairHead s = decodedEvents pairHead t := by
    rw [head s grantsS, head t grantsT, pc, sp, source, dest]
  have midPC := mids.1.trans ((congrArg (· + 12#64) pc).trans midt.1.symm)
  have midSP := mids.2.1.trans (sp.trans midt.2.1.symm)
  have lastS := copy_block_result s grantsS
  have lastT := copy_block_result t grantsT
  have finalPC : (runDecoded cellPair s).pc = (runDecoded cellPair t).pc := by
    rw [lastS.pc, lastT.pc, pc, count]
  have finalSP : (runDecoded cellPair s).sp = (runDecoded cellPair t).sp :=
    lastS.stack.trans (sp.trans lastT.stack.symm)
  have tail (u : State) : decodedEvents pairTail (runDecoded pairHead u) =
      [⟨(runDecoded pairHead u).pc, (runDecoded cellPair u).pc,
        (runDecoded pairHead u).sp, (runDecoded cellPair u).sp, []⟩] := rfl
  rw [show cellPair = pairHead ++ pairTail from rfl, decodedEvents_append, decodedEvents_append,
    first, tail, tail, midPC, midSP, finalPC, finalSP]

theorem payload_grant {s : State} {n : Nat} (within : n < 128) (count : s.readReg64 .x12 = 128#64)
    (rights : CellCopyGrants s 128) : CopyBlockGrants (copyBlocks s n) := by
  have copied := cell_copy_prefix s 128 n (by decide) (by decide) (by omega) count rights
  have lowS : (copyBlocks s n).readReg64 .x9 = s.readReg64 .x9 + BitVec.ofNat 64 (8 * (2 * n)) := by
    rw [show 8 * (2 * n) = 16 * n by omega]
    exact copied.source
  have highS : (copyBlocks s n).readReg64 .x9 + 8#64 = s.readReg64 .x9 + BitVec.ofNat 64 (8 * (2 * n + 1)) := by
    rw [copied.source, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
    congr 2 <;> omega
  have lowD : (copyBlocks s n).readReg64 .x24 = s.readReg64 .x24 + BitVec.ofNat 64 (8 * (2 * n)) := by
    rw [show 8 * (2 * n) = 16 * n by omega]
    exact copied.dest
  have highD : (copyBlocks s n).readReg64 .x24 + 8#64 = s.readReg64 .x24 + BitVec.ofNat 64 (8 * (2 * n + 1)) := by
    rw [copied.dest, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
    congr 2 <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lowS, copied.memory]
    exact writeWords_canRead _ _ _ _ _ _ (rights.reads _ (by omega))
  · rw [highS, copied.memory]
    exact writeWords_canRead _ _ _ _ _ _ (rights.reads _ (by omega))
  · rw [lowD, copied.memory, writeWords_canWrite]
    exact rights.writes _ (by omega)
  · rw [highD, copied.memory, writeWords_canWrite]
    exact rights.writes _ (by omega)

theorem payload_public (s t : State)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (source : s.readReg64 .x9 = t.readReg64 .x9)
    (dest : s.readReg64 .x24 = t.readReg64 .x24)
    (countS : s.readReg64 .x12 = 128#64) (countT : t.readReg64 .x12 = 128#64)
    (rightsS : CellCopyGrants s 128) (rightsT : CellCopyGrants t 128) (passes : Nat) (within : passes ≤ 128) :
    payloadEvents s passes = payloadEvents t passes := by
  induction passes with
  | zero => rfl
  | succ n ih =>
    have left := cell_copy_prefix s 128 n (by decide) (by decide) (by omega) countS rightsS
    have right := cell_copy_prefix t 128 n (by decide) (by decide) (by omega) countT rightsT
    have eq := pair_public (copyBlocks s n) (copyBlocks t n)
      (by rw [left.pc, right.pc, pc]) (left.stack.trans (sp.trans right.stack.symm))
      (left.source.trans ((congrArg (· + BitVec.ofNat 64 (16 * n)) source).trans right.source.symm))
      (left.dest.trans ((congrArg (· + BitVec.ofNat 64 (16 * n)) dest).trans right.dest.symm))
      (left.count.trans right.count.symm)
      (payload_grant (by omega) countS rightsS) (payload_grant (by omega) countT rightsT)
    simp only [payloadEvents, ih (by omega), eq]

end Crypto.Kzg.CellChallenge.ARM64
