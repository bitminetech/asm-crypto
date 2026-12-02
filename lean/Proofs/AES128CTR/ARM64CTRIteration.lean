import Proofs.AES128CTR.ARM64CTRBatch
import Proofs.AES128CTR.ARM64CTREntry
import Proofs.AES128CTR.ARM64XorChunk

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.ChaCha20 (XorWrites atByte)

def ctrBatchStart (s : Arm64.State) : Arm64.State := runDecoded [ctrExhausted, initializeBatchIndex] s

theorem ctr_batch_start_effect (s : Arm64.State) (active : s.readReg64 .x22 ≠ 0#64) :
    let out := ctrBatchStart s
    batchIndex out = 0#64 ∧ out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 8#64 ∧
      out.readReg64 .x20 = s.readReg64 .x20 ∧ out.readReg64 .x21 = s.readReg64 .x21 ∧
      out.readReg64 .x22 = s.readReg64 .x22 ∧ CopyRegisters s out := by
  have branch := exhausted_effect s
  rw [if_neg active] at branch
  have start : ctrBatchStart s = runDecoded [initializeBatchIndex] (runDecoded [ctrExhausted] s) := rfl
  rw [start, branch]
  simp (config := {decide := true}) [initializeBatchIndex, batchIndex, runDecoded,
    Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.readReg64, Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read,
    Arm64.RegFile.write, CopyRegisters, BitVec.add_assoc]

def ctrCipherBatch (s : Arm64.State) : Arm64.State := executeCtrBatch (ctrBatchStart s)
def ctrIterationCopy (s : Arm64.State) : Arm64.State := runDecoded copySetup (ctrCipherBatch s)
def runCtrIteration (s : Arm64.State) : Arm64.State := runCopyChunk (ctrIterationCopy s)

structure CtrIterationAccess (s : Arm64.State) : Prop where
  active : s.readReg64 .x22 ≠ 0#64
  stageWrite : ∀ i : Fin 8, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true
  frame : EncryptFrameAccess (batchEncryptEntry (ctrBatchStart s))
  calls : EncryptBodyAccess (encrypt4BodyEntry (batchEncryptEntry (ctrBatchStart s)))
  copy : CtrChunkAccess (ctrIterationCopy s)

attribute [local irreducible] ctrBatchStart executeEncrypt4 batchEncryptEntry runCopyChunk

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem ctr_iteration_raw_effect (s : Arm64.State) (access : CtrIterationAccess s) :
    let encrypted := ctrCipherBatch s
    let out := runCtrIteration s
    let count := min 64 (s.readReg64 .x22).toNat
    XorWrites (s.readReg64 .x20) s.sp (s.readReg64 .x21) count encrypted.mem out.mem ∧
    out.readReg64 .x20 = atByte (s.readReg64 .x20) count ∧ out.readReg64 .x21 = atByte (s.readReg64 .x21) count ∧
    out.readReg64 .x22 = s.readReg64 .x22 - BitVec.ofNat 64 count ∧
    out.readReg64 .x19 = s.readReg64 .x19 ∧ ctrMode out = ctrMode s ∧
    counterRegisters out = Nat.repeat (fun c => CounterWords.advance c (ctrMode s)) 4 (counterRegisters s) ∧
    out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc := by
  let start := ctrBatchStart s
  let encrypted := ctrCipherBatch s
  let ready := ctrIterationCopy s
  let count := min 64 (s.readReg64 .x22).toNat
  obtain ⟨zero, startMem, startSP, startLive, startPC, startSource, startTarget, startCount, startRegs⟩ :=
    ctr_batch_start_effect s access.active
  change start.sp = s.sp at startSP
  have staged (i : Fin 8) : start.mem.canWrite (start.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    change start.mem = s.mem at startMem
    rw [startMem, startSP]
    exact access.stageWrite i
  have counterSame : counterRegisters start = counterRegisters s := by
    have hi : start.readReg64 .x24 = s.readReg64 .x24 := startRegs.2.2.1
    have lo : start.readReg64 .x25 = s.readReg64 .x25 := startRegs.2.2.2
    simp only [counterRegisters, hi, lo]
  have modeSame : ctrMode start = ctrMode s := by
    have mode : start.readReg64 .x23 = s.readReg64 .x23 := startRegs.2.1
    simp only [ctrMode, mode]
  obtain ⟨_, _, link, _, _, callSP, callLive⟩ := batch_encrypt_entry_effect start zero staged
  obtain ⟨_, encryptSP, encryptLive, encryptPC, _, _⟩ :=
    encrypt4_execution_effect (batchEncryptEntry start) access.frame access.calls
  have batchSP : encrypted.sp = start.sp := encryptSP.trans callSP
  have batchLive : encrypted.status = start.status := encryptLive.trans callLive
  have batchPC : encrypted.pc = start.pc + 64#64 := encryptPC.trans link
  obtain ⟨key, src, dst, left, mode, counter⟩ := ctr_batch_registers start zero staged access.frame access.calls
  obtain ⟨chunk, remain, stream, source, target, mem, stack, live, pc, frame⟩ := copy_setup_effect encrypted
  have cipherCount : (encrypted.readReg64 .x22).toNat = (s.readReg64 .x22).toNat :=
    congrArg BitVec.toNat (left.trans startCount)
  have readyCount : copyCount ready = count := by
    change ready.readReg64 .x9 = _ at chunk
    unfold copyCount
    rw [chunk, cipherCount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := Nat.min_le_left 64 (s.readReg64 .x22).toNat; omega)]
  have readySource : copySource ready = s.readReg64 .x20 := source.trans (src.trans startSource)
  have readyTarget : copyTarget ready = s.readReg64 .x21 := target.trans (dst.trans startTarget)
  have readyStream : copyStream ready = s.sp := stream.trans (batchSP.trans startSP)
  change ready.mem = encrypted.mem at mem
  obtain ⟨bytes, outSrc, _, outDst, _, outCount, outSP, outLive, outPC, outRegs⟩ := copy_chunk_effect ready access.copy
  refine ⟨?_, ?_, ?_, ?_, outRegs.1.trans (frame.1.trans (key.trans startRegs.1)),
    ?_, ?_, outSP.trans (stack.trans (batchSP.trans startSP)), outLive.trans (live.trans (batchLive.trans startLive)), ?_⟩
  · simpa only [readySource, readyTarget, readyStream, readyCount, mem] using bytes
  · simpa only [readySource, readyCount] using outSrc
  · simpa only [readyTarget, readyCount] using outDst
  · have remaining : ready.readReg64 .x22 = s.readReg64 .x22 - BitVec.ofNat 64 count := by
      rw [show ready.readReg64 .x22 = _ from remain, cipherCount]
      change encrypted.readReg64 .x22 - _ = _
      rw [show encrypted.readReg64 .x22 = s.readReg64 .x22 from left.trans startCount]
    exact outCount.trans remaining
  · unfold ctrMode
    have retained : (runCtrIteration s).readReg64 .x23 = s.readReg64 .x23 :=
      outRegs.2.1.trans (frame.2.1.trans (mode.trans startRegs.2.1))
    rw [retained]
  · have same : counterRegisters (runCtrIteration s) = counterRegisters encrypted := by
      have high : (runCtrIteration s).readReg64 .x24 = encrypted.readReg64 .x24 :=
        outRegs.2.2.1.trans frame.2.2.1
      have low : (runCtrIteration s).readReg64 .x25 = encrypted.readReg64 .x25 :=
        outRegs.2.2.2.trans frame.2.2.2
      simp only [counterRegisters, high, low]
    rw [same]
    change counterRegisters encrypted = _ at counter
    simpa only [modeSame, counterSame] using counter
  · change (runCopyChunk ready).pc = _
    rw [outPC, show ready.pc = _ from pc, show encrypted.pc = _ from batchPC, startPC]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem ctr_iteration_effect (s : Arm64.State) (access : CtrIterationAccess s)
    (schedule : Crypto.Reference.AES128Schedule)
    (represented : ∀ (r : Fin 11) (b : Fin 4),
      blockInPlanes (encrypt4Schedule (batchEncryptEntry (ctrBatchStart s)) r) b =
        EthLib.Cryptography.Aes.roundKey (Nr := 10) schedule r.val (by omega)) :
    let encrypted := ctrCipherBatch s
    let out := runCtrIteration s
    let count := min 64 (s.readReg64 .x22).toNat
    (∀ b : Fin 4, blockInWords (planeFrom encrypted s.sp) b =
      EthLib.Cryptography.Aes.cipher 10 schedule
        (Nat.repeat (EthLib.Cryptography.Aes.inc (ctrMode s).width) b.val (counterRegisters s).block)) ∧
    XorWrites (s.readReg64 .x20) s.sp (s.readReg64 .x21) count encrypted.mem out.mem ∧
    out.readReg64 .x20 = atByte (s.readReg64 .x20) count ∧ out.readReg64 .x21 = atByte (s.readReg64 .x21) count ∧
    out.readReg64 .x22 = s.readReg64 .x22 - BitVec.ofNat 64 count ∧
    out.readReg64 .x19 = s.readReg64 .x19 ∧ ctrMode out = ctrMode s ∧
    counterRegisters out = Nat.repeat (fun c => CounterWords.advance c (ctrMode s)) 4 (counterRegisters s) ∧
    out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc := by
  let start := ctrBatchStart s
  have entered := ctr_batch_start_effect s access.active
  have startSP : start.sp = s.sp := entered.2.2.1
  have startMem : start.mem = s.mem := entered.2.1
  have staged (i : Fin 8) : start.mem.canWrite (start.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [startMem, startSP]
    exact access.stageWrite i
  have startRegs : CopyRegisters s start := entered.2.2.2.2.2.2.2.2
  have counter : counterRegisters start = counterRegisters s := by
    simp only [counterRegisters, startRegs.2.2.1, startRegs.2.2.2]
  have mode : ctrMode start = ctrMode s := by simp only [ctrMode, startRegs.2.1]
  refine ⟨?_, ctr_iteration_raw_effect s access⟩
  intro b
  have result := (ctr_batch_block_ref start entered.1 staged access.frame access.calls schedule b (fun r => represented r b)).1
  change blockInWords (planeFrom (ctrCipherBatch s) start.sp) b = _ at result
  simpa only [startSP, mode, counter] using result

end Crypto.AES128CTR.ARM64
