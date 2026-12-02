import Proofs.AES128CTR.X86CtrCopyLoop

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Reference (AES128Schedule CTRIncrement)
open Crypto.ChaCha20 (XorWrites atByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read savedReg)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (read8_of_cell)

def ctrBatchStart (s : Cpu) : Cpu := step ctrIndexReset (execute ctrEmptyCheck s)
def ctrStaged (s : Cpu) (mode : CTRIncrement) : Cpu := ctrStageBatch (ctrBatchStart s) mode 4
def ctrCipherBatch (s : Cpu) (mode : CTRIncrement) : Cpu := ctrEncryptBatch (ctrStaged s mode)
def ctrIterationCopy (s : Cpu) (mode : CTRIncrement) : Cpu := execute ctrCopySetup (ctrCipherBatch s mode)
def runCtrIteration (s : Cpu) (mode : CTRIncrement) : Cpu := ctrCopyChunk (ctrIterationCopy s mode)

structure CtrIterationAccess (base : Val) (s : Cpu) (mode : CTRIncrement) : Prop where
  active : s.regs.get .r13 ≠ 0#64
  modeWord : s.mem.readSize .q (ctrModeAddress s) = ctrModeWord mode
  exit : canonical (ctrXorPC base 0xd9) = true
  stage : CtrBatchTargets base
  encrypt : CtrEncryptCallAccess base (ctrStaged s mode)
  copy : CopySeparation (ctrIterationCopy s mode) (ctrCopyCount (ctrIterationCopy s mode))
  word : CtrCopyTargets base .word
  byte : CtrCopyTargets base .byte
  modeOutsideOutput : ∀ j : Fin 8, ctrChunkSize s ≤
    (ctrModeAddress s + BitVec.ofNat 64 j.val - copyTarget s).toNat

structure CtrIterationEffect (base : Val) (s staged encrypted out : Cpu) (mode : CTRIncrement) : Prop where
  cipher : encryptReadPlanes encrypted (s.regs.get .rsp) =
    batchEncryption (fun i => encryptReadPlanes staged
      (s.regs.get .rbx + BitVec.ofNat 64 (64 * i.val))) (counterRegisters s) mode
  writes : XorWrites (copySource s) (s.regs.get .rsp) (copyTarget s) (ctrChunkSize s)
    (byteView encrypted.mem) (byteView out.mem)
  source : copySource out = atByte (copySource s) (ctrChunkSize s)
  target : copyTarget out = atByte (copyTarget s) (ctrChunkSize s)
  count : out.regs.get .r13 = s.regs.get .r13 - BitVec.ofNat 64 (ctrChunkSize s)
  schedule : out.regs.get .rbx = s.regs.get .rbx
  nextCounter : counterRegisters out =
    Nat.repeat (fun c => CounterWords.advance c mode) 4 (counterRegisters s)
  stack : out.regs.get .rsp = s.regs.get .rsp
  modeWord : out.mem.readSize .q (ctrModeAddress out) = ctrModeWord mode
  cipherFrame : ∀ p, 64 ≤ (p - s.regs.get .rsp).toNat → 424 ≤ (p - (s.regs.get .rsp - 424#64)).toNat →
    encrypted.mem.read p = s.mem.read p
  live : out.ms = none
  pc : out.rip = ctrXorPC base 0x2c

abbrev CtrIterationResult (base : Val) (s : Cpu) (mode : CTRIncrement) : Prop :=
  CtrIterationEffect base s (ctrStaged s mode) (ctrCipherBatch s mode) (runCtrIteration s mode) mode

attribute [local irreducible] execute ctrStageBatch ctrEncryptBatch ctrCopyChunk

theorem ctr_batch_start_effect (base : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = ctrXorPC base 0x2c)
    (active : s.regs.get .r13 ≠ 0#64) (exit : canonical (ctrXorPC base 0xd9) = true) :
    let out := ctrBatchStart s
    out.regs = s.regs.set .rcx 0#64 ∧ out.mem = s.mem ∧ out.ms = none ∧ out.rip = ctrXorPC base 0x37 := by
  let tested := execute ctrEmptyCheck s
  obtain ⟨regs, mem, running, cursor⟩ := ctr_empty_check_effect base s live pc exit
  obtain ⟨outRegs, outMem, outLive, outPC⟩ := ctr_reset_index_effect tested running
  change let out := step ctrIndexReset tested; _
  refine ⟨outRegs.trans (congrArg (fun rs : Regs => rs.set .rcx 0#64) regs), outMem.trans mem, outLive, ?_⟩
  change (step ctrIndexReset tested).rip = _
  rw [outPC, show tested.rip = _ from cursor, if_neg active]
  exact ctr_pc_plus base 0x35 2

private theorem mode_cell_aligned (s : Cpu) (j : Fin 8) :
    64 ≤ (ctrModeAddress s + BitVec.ofNat 64 j.val - s.regs.get .rsp).toNat ∧
    424 ≤ (ctrModeAddress s + BitVec.ofNat 64 j.val - (s.regs.get .rsp - 424#64)).toNat := by
  have hi := j.isLt
  unfold ctrModeAddress
  constructor
  · rw [BitVec.add_assoc, BitVec.add_comm (s.regs.get .rsp), BitVec.add_sub_cancel, ← BitVec.ofNat_add,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 + j.val < 2 ^ 64)]
    omega
  · rw [BitVec.add_assoc, BitVec.sub_eq_add_neg (s.regs.get .rsp), Crypto.ARM64.Imported.bv_add_sub_add_left,
      BitVec.sub_eq_add_neg, BitVec.neg_neg, ← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 64 + j.val + 424 < 2 ^ 64)]
    omega

set_option maxRecDepth 8192 in
private theorem ctr_iteration_compose (base : Val) (s start staged encrypted ready out : Cpu) (mode : CTRIncrement)
    (startRegs : start.regs = s.regs.set .rcx 0#64) (startMem : start.mem = s.mem)
    (stage : CtrBatchResult base start staged mode 4) (batch : CtrEncryptResult base staged encrypted)
    (copyRegs : ready.regs = ((encrypted.regs.set .rcx (BitVec.ofNat 64 (ctrChunkSize encrypted))).set .r13
      (encrypted.regs.get .r13 - BitVec.ofNat 64 (ctrChunkSize encrypted))).set .rdx 0#64)
    (copyMem : ready.mem = encrypted.mem) (copied : CtrChunkResult base ready out)
    (modeWord : s.mem.readSize .q (ctrModeAddress s) = ctrModeWord mode)
    (modeOutside : ∀ j : Fin 8, ctrChunkSize s ≤ (ctrModeAddress s + BitVec.ofNat 64 j.val - copyTarget s).toNat) :
    CtrIterationEffect base s staged encrypted out mode := by
  have startReg (r : GPR) (keep : r ≠ .rcx) : start.regs.get r = s.regs.get r := by
    rw [startRegs, Regs.get_set_ne _ _ _ _ keep.symm]
  have stagedReg (r : GPR) (keep : ctrStageKeeps r) : staged.regs.get r = s.regs.get r :=
    (stage.registers r keep).trans (startReg r keep.2.1)
  have stageStack := stagedReg .rsp (by unfold ctrStageKeeps; decide)
  have stack : encrypted.regs.get .rsp = s.regs.get .rsp := batch.stack.trans stageStack
  have secret (i : Fin 6) : encrypted.regs.get (savedReg i) = staged.regs.get (savedReg i) := batch.registers i
  have key : encrypted.regs.get .rbx = s.regs.get .rbx :=
    (secret 0).trans (stagedReg .rbx (by unfold ctrStageKeeps; decide))
  have count : encrypted.regs.get .r13 = s.regs.get .r13 :=
    (secret 3).trans (stagedReg .r13 (by unfold ctrStageKeeps; decide))
  have source : copySource encrypted = copySource s :=
    (secret 1).trans (stagedReg .rbp (by unfold ctrStageKeeps; decide))
  have target : copyTarget encrypted = copyTarget s :=
    (secret 2).trans (stagedReg .r12 (by unfold ctrStageKeeps; decide))
  have advanced : counterRegisters encrypted = counterRegisters staged := by
    unfold counterRegisters
    rw [show encrypted.regs.get .r14 = staged.regs.get .r14 from secret 4,
      show encrypted.regs.get .r15 = staged.regs.get .r15 from secret 5]
  have startCounter : counterRegisters start = counterRegisters s := by
    unfold counterRegisters
    rw [startReg .r14 (by decide), startReg .r15 (by decide)]
  let size := BitVec.ofNat 64 (ctrChunkSize s)
  have sameSize : ctrChunkSize encrypted = ctrChunkSize s := congrArg (fun v : Val => min 64 v.toNat) count
  have setupRegs : ready.regs = ((encrypted.regs.set .rcx size).set .r13 (s.regs.get .r13 - size)).set .rdx 0#64 := by
    rw [copyRegs, count, sameSize]
  have setupReg (r : GPR) (a : r ≠ .rcx) (b : r ≠ .r13) (d : r ≠ .rdx) : ready.regs.get r = encrypted.regs.get r := by
    rw [setupRegs, Regs.get_set_ne _ _ _ _ d.symm, Regs.get_set_ne _ _ _ _ b.symm, Regs.get_set_ne _ _ _ _ a.symm]
  have sizeNat : ctrCopyCount ready = ctrChunkSize s := by
    unfold ctrCopyCount
    rw [setupRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rcx), Regs.get_set_ne _ _ _ _ (by decide : GPR.r13 ≠ .rcx), Regs.get_set_same]
    exact Nat.mod_eq_of_lt (by have := Nat.min_le_left 64 (s.regs.get .r13).toNat; change min 64 _ < _; omega)
  have readySource : copySource ready = copySource s := (setupReg .rbp (by decide) (by decide) (by decide)).trans source
  have readyTarget : copyTarget ready = copyTarget s := (setupReg .r12 (by decide) (by decide) (by decide)).trans target
  have readyStream : copyStream ready = s.regs.get .rsp := by
    unfold copyStream
    rw [setupReg .rsp (by decide) (by decide) (by decide), stack, setupRegs, Regs.get_set_same, BitVec.add_zero]
  have finish (r : GPR) (keep : ctrCopyKeeps r) (a : r ≠ .r13) : out.regs.get r = encrypted.regs.get r :=
    (copied.registers r keep).trans (setupReg r keep.2.1 a keep.2.2.2.2)
  have outStack := (finish .rsp (by unfold ctrCopyKeeps; decide) (by decide)).trans stack
  have writes := copied.writes
  rw [readySource, readyTarget, readyStream, sizeNat, show ready.mem = encrypted.mem from copyMem] at writes
  have frame (p : Val) (buffer : 64 ≤ (p - s.regs.get .rsp).toNat) (lower : 424 ≤ (p - (s.regs.get .rsp - 424#64)).toNat) :
      encrypted.mem.read p = s.mem.read p := by
    have stable : staged.mem.read p = s.mem.read p := by
      rw [← byteView_read, ← byteView_read]
      apply read8_of_cell
      rw [stage.bytes, show start.mem = s.mem from startMem, startReg .rsp (by decide)]
      exact writeWords_outside _ _ _ _ _ buffer
    rw [← stageStack] at buffer lower
    exact (batch.bytes p buffer lower).trans stable
  refine ⟨?_, writes, ?_, ?_, ?_, (finish .rbx (by unfold ctrCopyKeeps; decide) (by decide)).trans key,
      ?_, outStack, ?_, frame, copied.live, copied.pc⟩
  · have stagedWords := ctr_batch_words base start staged mode stage
    rw [startReg .rsp (by decide), startCounter] at stagedWords
    rw [← stageStack, batch.ciphertext, stagedReg .rbx (by unfold ctrStageKeeps; decide), stageStack, stagedWords]
    rfl
  · rw [copied.source, readySource, sizeNat]
  · rw [copied.target, readyTarget, sizeNat]
  · rw [copied.registers .r13 (by unfold ctrCopyKeeps; decide), setupRegs,
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .r13), Regs.get_set_same]
  · have final : counterRegisters out = counterRegisters encrypted := by
      unfold counterRegisters
      rw [finish .r14 (by unfold ctrCopyKeeps; decide) (by decide), finish .r15 (by unfold ctrCopyKeeps; decide) (by decide)]
    exact final.trans (advanced.trans (stage.nextCounter.trans (congrArg (Nat.repeat (fun c => CounterWords.advance c mode) 4) startCounter)))
  · have marker : ctrModeAddress out = ctrModeAddress s := congrArg (· + 64#64) outStack
    rw [marker, ← modeWord]
    apply Mem.readN_congr _ _ _ 8
    intro j hj
    let p := ctrModeAddress s + BitVec.ofNat 64 j
    have byte : out.mem.read p = encrypted.mem.read p := by
      rw [← byteView_read, ← byteView_read]
      exact read8_of_cell _ (writes.2 p (modeOutside ⟨j,hj⟩))
    have away := mode_cell_aligned s ⟨j,hj⟩
    exact byte.trans (frame p away.1 away.2)

private theorem staged_definition (s : Cpu) (mode : CTRIncrement) :
    ctrStaged s mode = ctrStageBatch (ctrBatchStart s) mode 4 := rfl

private theorem cipher_definition (s : Cpu) (mode : CTRIncrement) :
    ctrCipherBatch s mode = ctrEncryptBatch (ctrStaged s mode) := rfl

private theorem ready_definition (s : Cpu) (mode : CTRIncrement) :
    ctrIterationCopy s mode = execute ctrCopySetup (ctrCipherBatch s mode) := rfl

private theorem iteration_definition (s : Cpu) (mode : CTRIncrement) :
    runCtrIteration s mode = ctrCopyChunk (ctrIterationCopy s mode) := rfl

attribute [local irreducible] ctrBatchStart ctrStaged ctrCipherBatch ctrIterationCopy runCtrIteration

set_option maxRecDepth 8192 in
theorem ctr_iteration_effect (base : Val) (s : Cpu) (mode : CTRIncrement) (live : s.ms = none)
    (pc : s.rip = ctrXorPC base 0x2c) (access : CtrIterationAccess base s mode) : CtrIterationResult base s mode := by
  have initialized := ctr_batch_start_effect base s live pc access.active access.exit
  have stagedDef := staged_definition s mode
  have cipherDef := cipher_definition s mode
  have readyDef := ready_definition s mode
  have outDef := iteration_definition s mode
  have encryptAccess := access.encrypt
  have copyAccess := access.copy
  unfold CtrIterationResult
  dsimp only at initialized
  generalize ctrBatchStart s = start at initialized stagedDef
  generalize ctrStaged s mode = staged at stagedDef cipherDef encryptAccess ⊢
  generalize ctrCipherBatch s mode = encrypted at cipherDef readyDef ⊢
  generalize ctrIterationCopy s mode = ready at readyDef outDef copyAccess
  generalize runCtrIteration s mode = out at outDef ⊢
  obtain ⟨startRegs, startMem, startLive, startPC⟩ := initialized
  have zero : start.regs.get .rcx = 0#64 := by rw [startRegs, Regs.get_set_same]
  have startMode : start.mem.readSize .q (ctrModeAddress start) = ctrModeWord mode := by
    rw [startMem, ctrModeAddress, startRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rsp)]
    exact access.modeWord
  have stage : CtrBatchResult base start staged mode 4 := by
    rw [stagedDef]
    exact ctr_stage_batch_effect base start mode 4 (by decide) zero startMode startLive startPC access.stage
  have batch := ctr_encrypt_batch_effect base staged stage.live stage.pc encryptAccess
  rw [← cipherDef] at batch
  have setup := ctr_copy_setup_effect base encrypted batch.live batch.pc
  dsimp only at setup
  rw [← readyDef] at setup
  obtain ⟨copyRegs, copyMem, copyLive, copyPC⟩ := setup
  have copied := ctr_copy_chunk_effect base ready copyLive copyPC copyAccess access.word access.byte
  rw [← outDef] at copied
  exact ctr_iteration_compose base s start staged encrypted ready out mode startRegs startMem stage batch copyRegs copyMem
    copied access.modeWord access.modeOutsideOutput

theorem ctr_iteration_block_ref (base : Val) (s : Cpu) (mode : CTRIncrement) (schedule : AES128Schedule)
    (iteration : CtrIterationResult base s mode) (block : Fin 4)
    (represented : ∀ i : Fin 11, blockInPlanes (encryptReadPlanes (ctrStaged s mode)
      (s.regs.get .rbx + BitVec.ofNat 64 (64 * i.val))) block =
        EthLib.Cryptography.Aes.roundKey (Nr := 10) schedule i.val (by omega)) :
    blockInWords (encryptReadPlanes (ctrCipherBatch s mode) (s.regs.get .rsp)) block =
      EthLib.Cryptography.Aes.cipher 10 schedule
        (Nat.repeat (EthLib.Cryptography.Aes.inc mode.width) block.val (counterRegisters s).block) := by
  rw [iteration.cipher, batchEncryption_block _ schedule _ _ _ represented]

end Crypto.AES128CTR.X86_64
