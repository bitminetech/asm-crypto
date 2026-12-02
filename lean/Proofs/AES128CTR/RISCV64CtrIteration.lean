import Proofs.AES128CTR.RISCV64CtrCopyLoop

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Reference (AES128Schedule)
open Crypto.ChaCha20 (XorWrites atByte)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

def ctrBatchStart (s : CPU) : CPU := ctrIndexReset.step (ctrEmptyCheck.step s)
def ctrStaged (s : CPU) : CPU := ctrStageBatch (ctrBatchStart s) 4
def ctrCipherBatch (s : CPU) : CPU := ctrEncryptBatch (ctrStaged s)
def ctrIterationCopy (s : CPU) : CPU := ctrCopySetup (ctrCipherBatch s)
def runCtrIteration (s : CPU) : CPU := ctrCopyChunk (ctrIterationCopy s)

structure CtrIterationAccess (s : CPU) : Prop where
  active : s.reg 20#5 ≠ 0#64
  encrypt : Encrypt4Access (ctrEncryptEntry (ctrStaged s))
  copy : CopySeparation (ctrIterationCopy s) (ctrCopyCount (ctrIterationCopy s))

structure CtrIterationEffect (base : BitVec 64) (s staged encrypted out : CPU) : Prop where
  cipher : readPlanesAt encrypted (s.reg 2#5) = batchEncryption
    (fun i => readPlanesAt staged (s.reg 9#5 + BitVec.ofNat 64 (64 * i.val))) (counterRegisters s) (ctrMode s)
  writes : XorWrites (copySource s) (s.reg 2#5) (copyTarget s) (ctrChunkSize s) encrypted.mem out.mem
  source : copySource out = atByte (copySource s) (ctrChunkSize s)
  target : copyTarget out = atByte (copyTarget s) (ctrChunkSize s)
  count : out.reg 20#5 = s.reg 20#5 - BitVec.ofNat 64 (ctrChunkSize s)
  schedule : out.reg 9#5 = s.reg 9#5
  nextCounter : counterRegisters out = Nat.repeat (fun c => CounterWords.advance c (ctrMode s)) 4 (counterRegisters s)
  stack : out.reg 2#5 = s.reg 2#5
  mode : ctrMode out = ctrMode s
  cipherFrame : ∀ p, 64 ≤ (p - s.reg 2#5).toNat → 432 ≤ (p - (s.reg 2#5 - 432#64)).toNat →
    encrypted.mem.cells p = s.mem.cells p
  pc : out.pc = ctrXorPC base 0xba

abbrev CtrIterationResult (base : BitVec 64) (s : CPU) : Prop :=
  CtrIterationEffect base s (ctrStaged s) (ctrCipherBatch s) (runCtrIteration s)

private theorem reg_with_pc (s : CPU) (pc : BitVec 64) (r : Reg) : ({s with pc := pc}).reg r = s.reg r := rfl

set_option maxRecDepth 8192 in
theorem ctr_batch_start_effect (base : BitVec 64) (s : CPU) (pc : s.pc = ctrXorPC base 0xba) (active : s.reg 20#5 ≠ 0#64) :
    let out := ctrBatchStart s
    out.reg 24#5 = 0#64 ∧ out.mem = s.mem ∧ out.pc = ctrXorPC base 0xc0 ∧
    (∀ r : Reg, r ≠ 24#5 → out.reg r = s.reg r) := by
  have guard := ctr_empty_check_effect base s pc
  rw [if_neg active] at guard
  unfold ctrBatchStart
  rw [guard, ctr_index_reset_effect]
  have addr : ctrXorPC base 0xbe + 2#64 = ctrXorPC base 0xc0 := ctr_pc_plus base 0xbe 2
  refine ⟨?_, rfl, addr, ?_⟩
  · simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  · intro r keep
    by_cases z : r = 0#5
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero s).symm
    · simp [Crypto.RISCV64.reg_put, z, keep, reg_with_pc]

structure CopySetupResult (base : BitVec 64) (s out : CPU) : Prop where
  chunk : out.reg 6#5 = BitVec.ofNat 64 (ctrChunkSize s)
  remaining : out.reg 20#5 = s.reg 20#5 - BitVec.ofNat 64 (ctrChunkSize s)
  stream : out.reg 7#5 = s.reg 2#5
  memory : out.mem = s.mem
  pc : out.pc = ctrXorPC base 0x18a
  preserves : ∀ r : Reg, r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 20#5 → out.reg r = s.reg r

private theorem copy_setup_result (base : BitVec 64) (s : CPU) (pc : s.pc = ctrXorPC base 0x178) :
    CopySetupResult base s (ctrCopySetup s) := by
  obtain ⟨count, remaining, key, mem, cursor, keeps⟩ := ctr_copy_setup_effect base s pc
  exact ⟨count, remaining, key, mem, cursor, keeps⟩

set_option maxRecDepth 8192 in
private theorem ctr_iteration_compose (base : BitVec 64) (s start staged encrypted ready out : CPU)
    (startMem : start.mem = s.mem) (startReg : ∀ r : Reg, r ≠ 24#5 → start.reg r = s.reg r)
    (stage : CtrBatchResult base start staged 4) (batch : CtrEncryptResult base staged encrypted)
    (setup : CopySetupResult base encrypted ready) (copied : CtrChunkResult base ready out) :
    CtrIterationEffect base s staged encrypted out := by
  have stagedReg (r : Reg) (keeps : ctrStageKeeps r) : staged.reg r = s.reg r :=
    (stage.registers r keeps).trans (startReg r keeps.2.2.2.2.2.1)
  have stageStack := stagedReg 2#5 (by unfold ctrStageKeeps; decide)
  have stack : encrypted.reg 2#5 = s.reg 2#5 := batch.stack.trans stageStack
  have saved (i : Fin 13) (kept : 2 ≤ i.val) : encrypted.reg (frameSlot i.val).register = staged.reg (frameSlot i.val).register :=
    batch.saved i kept
  have key : encrypted.reg 9#5 = s.reg 9#5 := (saved 2 (by decide)).trans (stagedReg 9#5 (by unfold ctrStageKeeps; decide))
  have count : encrypted.reg 20#5 = s.reg 20#5 := (saved 5 (by decide)).trans (stagedReg 20#5 (by unfold ctrStageKeeps; decide))
  have source : copySource encrypted = copySource s := (saved 3 (by decide)).trans (stagedReg 18#5 (by unfold ctrStageKeeps; decide))
  have target : copyTarget encrypted = copyTarget s := (saved 4 (by decide)).trans (stagedReg 19#5 (by unfold ctrStageKeeps; decide))
  have mode : encrypted.reg 21#5 = s.reg 21#5 := (saved 6 (by decide)).trans (stagedReg 21#5 (by unfold ctrStageKeeps; decide))
  have advanced : counterRegisters encrypted = counterRegisters staged := by
    unfold counterRegisters
    rw [show encrypted.reg 22#5 = staged.reg 22#5 from saved 7 (by decide),
      show encrypted.reg 23#5 = staged.reg 23#5 from saved 8 (by decide)]
  have startCounter : counterRegisters start = counterRegisters s := by
    unfold counterRegisters
    rw [startReg 22#5 (by decide), startReg 23#5 (by decide)]
  have startMode : ctrMode start = ctrMode s := by unfold ctrMode; rw [startReg 21#5 (by decide)]
  have size : ctrChunkSize encrypted = ctrChunkSize s := congrArg (fun w : BitVec 64 => min 64 w.toNat) count
  have readyCount : ctrCopyCount ready = ctrChunkSize s := by
    rw [ctrCopyCount, setup.chunk, size, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by unfold ctrChunkSize; have := Nat.min_le_left 64 (s.reg 20#5).toNat; omega)
  have readySource : copySource ready = copySource s := (setup.preserves 18#5 (by decide) (by decide) (by decide) (by decide)).trans source
  have readyTarget : copyTarget ready = copyTarget s := (setup.preserves 19#5 (by decide) (by decide) (by decide) (by decide)).trans target
  have readyStream : copyStream ready = s.reg 2#5 := setup.stream.trans stack
  have writes := copied.writes
  rw [readySource, readyTarget, readyStream, readyCount, setup.memory] at writes
  have structural (r : Reg) (keep : ctrCopyKeeps r) (a : r ≠ 5#5) (b : r ≠ 6#5) (c : r ≠ 7#5) (d : r ≠ 20#5) :
      out.reg r = encrypted.reg r := (copied.registers r keep).trans (setup.preserves r a b c d)
  have outStack := (structural 2#5 (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)).trans stack
  refine ⟨?_, writes, ?_, ?_, ?_, ?_, ?_, outStack, ?_, ?_, copied.pc⟩
  · have words := ctr_batch_words base start staged stage
    rw [startReg 2#5 (by decide), startCounter, startMode] at words
    rw [← stageStack, batch.ciphertext, stagedReg 9#5 (by unfold ctrStageKeeps; decide), stageStack, words]
    rfl
  · rw [copied.source, readySource, readyCount]
  · rw [copied.target, readyTarget, readyCount]
  · rw [copied.registers 20#5 (by unfold ctrCopyKeeps; decide), setup.remaining, size, count]
  · exact (structural 9#5 (by unfold ctrCopyKeeps; decide) (by decide) (by decide) (by decide) (by decide)).trans key
  · have final : counterRegisters out = counterRegisters encrypted := by
      unfold counterRegisters
      rw [structural 22#5 (by unfold ctrCopyKeeps; decide) (by decide) (by decide) (by decide) (by decide),
        structural 23#5 (by unfold ctrCopyKeeps; decide) (by decide) (by decide) (by decide) (by decide)]
    rw [final, advanced, stage.nextCounter, startCounter, startMode]
  · unfold ctrMode
    rw [structural 21#5 (by unfold ctrCopyKeeps; decide) (by decide) (by decide) (by decide) (by decide), mode]
  · intro p buffer lower
    have stable : staged.mem.cells p = s.mem.cells p := by
      rw [stage.bytes, startMem, startReg 2#5 (by decide)]
      exact writeWords_outside _ _ _ _ _ buffer
    rw [← stageStack] at buffer lower
    exact (batch.bytes p buffer lower).trans stable

attribute [local irreducible] ctrStageBatch ctrEncryptBatch ctrCopySetup ctrCopyChunk

set_option maxRecDepth 8192 in
theorem ctr_iteration_effect (base : BitVec 64) (s : CPU) (pc : s.pc = ctrXorPC base 0xba)
    (aligned : base.toNat % 2 = 0) (access : CtrIterationAccess s) : CtrIterationResult base s := by
  let start := ctrBatchStart s
  let staged := ctrStaged s
  let encrypted := ctrCipherBatch s
  let ready := ctrIterationCopy s
  obtain ⟨zero, memory, entry, regs⟩ := ctr_batch_start_effect base s pc access.active
  have batch : CtrBatchResult base start staged 4 := ctr_stage_batch_effect base start 4 (by decide) zero entry
  have cipher : CtrEncryptResult base staged encrypted := ctr_encrypt_batch_effect base staged batch.pc aligned access.encrypt
  have setup : CopySetupResult base encrypted ready := copy_setup_result base encrypted cipher.pc
  have copied := ctr_copy_chunk_effect base ready setup.pc access.copy
  exact ctr_iteration_compose base s start staged encrypted ready _ memory regs batch cipher setup copied

theorem ctr_iteration_block_ref (base : BitVec 64) (s : CPU) (schedule : AES128Schedule)
    (iteration : CtrIterationResult base s) (block : Fin 4)
    (represented : ∀ i : Fin 11, blockInPlanes (readPlanesAt (ctrStaged s)
      (s.reg 9#5 + BitVec.ofNat 64 (64 * i.val))) block = EthLib.Cryptography.Aes.roundKey (Nr := 10) schedule i.val (by omega)) :
    blockInWords (readPlanesAt (ctrCipherBatch s) (s.reg 2#5)) block = EthLib.Cryptography.Aes.cipher 10 schedule
      (Nat.repeat (EthLib.Cryptography.Aes.inc (ctrMode s).width) block.val (counterRegisters s).block) := by
  rw [iteration.cipher, batchEncryption_block _ schedule _ _ _ represented]

end Crypto.AES128CTR.RISCV64
