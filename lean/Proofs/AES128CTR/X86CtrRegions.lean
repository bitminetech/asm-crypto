import Proofs.AES128CTR.X86CtrXorReplay
import Proofs.AES128CTR.X86CalleeRegions

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.Reference (CTRIncrement AES128Schedule)
open Crypto.ChaCha20 (atByte atByte_add)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (savedReg byteView byteView_read)
open Crypto.Poly1305.X86_64 (Readable Writable callerStack)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def ctrStackAllocation (s : Cpu) : Region := ⟨ctrXorStack s - 424#64, 552⟩
def ctrCounterRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 16⟩
def ctrScheduleRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 704⟩
def ctrSourceRegion (s : Cpu) : Region := ⟨s.regs.get .rdx, (s.regs.get .r8).toNat⟩
def ctrTargetRegion (s : Cpu) : Region := ⟨s.regs.get .rcx, (s.regs.get .r8).toNat⟩

structure CtrXorRegions (a : Authority) (s : Cpu) : Prop where
  stackValid : (ctrStackAllocation s).Valid
  stackRead : ∀ p, (ctrStackAllocation s).Contains p → Readable a p
  stackWrite : ∀ p, (ctrStackAllocation s).Contains p → Writable a p
  counterValid : (ctrCounterRegion s).Valid
  counterRead : ∀ p, (ctrCounterRegion s).Contains p → Readable a p
  scheduleValid : (ctrScheduleRegion s).Valid
  scheduleRead : ∀ p, (ctrScheduleRegion s).Contains p → Readable a p
  sourceValid : (ctrSourceRegion s).Valid
  sourceRead : ∀ p, (ctrSourceRegion s).Contains p → Readable a p
  targetValid : (ctrTargetRegion s).Valid
  targetWrite : ∀ p, (ctrTargetRegion s).Contains p → Writable a p

theorem ctr_stage_result (base : Val) (s : Cpu) (mode : CTRIncrement) (live : s.ms = none)
    (pc : s.rip = ctrXorPC base 0x2c) (active : s.regs.get .r13 ≠ 0#64)
    (modeWord : s.mem.readSize .q (ctrModeAddress s) = ctrModeWord mode)
    (exit : canonical (ctrXorPC base 0xd9) = true) (targets : CtrBatchTargets base) :
    let staged := ctrStaged s mode
    (∀ r, ctrStageKeeps r → staged.regs.get r = s.regs.get r) ∧ staged.ms = none ∧ staged.rip = ctrXorPC base 0x77 ∧
      (∀ p, 64 ≤ (p - s.regs.get .rsp).toNat → staged.mem.read p = s.mem.read p) := by
  let started := ctrBatchStart s
  obtain ⟨regs, mem, running, cursor⟩ := ctr_batch_start_effect base s live pc active exit
  have zero : started.regs.get .rcx = 0#64 := by rw [show started.regs = _ from regs, Regs.get_set_same]
  have marker : started.mem.readSize .q (ctrModeAddress started) = ctrModeWord mode := by
    rw [show started.mem = _ from mem, ctrModeAddress, show started.regs = _ from regs,
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rsp)]
    exact modeWord
  have effect : CtrBatchResult base started (ctrStaged s mode) mode 4 :=
    ctr_stage_batch_effect base started mode 4 (by decide) zero marker running cursor targets
  refine ⟨?_, effect.live, by rw [effect.pc, if_pos rfl], ?_⟩
  · intro r keeps
    rw [effect.registers r keeps, show started.regs = _ from regs, Regs.get_set_ne _ _ _ _ keeps.2.1.symm]
  · intro p away
    have sp : started.regs.get .rsp = s.regs.get .rsp := by
      rw [show started.regs = _ from regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rsp)]
    have safe : 8 * (2 * 4) ≤ (p - started.regs.get .rsp).toNat := by rw [sp]; exact away
    rw [← byteView_read (ctrStaged s mode).mem, effect.bytes]
    exact (Crypto.ARM64.Imported.read8_of_cell _
      (Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ (2 * 4) p safe)).trans
      (congrArg (fun m : Mem => m.read p) mem)

private theorem ctr_stage_regs (base : Val) (s : Cpu) (mode : CTRIncrement) (live : s.ms = none)
    (pc : s.rip = ctrXorPC base 0x2c) (access : CtrIterationAccess base s mode) :
    let staged := ctrStaged s mode
    (∀ r, ctrStageKeeps r → staged.regs.get r = s.regs.get r) ∧ staged.ms = none ∧ staged.rip = ctrXorPC base 0x77 := by
  obtain ⟨regs, active, cursor, _⟩ :=
    ctr_stage_result base s mode live pc access.active access.modeWord access.exit access.stage
  exact ⟨regs, active, cursor⟩

private theorem ctr_copy_execution (s : Cpu) (mode : CTRIncrement) :
    execute ctrCopySetup (ctrCipherBatch s mode) = ctrIterationCopy s mode := rfl

private theorem ctr_cipher_execution (s : Cpu) (mode : CTRIncrement) :
    ctrEncryptBatch (ctrStaged s mode) = ctrCipherBatch s mode := rfl

attribute [local irreducible] ctrStaged ctrCipherBatch ctrIterationCopy

set_option maxRecDepth 8192 in
private theorem ctr_cipher_inputs (base : Val) (s : Cpu) (mode : CTRIncrement) (live : s.ms = none)
    (pc : s.rip = ctrXorPC base 0x2c) (access : CtrIterationAccess base s mode) :
    let out := ctrEncryptEntry (ctrStaged s mode)
    out.regs.get .rsp = s.regs.get .rsp - 8#64 ∧ out.regs.get .rsi = s.regs.get .rsp ∧
      out.regs.get .rdi = s.regs.get .rbx := by
  let staged := ctrStaged s mode
  obtain ⟨kept, active, cursor⟩ := ctr_stage_regs base s mode live pc access
  have call := ctr_encrypt_entry_effect base staged active cursor access.encrypt.target
  rw [call]
  simp (config := {decide := true}) only [Regs.get_set_same, Regs.get_set_ne]
  rw [kept .rsp (by unfold ctrStageKeeps; decide), kept .rbx (by unfold ctrStageKeeps; decide)]
  exact ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 8192 in
theorem ctr_copy_addresses_from_stage (base : Val) (s : Cpu) (mode : CTRIncrement)
    (kept : ∀ r, ctrStageKeeps r → (ctrStaged s mode).regs.get r = s.regs.get r)
    (active : (ctrStaged s mode).ms = none) (cursor : (ctrStaged s mode).rip = ctrXorPC base 0x77)
    (encrypt : CtrEncryptCallAccess base (ctrStaged s mode)) :
    let copy := ctrIterationCopy s mode
    copySource copy = copySource s ∧ copyTarget copy = copyTarget s ∧ copyStream copy = s.regs.get .rsp ∧
      ctrCopyCount copy = ctrChunkSize s := by
  have batch : CtrEncryptResult base (ctrStaged s mode) (ctrCipherBatch s mode) := by
    rw [← ctr_cipher_execution]
    exact ctr_encrypt_batch_effect base (ctrStaged s mode) active cursor encrypt
  have setup := (ctr_copy_setup_effect base (ctrCipherBatch s mode) batch.live batch.pc).1
  rw [ctr_copy_execution] at setup
  dsimp only
  generalize ctrStaged s mode = staged at kept batch
  generalize ctrCipherBatch s mode = encrypted at batch setup
  generalize ctrIterationCopy s mode = copy at setup ⊢
  have regs := setup
  have saved (i : Fin 6) (stay : ctrStageKeeps (savedReg i)) :
      encrypted.regs.get (savedReg i) = s.regs.get (savedReg i) := (batch.registers i).trans (kept _ stay)
  have count : encrypted.regs.get .r13 = s.regs.get .r13 := saved 3 (by unfold ctrStageKeeps; decide)
  have sameCount : ctrChunkSize encrypted = ctrChunkSize s := congrArg (fun word : Val => min 64 word.toNat) count
  have sp : encrypted.regs.get .rsp = s.regs.get .rsp := batch.stack.trans (kept .rsp (by unfold ctrStageKeeps; decide))
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold copySource
    rw [regs]
    simp (config := {decide := true}) only [Regs.get_set_ne]
    exact saved 1 (by unfold ctrStageKeeps; decide)
  · unfold copyTarget
    rw [regs]
    simp (config := {decide := true}) only [Regs.get_set_ne]
    exact saved 2 (by unfold ctrStageKeeps; decide)
  · unfold copyStream
    rw [regs]
    simp (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same, BitVec.add_zero]
    exact sp
  · unfold ctrCopyCount
    rw [regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rcx),
      Regs.get_set_ne _ _ _ _ (by decide : GPR.r13 ≠ .rcx), Regs.get_set_same, sameCount]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold ctrChunkSize; have := Nat.min_le_left 64 (s.regs.get .r13).toNat; omega)]

private theorem ctr_copy_addresses (base : Val) (s : Cpu) (mode : CTRIncrement) (live : s.ms = none)
    (pc : s.rip = ctrXorPC base 0x2c) (access : CtrIterationAccess base s mode) :
    let copy := ctrIterationCopy s mode
    copySource copy = copySource s ∧ copyTarget copy = copyTarget s ∧ copyStream copy = s.regs.get .rsp ∧
      ctrCopyCount copy = ctrChunkSize s := by
  obtain ⟨kept, active, cursor⟩ := ctr_stage_regs base s mode live pc access
  exact ctr_copy_addresses_from_stage base s mode kept active cursor access.encrypt

private theorem ctr_batch_regions (base : Val) (a : Authority) (s current : Cpu) (mode : CTRIncrement)
    (live : current.ms = none) (pc : current.rip = ctrXorPC base 0x2c)
    (sp : current.regs.get .rsp = ctrXorStack s) (key : current.regs.get .rbx = s.regs.get .rdi)
    (pos : Nat) (src : copySource current = atByte (s.regs.get .rdx) pos)
    (dst : copyTarget current = atByte (s.regs.get .rcx) pos)
    (span : pos + ctrChunkSize current ≤ (s.regs.get .r8).toNat)
    (access : CtrIterationAccess base current mode) (r : CtrXorRegions a s) :
    CtrIterationReplayAccess base a current mode ∧ Encrypt4Regions a (ctrEncryptEntry (ctrStaged current mode)) := by
  let ready := ctrEncryptEntry (ctrStaged current mode)
  let copy := ctrIterationCopy current mode
  obtain ⟨stack, input, schedule⟩ := ctr_cipher_inputs base current mode live pc access
  obtain ⟨copyIn, copyOut, copyPad, copySize⟩ := ctr_copy_addresses base current mode live pc access
  have staging (j : Nat) : atByte (current.regs.get .rsp) j = (ctrStackAllocation s).base + BitVec.ofNat 64 (424 + j) := by
    rw [atByte, sp, ctrStackAllocation, BitVec.ofNat_add, ← BitVec.add_assoc,
      show BitVec.ofNat 64 424 = 424#64 from rfl, BitVec.sub_add_cancel]
  have cell (j : Nat) : atByte (ctrModeAddress current) j = (ctrStackAllocation s).base + BitVec.ofNat 64 (488 + j) := by
    rw [atByte, ctrModeAddress, sp, ctrStackAllocation, BitVec.ofNat_add, ← BitVec.add_assoc]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have callSlot : current.regs.get .rsp - 8#64 = (ctrStackAllocation s).base + BitVec.ofNat 64 416 := by
    rw [sp]
    simp [ctrStackAllocation, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  refine ⟨⟨access, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j fit
    rw [staging]
    exact r.stackWrite _ (caller_region_contains_offset _ r.stackValid _ (by change 424 + j < 552; omega))
  · intro j fit
    rw [cell]
    exact r.stackRead _ (caller_region_contains_offset _ r.stackValid _ (by change 488 + j < 552; omega))
  · rw [callSlot]
    exact data_write_of_region a _ r.stackValid r.stackWrite 416 8 (by change 416 + 8 ≤ 552; decide)
  · refine ⟨?_, ?_, ?_⟩
    · intro j fit
      rw [copySize] at fit
      rw [copyIn, src, atByte_add]
      exact r.sourceRead _ (caller_region_contains_offset _ r.sourceValid _ (by
        change pos + j < (s.regs.get .r8).toNat; omega))
    · intro j fit
      rw [copySize] at fit
      rw [copyPad, staging]
      exact r.stackRead _ (caller_region_contains_offset _ r.stackValid _ (by
        have bound : ctrChunkSize current ≤ 64 := Nat.min_le_left _ _
        change 424 + j < 552
        omega))
    · intro j fit
      rw [copySize] at fit
      rw [copyOut, dst, atByte_add]
      exact r.targetWrite _ (caller_region_contains_offset _ r.targetValid _ (by
        change pos + j < (s.regs.get .r8).toNat; omega))
  · have cipherStack : encryptStackRegion ready = regionSlice (ctrStackAllocation s) 0 424 := by
      unfold encryptStackRegion encrypt4WorkTop callerStack regionSlice ctrStackAllocation
      rw [show ready.regs.get .rsp = _ from stack, sp]
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have cipherBuffer : encryptBufferRegion ready = regionSlice (ctrStackAllocation s) 424 64 := by
      unfold encryptBufferRegion encrypt4Buffer regionSlice ctrStackAllocation
      rw [show ready.regs.get .rsi = _ from input, sp, show BitVec.ofNat 64 424 = 424#64 from rfl,
        BitVec.sub_add_cancel]
    have cipherKeys : encryptScheduleRegion ready = ctrScheduleRegion s := by
      unfold encryptScheduleRegion ctrScheduleRegion
      rw [show ready.regs.get .rdi = _ from schedule, key]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [cipherStack]; exact regionSlice_valid _ _ _ r.stackValid (by simp [ctrStackAllocation])
    · rw [cipherBuffer]; exact regionSlice_valid _ _ _ r.stackValid (by simp [ctrStackAllocation])
    · rw [cipherKeys]; exact r.scheduleValid
    · intro p h; rw [cipherStack] at h
      exact r.stackRead p (regionSlice_inside _ _ _ r.stackValid (by simp [ctrStackAllocation]) p h)
    · intro p h
      have h := encrypt_scratch_inside ready p h
      rw [cipherStack] at h
      exact r.stackWrite p (regionSlice_inside _ _ _ r.stackValid (by simp [ctrStackAllocation]) p h)
    · intro p h; rw [cipherBuffer] at h
      exact r.stackRead p (regionSlice_inside _ _ _ r.stackValid (by simp [ctrStackAllocation]) p h)
    · intro p h; rw [cipherBuffer] at h
      exact r.stackWrite p (regionSlice_inside _ _ _ r.stackValid (by simp [ctrStackAllocation]) p h)
    · intro p h; rw [cipherKeys] at h; exact r.scheduleRead p h

attribute [local irreducible] runCtrBatches ctrXorStart

set_option maxRecDepth 8192 in
theorem ctr_batches_regions (base : Val) (a : Authority) (s : Cpu) (mode : CTRIncrement) (schedule : AES128Schedule)
    (live : s.ms = none) (pc : s.rip = ctrXorPC base 0) (modeArg : s.regs.get .r9 = ctrModeWord mode)
    (access : CtrXorLeafAccess base s mode schedule) (r : CtrXorRegions a s) (i : Nat)
    (inside : i < ctrBatches (ctrXorStart s)) :
    let prior := runCtrBatches (ctrXorStart s) mode i
    CtrIterationReplayAccess base a prior mode ∧ Encrypt4Regions a (ctrEncryptEntry (ctrStaged prior mode)) := by
  let start := ctrXorStart s
  let prior := runCtrBatches start mode i
  have initialized := ctr_xor_entry_effect base s live pc access.counter
  have phase := ctr_batches_effect base start mode i initialized.live initialized.pc (initialized.mode.trans modeArg)
    (fun j hj => access.iterations.iteration j (by omega))
  have sz : ctrRemaining start = (s.regs.get .r8).toNat := congrArg BitVec.toNat initialized.count
  have fit : ctrCompleted start i + ctrChunkSize prior ≤ (s.regs.get .r8).toNat := by
    change min (ctrRemaining start) (64 * i) + min 64 (ctrRemaining prior) ≤ _
    rw [phase.count, sz]
    omega
  have source : copySource prior = atByte (s.regs.get .rdx) (ctrCompleted start i) := by
    rw [phase.source, show copySource start = s.regs.get .rdx from initialized.source]
  have target : copyTarget prior = atByte (s.regs.get .rcx) (ctrCompleted start i) := by
    rw [phase.target, show copyTarget start = s.regs.get .rcx from initialized.target]
  exact ctr_batch_regions base a s prior mode phase.live phase.pc (phase.stack.trans initialized.stack)
    (phase.schedule.trans initialized.schedule) _ source target fit (access.iterations.iteration i inside) r

end Crypto.AES128CTR.X86_64
