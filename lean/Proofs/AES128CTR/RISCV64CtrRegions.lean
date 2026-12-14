import Proofs.AES128CTR.RISCV64CtrXorReplay
import Proofs.AES128CTR.RISCV64ExpandRegions

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.Reference (AES128Schedule)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_aligned frame_base_end regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots frameSlot)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave caller_enter_execution reservedStack savedOffset)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.ChaCha20 (atByte atByte_add)

def ctrStackRegion (s : CPU) : Region := stackRegion (s.reg 2#5) 608
def ctrKeyRegion (s : CPU) : Region := ⟨s.reg 10#5, 704⟩
def ctrCounterRegion (s : CPU) : Region := ⟨s.reg 11#5, 16⟩
def ctrSourceRegion (s : CPU) : Region := ⟨s.reg 12#5, (s.reg 14#5).toNat⟩
def ctrTargetRegion (s : CPU) : Region := ⟨s.reg 13#5, (s.reg 14#5).toNat⟩

structure CtrXorRegions (base : BitVec 64) (s : CPU) : Prop where
  available : 608 ≤ (s.reg 2#5).toNat
  stackAligned : (s.reg 2#5).toNat % 16 = 0
  stackRead : ∀ p, (ctrStackRegion s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (ctrStackRegion s).Contains p → s.mem.canWrite p 1 = true
  keyValid : (ctrKeyRegion s).Valid
  keyAligned : (s.reg 10#5).toNat % 8 = 0
  keyRead : ∀ p, (ctrKeyRegion s).Contains p → s.mem.canRead p 1 = true
  counterValid : (ctrCounterRegion s).Valid
  counterRead : ∀ p, (ctrCounterRegion s).Contains p → s.mem.canRead p 1 = true
  sourceValid : (ctrSourceRegion s).Valid
  sourceAligned : (s.reg 12#5).toNat % 8 = 0
  sourceRead : ∀ p, (ctrSourceRegion s).Contains p → s.mem.canRead p 1 = true
  targetValid : (ctrTargetRegion s).Valid
  targetAligned : (s.reg 13#5).toNat % 8 = 0
  targetWrite : ∀ p, (ctrTargetRegion s).Contains p → s.mem.canWrite p 1 = true
  direction : ∀ inverse, (Access.read (bitsliceDirectionAddress base inverse) .double).permitted s.mem = true

theorem CtrNativeRun.keeps_write_byte {base : BitVec 64} {s t : CPU} {events : List (List Access)}
    (run : CtrNativeRun base s events t) (p : BitVec 64) (h : s.mem.canWrite p 1 = true) :
    t.mem.canWrite p 1 = true := by
  have grant : (Access.write p .byte).permitted s.mem = true := by
    simpa only [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one, beq_self_eq_true, Bool.true_and] using h
  simpa only [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one, beq_self_eq_true, Bool.true_and] using
    run.permitted_after _ grant

theorem ctr_floor (s : CPU) : (ctrStackRegion s).base = ctrXorStack s - 432#64 := by
  change s.reg 2#5 - 608#64 = s.reg 2#5 - 176#64 - 432#64
  rw [BitVec.sub_sub]
  rfl

private theorem ctr_stack_slot (s : CPU) (slot : FrameSlot) :
    ctrXorStack s + savedOffset 64 slot =
      (ctrStackRegion s).base + BitVec.ofNat 64 (496 + 8 * slot.index) := by
  rw [ctr_floor, show 496 + 8 * slot.index = 432 + (64 + 8 * slot.index) by omega,
    BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 432 = 432#64 from rfl, BitVec.sub_add_cancel]
  rfl

private theorem ctr_slot_bound (slot : FrameSlot) (here : slot ∈ frameSlots) : 496 + 8 * slot.index + 8 ≤ 608 := by
  have fixed : frameSlots.all (fun i => decide (i.index < 13)) = true := by decide +kernel
  have bound := of_decide_eq_true (List.all_eq_true.mp fixed slot here)
  omega

private def counterCode : List Op := loadCounterWordCode false ++ loadCounterWordCode true

private theorem counter_data (s : CPU) (read : ∀ i < 16, s.mem.canRead (atByte (s.reg 11#5) i) 1 = true) :
    DataGrants counterCode s := by
  apply DataGrants.of_fixed_operands _ _ [11#5] (FixedOperands.of_check (by decide +kernel))
  intro op found operand observed
  have hit := List.mem_filterMap.mpr ⟨op, found, observed⟩
  have map : counterCode.filterMap Op.memoryOperand =
      (List.range 16).map (fun i => ⟨false, 11#5, BitVec.ofNat 64 i, .byte⟩) := by decide +kernel
  rw [map] at hit
  obtain ⟨i, inside, rfl⟩ := List.mem_map.mp hit
  simpa only [DataOperand.access, Bool.false_eq_true, if_false, Access.permitted, Crypto.RISCV64.Width.bytes, atByte,
    Nat.mod_one, beq_self_eq_true, Bool.true_and] using read i (List.mem_range.mp inside)

set_option maxRecDepth 8192 in
private theorem ctr_setup_data {base} (s : CPU) (r : CtrXorRegions base s) : DataGrants ctrXorSetupCode s := by
  have valid : (ctrStackRegion s).Valid := stackRegion_valid _ _ r.available
  have aligned := stackRegion_aligned (s.reg 2#5) 608 r.stackAligned (by decide) r.available
  have wordAligned : (ctrStackRegion s).base.toNat % 8 = 0 := by
    change (ctrStackRegion s).base.toNat % 16 = 0 at aligned
    omega
  have caller : DataGrants ((callerEnter 64).map Op.core) s := by
    apply caller_enter_data
    intro slot hit
    change (Access.write (ctrXorStack s + savedOffset 64 slot) .double).permitted s.mem = true
    rw [ctr_stack_slot]
    exact region_access_write s _ valid r.stackWrite _ .double (ctr_slot_bound slot hit) wordAligned (by simp [Crypto.RISCV64.Width.bytes])
  let prefixCode := (callerEnter 64).map Op.core ++ ctrXorArguments
  let prepared := runDecoded prefixCode s
  have preparedReg : prepared.reg 11#5 = s.reg 11#5 := by
    apply run_keeps_register
    have stable : prefixCode.all (fun op => decide (op.registerTarget ≠ some 11#5)) = true := by decide +kernel
    intro op member
    exact of_decide_eq_true (List.all_eq_true.mp stable op member)
  have counterGrant : DataGrants counterCode prepared := by
    apply counter_data
    intro i inside
    rw [preparedReg]
    have granted : (Access.read (atByte (s.reg 11#5) i) .byte).permitted s.mem = true := by
      simpa only [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one, beq_self_eq_true, Bool.true_and] using
        r.counterRead _ (caller_region_contains_offset _ r.counterValid _ inside)
    simpa only [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one, beq_self_eq_true, Bool.true_and] using
      run_permitted_after prefixCode s _ granted
  have code : ctrXorSetupCode = prefixCode ++ counterCode := by simp only [ctrXorSetupCode, prefixCode, counterCode, List.append_assoc]
  rw [code, data_grants_append, data_grants_append]
  exact ⟨⟨caller, DataGrants.no_memory _ _ (by decide +kernel)⟩, counterGrant⟩

attribute [local irreducible] ctrXorStart runCtrBatches

set_option maxRecDepth 8192 in
private theorem ctr_leave_data (base : BitVec 64) (s : CPU) (pc : s.pc = ctrXorPC base 0) (aligned : base.toNat % 2 = 0)
    (schedule : AES128Schedule) (access : CtrXorLeafAccess s schedule) (r : CtrXorRegions base s) {events}
    (run : CtrNativeRun base s events (ctrXorBody s)) : DataGrants ((callerLeave 64).map Op.core) (ctrXorBody s) := by
  let start := ctrXorStart s
  have initial := ctr_xor_entry_effect base s pc access.counter
  have shape := ctr_batches_effect base start (ctrBatches start) initial.pc aligned access.iterations.iteration
  have endShape := (ctr_loop_exhausted base start initial.pc aligned access.iterations.iteration).1
  have stack : (ctrXorBody s).reg 2#5 = ctrXorStack s := by
    change (ctrXorBeforeReturn start).reg 2#5 = _
    rw [endShape]
    exact shape.stack.trans initial.stack
  have valid : (ctrStackRegion s).Valid := stackRegion_valid _ _ r.available
  have alignment := stackRegion_aligned (s.reg 2#5) 608 r.stackAligned (by decide) r.available
  have alignedWord : (ctrStackRegion s).base.toNat % 8 = 0 := by
    change (ctrStackRegion s).base.toNat % 16 = 0 at alignment
    omega
  apply caller_leave_data
  intro slot hit
  rw [stack, ctr_stack_slot]
  exact run.permitted_after _ (region_access_read s _ valid r.stackRead _ .double (ctr_slot_bound slot hit) alignedWord (by simp [Crypto.RISCV64.Width.bytes]))

set_option maxRecDepth 8192 in
theorem ctr_stage_regs (base : BitVec 64) (s : CPU) (pc : s.pc = ctrXorPC base 0xba)
    (active : s.reg 20#5 ≠ 0#64) :
    (∀ r, ctrStageKeeps r → (ctrStaged s).reg r = s.reg r) ∧ (ctrStaged s).pc = ctrXorPC base 0x170 := by
  obtain ⟨zero, _, cursor, same⟩ := ctr_batch_start_effect base s pc active
  have staged : CtrBatchResult base (ctrBatchStart s) (ctrStaged s) 4 :=
    ctr_stage_batch_effect base (ctrBatchStart s) 4 (by decide) zero cursor
  refine ⟨fun r keep => (staged.registers r keep).trans (same r keep.2.2.2.2.2.1), ?_⟩
  rw [staged.pc, if_pos rfl]

private theorem copy_code (s : CPU) : ctrCopySetup (ctrCipherBatch s) = ctrIterationCopy s := rfl
private theorem cipher_code (s : CPU) : ctrEncryptBatch (ctrStaged s) = ctrCipherBatch s := rfl

attribute [local irreducible] ctrStaged ctrCipherBatch ctrIterationCopy ctrEncryptEntry

set_option maxRecDepth 8192 in
theorem ctr_copy_addresses (base : BitVec 64) (s : CPU) (pc : s.pc = ctrXorPC base 0xba)
    (aligned : base.toNat % 2 = 0) (active : s.reg 20#5 ≠ 0#64)
    (encrypt : Encrypt4Access (ctrEncryptEntry (ctrStaged s))) :
    let out := ctrIterationCopy s
    copySource out = copySource s ∧ copyTarget out = copyTarget s ∧ copyStream out = s.reg 2#5 ∧
      ctrCopyCount out = ctrChunkSize s := by
  obtain ⟨kept, atCall⟩ := ctr_stage_regs base s pc active
  have batch : CtrEncryptResult base (ctrStaged s) (ctrCipherBatch s) := by
    rw [← cipher_code]
    exact ctr_encrypt_batch_effect base _ atCall aligned encrypt
  have setup := ctr_copy_setup_effect base _ batch.pc
  dsimp only at setup
  rw [copy_code] at setup
  dsimp only
  generalize ctrStaged s = staged at kept batch
  generalize ctrCipherBatch s = encrypted at batch setup
  generalize ctrIterationCopy s = copy at setup ⊢
  obtain ⟨chunk, _, stream, _, _, controls⟩ := setup
  have saved (i : Fin 13) (h : 2 ≤ i.val) (stay : ctrStageKeeps (frameSlot i.val).register) :
      encrypted.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register :=
    (batch.saved i h).trans (kept _ stay)
  have count : encrypted.reg 20#5 = s.reg 20#5 := saved 5 (by decide) (by unfold ctrStageKeeps; decide)
  have size : ctrChunkSize encrypted = ctrChunkSize s := congrArg (fun w : BitVec 64 => min 64 w.toNat) count
  refine ⟨(controls 18#5 (by decide) (by decide) (by decide) (by decide)).trans
      (saved 3 (by decide) (by unfold ctrStageKeeps; decide)),
    (controls 19#5 (by decide) (by decide) (by decide) (by decide)).trans
      (saved 4 (by decide) (by unfold ctrStageKeeps; decide)),
    stream.trans (batch.stack.trans (kept 2#5 (by unfold ctrStageKeeps; decide))), ?_⟩
  rw [ctrCopyCount, chunk, size, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by unfold ctrChunkSize; have := Nat.min_le_left 64 (s.reg 20#5).toNat; omega)

set_option maxRecDepth 8192 in
theorem ctr_cipher_addresses (base : BitVec 64) (s : CPU) (pc : s.pc = ctrXorPC base 0xba)
    (active : s.reg 20#5 ≠ 0#64) :
    let out := ctrEncryptEntry (ctrStaged s)
    out.reg 2#5 = s.reg 2#5 ∧ encrypt4Buffer out = s.reg 2#5 ∧ out.reg 10#5 = s.reg 9#5 := by
  obtain ⟨kept, cursor⟩ := ctr_stage_regs base s pc active
  have formula := ctr_encrypt_entry_effect base (ctrStaged s) cursor
  dsimp only
  rw [formula]
  have withPC (t : CPU) (pc : BitVec 64) (r : Reg) : ({t with pc := pc}).reg r = t.reg r := rfl
  simp (config := {decide := true}) only [encrypt4Buffer, withPC, Crypto.RISCV64.reg_put, if_true, if_false]
  exact ⟨kept 2#5 (by unfold ctrStageKeeps; decide), kept 2#5 (by unfold ctrStageKeeps; decide),
    kept 9#5 (by unfold ctrStageKeeps; decide)⟩

private theorem batch_offset_aligned (base : BitVec 64) (i : Nat) (aligned : base.toNat % 8 = 0) :
    (atByte base (64 * i)).toNat % 8 = 0 := by
  rw [atByte, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem stage_address (s : CPU) (j : Nat) :
    atByte (ctrXorStack s) j = (ctrStackRegion s).base + BitVec.ofNat 64 (432 + j) := by
  rw [ctr_floor, atByte, BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 432 = 432#64 from rfl,
    BitVec.sub_add_cancel]

structure CtrBatchAddresses (s current : CPU) (i : Nat) : Prop where
  stack : current.reg 2#5 = ctrXorStack s
  key : current.reg 9#5 = s.reg 10#5
  source : copySource current = atByte (s.reg 12#5) (64 * i)
  target : copyTarget current = atByte (s.reg 13#5) (64 * i)
  count : 64 * i + ctrChunkSize current ≤ (s.reg 14#5).toNat

private theorem ctr_batch_addresses (base : BitVec 64) (s : CPU) (schedule : AES128Schedule)
    (pc : s.pc = ctrXorPC base 0) (aligned : base.toNat % 2 = 0)
    (access : CtrXorLeafAccess s schedule) (i : Nat) (inside : i < ctrBatches (ctrXorStart s)) :
    let current := runCtrBatches (ctrXorStart s) i
    CtrBatchAddresses s current i ∧ current.pc = ctrXorPC base 0xba := by
  let start := ctrXorStart s
  let current := runCtrBatches start i
  change i < ctrBatches start at inside
  have opened := ctr_xor_entry_effect base s pc access.counter
  have progress := ctr_batches_effect base start i opened.pc aligned
    (fun j fit => access.iterations.iteration j (Nat.lt_trans fit inside))
  have complete : ctrCompleted start i = 64 * i := by
    unfold ctrCompleted
    apply Nat.min_eq_right
    unfold ctrBatches at inside
    omega
  have available : ctrRemaining start = (s.reg 14#5).toNat := congrArg BitVec.toNat opened.count
  refine ⟨⟨progress.stack.trans opened.stack, progress.schedule.trans opened.schedule, ?_, ?_, ?_⟩, progress.pc⟩
  · rw [progress.source, show copySource start = _ from opened.source, complete]
  · rw [progress.target, show copyTarget start = _ from opened.target, complete]
  · have enough : 64 * i ≤ ctrRemaining start := by unfold ctrBatches at inside; omega
    change 64 * i + min 64 (ctrRemaining current) ≤ _
    rw [progress.count, ← available]
    omega

private theorem ctr_iteration_of_regions {base : BitVec 64} {s current : CPU} {events : List (List Access)}
    (r : CtrXorRegions base s) (i : Nat) (shape : CtrBatchAddresses s current i)
    (pc : current.pc = ctrXorPC base 0xba) (aligned : base.toNat % 2 = 0)
    (access : CtrIterationAccess current) (front : CtrNativeRun base s events current) :
    CtrIterationReplayAccess base current := by
  have valid : (ctrStackRegion s).Valid := stackRegion_valid _ _ r.available
  have sp : (ctrXorStack s).toNat % 8 = 0 := by
    have h := stackRegion_aligned (s.reg 2#5) 176 r.stackAligned (by decide) (by have := r.available; omega)
    change (ctrXorStack s).toNat % 16 = 0 at h
    omega
  refine ⟨access, ?_, ?_⟩
  · intro j fit
    rw [shape.stack, stage_address]
    exact front.keeps_write_byte _ (r.stackWrite _ (caller_region_contains_offset _ valid _ (by change 432 + j < 608; omega)))
  · intro events done
    have ran := front.append done
    obtain ⟨src, dst, stream, size⟩ := ctr_copy_addresses base current pc aligned access.active access.encrypt
    rw [shape.source] at src
    rw [shape.target] at dst
    rw [shape.stack] at stream
    refine ⟨by rw [src]; exact batch_offset_aligned _ _ r.sourceAligned,
      by rw [stream]; exact sp, by rw [dst]; exact batch_offset_aligned _ _ r.targetAligned, ?_, ?_, ?_⟩
    · intro j fit
      rw [size] at fit
      rw [src, atByte_add]
      exact ran.keeps_read _ 1 (r.sourceRead _ (caller_region_contains_offset _ r.sourceValid _ (by
        change 64 * i + j < (s.reg 14#5).toNat
        have := shape.count
        omega)))
    · intro j fit
      rw [size] at fit
      rw [stream, stage_address]
      exact ran.keeps_read _ 1 (r.stackRead _ (caller_region_contains_offset _ valid _ (by
        change 432 + j < 608
        have cap : ctrChunkSize current ≤ 64 := Nat.min_le_left _ _
        omega)))
    · intro j fit
      rw [size] at fit
      rw [dst, atByte_add]
      exact ran.keeps_write_byte _ (r.targetWrite _ (caller_region_contains_offset _ r.targetValid _ (by
        change 64 * i + j < (s.reg 14#5).toNat
        have := shape.count
        omega)))

private theorem ctr_encrypt_regions {base : BitVec 64} {s current : CPU} {i : Nat} {events}
    (r : CtrXorRegions base s) (shape : CtrBatchAddresses s current i) (pc : current.pc = ctrXorPC base 0xba)
    (access : CtrIterationAccess current)
    (run : CtrNativeRun base s events (ctrEncryptEntry (ctrStaged current))) :
    Encrypt4Regions base (ctrEncryptEntry (ctrStaged current)) := by
  let ready := ctrEncryptEntry (ctrStaged current)
  obtain ⟨sp, data, key⟩ := ctr_cipher_addresses base current pc access.active
  have stack : ready.reg 2#5 = ctrXorStack s := sp.trans shape.stack
  have dataPtr : encrypt4Buffer ready = ctrXorStack s := data.trans shape.stack
  have keyPtr : ready.reg 10#5 = s.reg 10#5 := key.trans shape.key
  have avail : 176 ≤ (s.reg 2#5).toNat := by have := r.available; omega
  have noWrap : (ctrXorStack s).toNat + 176 = (s.reg 2#5).toNat := frame_base_end _ _ avail
  have valid : (ctrStackRegion s).Valid := stackRegion_valid _ _ r.available
  have aligned : (ctrXorStack s).toNat % 16 = 0 := stackRegion_aligned _ _ r.stackAligned (by decide) avail
  have stackRegion' : encryptStackRegion ready = regionSlice (ctrStackRegion s) 0 432 := by
    unfold encryptStackRegion stackRegion at *
    rw [stack]
    rw [regionSlice, ctr_floor]
    simp
  have dataRegion' : encryptDataRegion ready = regionSlice (ctrStackRegion s) 432 64 := by
    unfold encryptDataRegion regionSlice
    rw [dataPtr, ctr_floor, show BitVec.ofNat 64 432 = 432#64 from rfl, BitVec.sub_add_cancel]
  have keyRegion' : encryptKeyRegion ready = ctrKeyRegion s := by unfold encryptKeyRegion ctrKeyRegion; rw [keyPtr]
  refine ⟨?_, by rw [stack]; exact aligned, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [stack]; have := r.available; omega
  · intro p member
    rw [stackRegion'] at member
    exact run.keeps_read p 1 (r.stackRead p (regionSlice_inside _ _ _ valid (by simp [ctrStackRegion, stackRegion]) p member))
  · intro p member
    rw [stackRegion'] at member
    exact run.keeps_write_byte p (r.stackWrite p (regionSlice_inside _ _ _ valid (by simp [ctrStackRegion, stackRegion]) p member))
  · rw [dataRegion']
    exact regionSlice_valid _ _ _ valid (by simp [ctrStackRegion, stackRegion])
  · rw [dataPtr]; omega
  · intro p member
    rw [dataRegion'] at member
    exact run.keeps_read p 1 (r.stackRead p (regionSlice_inside _ _ _ valid (by simp [ctrStackRegion, stackRegion]) p member))
  · intro p member
    rw [dataRegion'] at member
    exact run.keeps_write_byte p (r.stackWrite p (regionSlice_inside _ _ _ valid (by simp [ctrStackRegion, stackRegion]) p member))
  · rw [keyRegion']; exact r.keyValid
  · rw [keyPtr]; exact r.keyAligned
  · intro p member; rw [keyRegion'] at member; exact run.keeps_read p 1 (r.keyRead p member)
  · intro inverse; exact run.permitted_after _ (r.direction inverse)

set_option maxRecDepth 8192 in
theorem ctr_xor_access_of_regions (base : BitVec 64) (s : CPU) (schedule : AES128Schedule)
    (pc : s.pc = ctrXorPC base 0) (aligned : base.toNat % 2 = 0)
    (access : CtrXorLeafAccess s schedule) (r : CtrXorRegions base s) :
    CtrXorReplayAccess base s schedule := by
  refine ⟨access, ctr_setup_data s r, ?_, fun run => ctr_leave_data base s pc aligned schedule access r run⟩
  intro i fit events front
  obtain ⟨addresses, cursor⟩ := ctr_batch_addresses base s schedule pc aligned access i fit
  exact ctr_iteration_of_regions r i addresses cursor aligned (access.iterations.iteration i fit) front

set_option maxRecDepth 8192 in
theorem ctr_cipher_for_batches_of_regions (base : BitVec 64) (s : CPU) (schedule : AES128Schedule)
    (pc : s.pc = ctrXorPC base 0) (aligned : base.toNat % 2 = 0)
    (access : CtrXorLeafAccess s schedule) (r : CtrXorRegions base s) (i : Nat) (fit : i < ctrBatches (ctrXorStart s))
    {events} (front : CtrNativeRun base s events (runCtrBatches (ctrXorStart s) i)) :
    CtrIterationCipher base (runCtrBatches (ctrXorStart s) i) encrypt4Budget := by
  obtain ⟨shape, cursor⟩ := ctr_batch_addresses base s schedule pc aligned access i fit
  have iteration := access.iterations.iteration i fit
  intro _ through atCall code executable
  have permissions := ctr_encrypt_regions r shape cursor iteration (front.append through)
  exact ctr_cipher_of_regions base _ aligned iteration.encrypt permissions through atCall code executable

end Crypto.AES128CTR.RISCV64
