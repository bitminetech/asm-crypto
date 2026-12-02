import Proofs.AES128CTR.RISCV64CtrCopyLoop
import Proofs.AES128CTR.RISCV64OperandGrants
import Proofs.AES128CTR.RISCV64PublicFragment

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg Access Width)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.ChaCha20 (atByte atByte_add)
open Crypto.ChaCha20.ARM64 (CopyWidth)
open Crypto.ARM64.Imported (caller_read_of_bytes caller_write_of_bytes)

private def copyWidth : CopyWidth → Width
  | .word => .double
  | .byte => .byte

def CtrCopyPermissions (s : CPU) (w : CopyWidth) (n : Nat) : Prop :=
  ∀ i < n,
    (Access.read (atByte (copySource s) (w.bytes * i)) (copyWidth w)).permitted s.mem = true ∧
    (Access.read (atByte (copyStream s) (w.bytes * i)) (copyWidth w)).permitted s.mem = true ∧
    (Access.write (atByte (copyTarget s) (w.bytes * i)) (copyWidth w)).permitted s.mem = true

private def copyMemoryCode (w : CopyWidth) : List Op := (copyInstructions w).take 4
private def copyIndexCode (w : CopyWidth) : List Op := (copyInstructions w).drop 4

private theorem copy_fixed (w : CopyWidth) : FixedOperands [18#5, 7#5, 19#5] (copyMemoryCode w) :=
  FixedOperands.of_check (by cases w <;> decide +kernel)

private theorem copy_operands (w : CopyWidth) :
    (copyMemoryCode w).filterMap Op.memoryOperand =
      [⟨false, 18#5, 0#64, copyWidth w⟩, ⟨false, 7#5, 0#64, copyWidth w⟩, ⟨true, 19#5, 0#64, copyWidth w⟩] := by
  cases w <;> decide +kernel

private theorem copy_no_index_memory (w : CopyWidth) (s : CPU) : DataGrants (copyIndexCode w) s := by
  cases w <;> exact ⟨rfl, rfl, rfl, rfl, True.intro⟩

private theorem copy_body_data (s : CPU) (w : CopyWidth)
    (source : (Access.read (copySource s) (copyWidth w)).permitted s.mem = true)
    (stream : (Access.read (copyStream s) (copyWidth w)).permitted s.mem = true)
    (target : (Access.write (copyTarget s) (copyWidth w)).permitted s.mem = true) :
    DataGrants (copyInstructions w) s := by
  have code : copyInstructions w = copyMemoryCode w ++ copyIndexCode w := (List.take_append_drop 4 _).symm
  rw [code, data_grants_append]
  refine ⟨DataGrants.of_fixed_operands _ s _ (copy_fixed w) ?_, copy_no_index_memory w _⟩
  intro op hit a operand
  have listed : a ∈ (copyMemoryCode w).filterMap Op.memoryOperand := List.mem_filterMap.mpr ⟨op, hit, operand⟩
  rw [copy_operands] at listed
  rcases List.mem_cons.mp listed with rfl | tail
  · simpa only [DataOperand.access, if_false, Bool.false_eq_true, BitVec.add_zero, copySource] using source
  rcases List.mem_cons.mp tail with rfl | last
  · simpa only [DataOperand.access, if_false, Bool.false_eq_true, BitVec.add_zero, copyStream] using stream
  obtain rfl := List.mem_singleton.mp last
  simpa only [DataOperand.access, if_true, BitVec.add_zero, copyTarget] using target

theorem xor_at (base : BitVec 64) (off : Nat) :
    ctrXorPC base off = CtrRoutine.xor.address base + BitVec.ofNat 64 off := by
  rw [ctrXorPC, CtrRoutine.address, CtrRoutine.offset, BitVec.ofNat_add, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem copy_fragments_checked (w : CopyWidth) :
    checkFragment .xor (ctrCopyGuardOffset w) (copyGuard w) = true ∧
    checkFragment .xor (ctrCopyBodyOffset w) (copyInstructions w) = true ∧
    checkFragment .xor (ctrCopyLatchOffset w) [copyRepeat w] = true := by
  cases w <;> decide +kernel

private theorem copy_guard_data (s : CPU) (w : CopyWidth) : DataGrants (copyGuard w) s := by
  cases w with
  | byte => exact ⟨rfl, True.intro⟩
  | word => exact ⟨rfl, rfl, True.intro⟩

private def copyStepEvents (w : CopyWidth) (s : CPU) : List (List Access) :=
  let ready := runCopyGuard w s
  (observations (copyGuard w) s ++ observations (copyInstructions w) ready) ++ observations [copyRepeat w] (runCopy w ready)

private def copyLoopEvents (w : CopyWidth) : Nat → CPU → List (List Access)
  | 0, _ => []
  | n + 1, s => copyStepEvents w s ++ copyLoopEvents w n (ctrCopyStep w s)

def copyChunkEvents (s : CPU) : List (List Access) :=
  (((copyLoopEvents .word (ctrCopyCount s / 8) s ++ observations (copyGuard .word) (ctrCopyWords s)) ++
    copyLoopEvents .byte (ctrCopyCount s % 8) (ctrCopyTail s)) ++ observations (copyGuard .byte) (ctrCopyBytes s))

set_option maxRecDepth 8192 in
private theorem ctr_copy_step_observed (base : BitVec 64) (w : CopyWidth) (s : CPU)
    (pc : s.pc = ctrXorPC base (ctrCopyGuardOffset w)) (enough : w.bytes ≤ ctrCopyCount s)
    (permissions : CtrCopyPermissions s w 1) (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (copyStepEvents w s) (ctrCopyStep w s) ∧ (copyStepEvents w s).length = (copyGuard w).length + 9 := by
  let ready := runCopyGuard w s
  let copied := runCopy w ready
  have check := copy_fragments_checked w
  have gate := fragment_observed check.1 (pc.trans (xor_at base _)) code entry (copy_guard_data s w)
  obtain ⟨position, memory, regs⟩ := ctr_copy_guard_effect base w s pc
  have next : ready.pc = ctrXorPC base (ctrCopyBodyOffset w) :=
    (show ready.pc = _ from position).trans (congrArg _ (if_neg (Nat.not_lt_of_le enough)))
  obtain ⟨source, stream, target⟩ := permissions 0 (by decide)
  have data : DataGrants (copyInstructions w) ready := by
    apply copy_body_data
    · rw [copySource, show ready.reg 18#5 = _ from regs 18#5 (by decide), show ready.mem = _ from memory]
      simpa only [Nat.mul_zero, atByte, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using source
    · rw [copyStream, show ready.reg 7#5 = _ from regs 7#5 (by decide), show ready.mem = _ from memory]
      simpa only [Nat.mul_zero, atByte, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using stream
    · rw [copyTarget, show ready.reg 19#5 = _ from regs 19#5 (by decide), show ready.mem = _ from memory]
      simpa only [Nat.mul_zero, atByte, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using target
  have gated : CtrNativeRun base s (observations (copyGuard w) s) ready := gate
  have body := fragment_observed check.2.1
    (next.trans (xor_at base _)) (gated.keeps_code code) (gated.keeps_exec entry) data
  have copyRun : CtrNativeRun base ready (observations (copyInstructions w) ready) copied := body
  have prefixRun := gated.append copyRun
  have latch : copied.pc = ctrXorPC base (ctrCopyLatchOffset w) := by
    rw [show copied.pc = _ from (copy_effect w ready).2.1, next]
    cases w with
    | word => exact ctr_pc_plus base 0x190 24
    | byte => exact ctr_pc_plus base 0x1ae 24
  have latchData : DataGrants [copyRepeat w] copied := by cases w <;> exact ⟨rfl, True.intro⟩
  have repeated := fragment_observed check.2.2
    (latch.trans (xor_at base _)) (prefixRun.keeps_code code) (prefixRun.keeps_exec entry) latchData
  have nextRun : CtrNativeRun base copied (observations [copyRepeat w] copied) (ctrCopyStep w s) := repeated
  refine ⟨prefixRun.append nextRun, ?_⟩
  simp only [copyStepEvents, List.length_append, observations_length, List.length_singleton]
  cases w <;> rfl

attribute [local irreducible] ctrCopyStep

set_option maxRecDepth 8192 in
private theorem ctr_copy_loop_observed (base : BitVec 64) (w : CopyWidth) (n : Nat) (s : CPU)
    (pc : s.pc = ctrXorPC base (ctrCopyGuardOffset w)) (enough : w.bytes * n ≤ ctrCopyCount s)
    (permissions : CtrCopyPermissions s w n) (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (copyLoopEvents w n s) (ctrCopyLoop w n s) ∧ (copyLoopEvents w n s).length = ((copyGuard w).length + 9) * n := by
  induction n generalizing s with
  | zero => exact ⟨.nil s, rfl⟩
  | succ n ih =>
    let next := ctrCopyStep w s
    have room : w.bytes ≤ ctrCopyCount s := by rw [Nat.mul_succ] at enough; omega
    obtain ⟨front, frontLen⟩ := ctr_copy_step_observed base w s pc room (fun i hi => permissions i (by omega)) code entry
    have effect := ctr_copy_step_effect base w s pc room
    have tailRoom : w.bytes * n ≤ ctrCopyCount next := by
      rw [show ctrCopyCount next = _ from effect.count]
      rw [Nat.mul_succ] at enough
      omega
    have tailRights : CtrCopyPermissions next w n := by
      intro i inside
      obtain ⟨source, stream, target⟩ := permissions (i + 1) (by omega)
      have offset : w.bytes + w.bytes * i = w.bytes * (i + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      refine ⟨?_, ?_, ?_⟩
      · rw [show copySource next = _ from effect.source, atByte_add, offset]
        exact front.permitted_after _ source
      · rw [show copyStream next = _ from effect.stream, atByte_add, offset]
        exact front.permitted_after _ stream
      · rw [show copyTarget next = _ from effect.target, atByte_add, offset]
        exact front.permitted_after _ target
    obtain ⟨back, backLen⟩ := ih next effect.pc tailRoom tailRights (front.keeps_code code) (front.keeps_exec entry)
    refine ⟨front.append back, ?_⟩
    rw [copyLoopEvents, List.length_append, frontLen, backLen, Nat.mul_succ, Nat.add_comm]

structure CtrChunkPermissions (s : CPU) : Prop where
  sourceAligned : (copySource s).toNat % 8 = 0
  streamAligned : (copyStream s).toNat % 8 = 0
  targetAligned : (copyTarget s).toNat % 8 = 0
  sourceRead : ∀ j < ctrCopyCount s, s.mem.canRead (atByte (copySource s) j) 1 = true
  streamRead : ∀ j < ctrCopyCount s, s.mem.canRead (atByte (copyStream s) j) 1 = true
  targetWrite : ∀ j < ctrCopyCount s, s.mem.canWrite (atByte (copyTarget s) j) 1 = true

private theorem word_address_aligned (p : BitVec 64) (i : Nat) (aligned : p.toNat % 8 = 0) :
    (atByte p (8 * i)).toNat % 8 = 0 := by
  rw [atByte, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem word_chunk_permissions (s : CPU) (access : CtrChunkPermissions s) :
    CtrCopyPermissions s .word (ctrCopyCount s / 8) := by
  intro i within
  have read (p : BitVec 64) (align : p.toNat % 8 = 0)
      (allowed : ∀ j < ctrCopyCount s, s.mem.canRead (atByte p j) 1 = true) :
      (Access.read (atByte p (8 * i)) .double).permitted s.mem = true := by
    simp only [Access.permitted, Width.bytes, word_address_aligned p i align, beq_self_eq_true, Bool.true_and]
    apply caller_read_of_bytes
    intro j fit
    change s.mem.canRead (atByte (atByte p (8 * i)) j) 1 = true
    rw [atByte_add]
    exact allowed _ (by omega)
  refine ⟨read _ access.sourceAligned access.sourceRead, read _ access.streamAligned access.streamRead, ?_⟩
  change (Access.write (atByte (copyTarget s) (8 * i)) .double).permitted s.mem = true
  simp only [Access.permitted, Width.bytes, word_address_aligned (copyTarget s) i access.targetAligned, beq_self_eq_true, Bool.true_and]
  apply caller_write_of_bytes
  intro j fit
  change s.mem.canWrite (atByte (atByte (copyTarget s) (8 * i)) j) 1 = true
  rw [atByte_add]
  exact access.targetWrite _ (by omega)

attribute [local irreducible] ctrCopyLoop

set_option maxRecDepth 8192 in
theorem ctr_copy_chunk_observed (base : BitVec 64) (s : CPU) (pc : s.pc = ctrXorPC base 0x18a)
    (separate : CopySeparation s (ctrCopyCount s)) (access : CtrChunkPermissions s)
    (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (copyChunkEvents s) (ctrCopyChunk s) ∧
      (copyChunkEvents s).length = 11 * (ctrCopyCount s / 8) + 10 * (ctrCopyCount s % 8) + 3 := by
  let n := ctrCopyCount s
  let full := 8 * (n / 8)
  let rest := n % 8
  let words := ctrCopyWords s
  let tail := ctrCopyTail s
  let bytes := ctrCopyBytes s
  have sum : full + rest = n := by dsimp [full, rest]; omega
  have enoughWords : CopyWidth.word.bytes * (n / 8) ≤ ctrCopyCount s := by
    change full ≤ n
    omega
  have wordApart : CopySeparation s (CopyWidth.word.bytes * (n / 8)) :=
    ⟨fun i hi j hj => separate.source i (by omega) j (by omega), fun i hi j hj => separate.stream i (by omega) j (by omega)⟩
  have result : CtrCopyResult base .word full s words := ctr_copy_loop_effect base .word (n / 8) s pc enoughWords wordApart
  obtain ⟨ranWords, headSize⟩ := ctr_copy_loop_observed base .word (n / 8) s pc enoughWords (word_chunk_permissions s access) code entry
  have first : CtrNativeRun base s (copyLoopEvents .word (n / 8) s) words := ranWords
  have wordsLength : (copyLoopEvents .word (n / 8) s).length = 11 * (n / 8) := headSize
  have wordGuard := fragment_observed (copy_fragments_checked .word).1
    (result.pc.trans (xor_at base _)) (first.keeps_code code) (first.keeps_exec entry) (copy_guard_data words .word)
  have left : CtrNativeRun base s (copyLoopEvents .word (n / 8) s ++ observations (copyGuard .word) words) tail := first.append wordGuard
  obtain ⟨tailPC, _, sameReg⟩ := ctr_copy_guard_effect base .word words result.pc
  have remainder : ctrCopyCount words = rest := by rw [result.count]; omega
  have small : ctrCopyCount words < CopyWidth.word.bytes := by rw [remainder]; exact Nat.mod_lt _ (by decide)
  have tailAt : tail.pc = ctrXorPC base (ctrCopyGuardOffset .byte) := by rw [show tail.pc = _ from tailPC, if_pos small]; rfl
  have readyCount : ctrCopyCount tail = rest := by
    unfold ctrCopyCount
    rw [show tail.reg 6#5 = words.reg 6#5 from sameReg 6#5 (by decide)]
    exact remainder
  have source : copySource tail = atByte (copySource s) full := (sameReg 18#5 (by decide)).trans result.source
  have stream : copyStream tail = atByte (copyStream s) full := (sameReg 7#5 (by decide)).trans result.stream
  have target : copyTarget tail = atByte (copyTarget s) full := (sameReg 19#5 (by decide)).trans result.target
  have tailRights : CtrCopyPermissions tail .byte rest := by
    intro i inside
    change (Access.read (atByte (copySource tail) (1 * i)) .byte).permitted tail.mem = true ∧
      (Access.read (atByte (copyStream tail) (1 * i)) .byte).permitted tail.mem = true ∧
      (Access.write (atByte (copyTarget tail) (1 * i)) .byte).permitted tail.mem = true
    rw [source, stream, target, Nat.one_mul, atByte_add, atByte_add, atByte_add]
    have hi : full + i < ctrCopyCount s := by omega
    refine ⟨left.permitted_after _ ?_, left.permitted_after _ ?_, left.permitted_after _ ?_⟩
    · simpa [Access.permitted, Width.bytes, Nat.mod_one] using access.sourceRead (full + i) hi
    · simpa [Access.permitted, Width.bytes, Nat.mod_one] using access.streamRead (full + i) hi
    · simpa [Access.permitted, Width.bytes, Nat.mod_one] using access.targetWrite (full + i) hi
  have byteRoom : CopyWidth.byte.bytes * rest ≤ ctrCopyCount tail := by
    change 1 * rest ≤ ctrCopyCount tail
    rw [readyCount, Nat.one_mul]
  have byteApart : CopySeparation tail (CopyWidth.byte.bytes * rest) := by
    change CopySeparation tail (1 * rest)
    rw [Nat.one_mul]
    constructor
    · intro i hi j hj
      rw [source, target, atByte_add, atByte_add]
      exact separate.source _ (by omega) _ (by omega)
    · intro i hi j hj
      rw [stream, target, atByte_add, atByte_add]
      exact separate.stream _ (by omega) _ (by omega)
  obtain ⟨ranBytes, byteSize⟩ :=
    ctr_copy_loop_observed base .byte rest tail tailAt byteRoom tailRights (left.keeps_code code) (left.keeps_exec entry)
  have throughBytes : CtrNativeRun base s ((copyLoopEvents .word (n / 8) s ++ observations (copyGuard .word) words) ++ copyLoopEvents .byte rest tail) bytes := left.append ranBytes
  have after := ctr_copy_loop_effect base .byte rest tail tailAt byteRoom byteApart
  have bytesLength : (copyLoopEvents .byte rest tail).length = 10 * rest := byteSize
  have byteGuard := fragment_observed (copy_fragments_checked .byte).1
    (after.pc.trans (xor_at base _)) (throughBytes.keeps_code code) (throughBytes.keeps_exec entry) (copy_guard_data bytes .byte)
  refine ⟨throughBytes.append byteGuard, ?_⟩
  simp only [copyChunkEvents, List.length_append, observations_length, show (copyGuard .word).length = 2 by rfl,
    show (copyGuard .byte).length = 1 by rfl]
  change (copyLoopEvents .word (n / 8) s).length + 2 + (copyLoopEvents .byte rest tail).length + 1 = _
  rw [wordsLength, bytesLength]
  omega

theorem ctr_copy_chunk_native (base : BitVec 64) (s : CPU) (pc : s.pc = ctrXorPC base 0x18a)
    (separate : CopySeparation s (ctrCopyCount s)) (access : CtrChunkPermissions s)
    (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    ∃ events, CtrNativeRun base s events (ctrCopyChunk s) ∧
      events.length = 11 * (ctrCopyCount s / 8) + 10 * (ctrCopyCount s % 8) + 3 :=
  ⟨_, ctr_copy_chunk_observed base s pc separate access code entry⟩

def copyPublicRegisters : List Reg := [0#5, 2#5, 6#5, 7#5, 9#5, 18#5, 19#5, 20#5, 21#5]

private theorem copy_step_public {s t : CPU} (w : CopyWidth) (same : PublicFlow copyPublicRegisters s t) :
    copyStepEvents w s = copyStepEvents w t ∧ PublicFlow copyPublicRegisters (ctrCopyStep w s) (ctrCopyStep w t) := by
  have guard := public_fragment (ops := copyGuard w) (selected := copyPublicRegisters) (by cases w <;> decide +kernel) same
  have copied := public_fragment (ops := copyInstructions w) (selected := copyPublicRegisters) (by cases w <;> decide +kernel) guard.2
  have latch := public_fragment (ops := [copyRepeat w]) (selected := copyPublicRegisters) (by cases w <;> decide +kernel) copied.2
  exact ⟨congrArg₂ List.append (congrArg₂ List.append guard.1 copied.1) latch.1, by
    simpa only [ctrCopyStep, runCopy, runCopyGuard, runDecoded, List.foldl_cons, List.foldl_nil] using latch.2⟩

private theorem copy_loop_public {s t : CPU} (w : CopyWidth) (n : Nat) (same : PublicFlow copyPublicRegisters s t) :
    copyLoopEvents w n s = copyLoopEvents w n t ∧ PublicFlow copyPublicRegisters (ctrCopyLoop w n s) (ctrCopyLoop w n t) := by
  induction n generalizing s t with
  | zero => exact ⟨rfl, by simpa only [ctrCopyLoop] using same⟩
  | succ n ih =>
    have head := copy_step_public w same
    have tail := ih head.2
    exact ⟨congrArg₂ List.append head.1 tail.1, by simpa only [ctrCopyLoop] using tail.2⟩

set_option maxRecDepth 8192 in
theorem copy_chunk_public_trace {s t : CPU} (same : PublicFlow copyPublicRegisters s t) :
    copyChunkEvents s = copyChunkEvents t ∧ PublicFlow copyPublicRegisters (ctrCopyChunk s) (ctrCopyChunk t) := by
  have count : ctrCopyCount s = ctrCopyCount t := congrArg BitVec.toNat (same.regs 6#5 (by simp [copyPublicRegisters]))
  have words := copy_loop_public .word (ctrCopyCount s / 8) same
  have guards := public_fragment (ops := copyGuard .word) (selected := copyPublicRegisters) (by decide +kernel) words.2
  have ready : PublicFlow copyPublicRegisters (ctrCopyTail s) (ctrCopyTail t) := by
    simpa only [ctrCopyTail, ctrCopyWords, runCopyGuard, runDecoded, count] using guards.2
  have bytes := copy_loop_public .byte (ctrCopyCount s % 8) ready
  have leave := public_fragment (ops := copyGuard .byte) (selected := copyPublicRegisters) (by decide +kernel) bytes.2
  refine ⟨?_, ?_⟩
  · have first : copyLoopEvents .word (ctrCopyCount s / 8) s = copyLoopEvents .word (ctrCopyCount t / 8) t :=
      words.1.trans (congrArg (fun n => copyLoopEvents .word (n / 8) t) count)
    have guard : observations (copyGuard .word) (ctrCopyWords s) = observations (copyGuard .word) (ctrCopyWords t) := by
      simpa only [ctrCopyWords, count] using guards.1
    have last : observations (copyGuard .byte) (ctrCopyBytes s) = observations (copyGuard .byte) (ctrCopyBytes t) := by
      simpa only [ctrCopyBytes, count] using leave.1
    have back : copyLoopEvents .byte (ctrCopyCount s % 8) (ctrCopyTail s) =
        copyLoopEvents .byte (ctrCopyCount t % 8) (ctrCopyTail t) :=
      bytes.1.trans (congrArg (fun n => copyLoopEvents .byte (n % 8) (ctrCopyTail t)) count)
    exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append first guard) back) last
  · simpa only [ctrCopyChunk, ctrCopyBytes, runCopyGuard, runDecoded, count] using leave.2

end Crypto.AES128CTR.RISCV64
