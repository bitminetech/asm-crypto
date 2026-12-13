import Proofs.ChaCha20.RISCV64XorEqual
import Proofs.ChaCha20.RISCV64XorPrefix

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access MemorySchedule memoryEvent BorrowAgreement)
open Crypto.Baseline Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (SailTransfer ScopedPermissions frameSlot within_scope)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Poly1305 (blocksPermissionView blocksView_rv blocksView_exec blocksView_canRead blocksView_canWrite)

def xorCounterRegion (s : CPU) : Region := ⟨xorCounterAddress s, 4⟩
def xorCountRegion (s : CPU) : Region := ⟨xorCountAddress s, 8⟩
def xorFetchRegion (base : Addr) : Region := ⟨atByte base xorOffset, xorSize + 2⟩

def xorBufferScope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (xorCounterRegion s).Contains p ∨ (xorCountRegion s).Contains p ∨
    (xorScope base (xorBufferState s)).shared p ∨ (xorFetchRegion base).Contains p
  exclusive := (xorScope base (xorBufferState s)).exclusive

private noncomputable def bodyView (base : Addr) (s : CPU) : CPU :=
  (xorBufferState s).write (blocksPermissionView (xorBufferScope base s) s.mem)

structure XorBufferCall (base : Addr) where
  cpu : CPU
  pc : cpu.pc = atByte base xorOffset
  aligned : base.toNat % 2 = 0
  argsAligned : ∀ r ∈ ([10#5, 11#5, 12#5, 13#5, 14#5, 15#5] : List Reg), (cpu.reg r).toNat % 8 = 0
  code : loadedLinked base cpu
  blockExec : cpu.mem.canExec base blockSize = true
  xorExec : cpu.mem.canExec (atByte base xorOffset) xorSize = true
  keyExtent : (xorKeyRegion (xorBufferState cpu)).Valid
  nonceExtent : (xorNonceRegion (xorBufferState cpu)).Valid
  inputExtent : (xorInputRegion (xorBufferState cpu)).Valid
  outputExtent : (xorOutputRegion (xorBufferState cpu)).Valid
  frameExtent : (xorFrameRegion (xorBufferState cpu)).Valid
  blockExtent : (blockImageRegion base).Valid
  imageExtent : (xorFetchRegion base).Valid
  counterExtent : (xorCounterRegion cpu).Valid
  countExtent : (xorCountRegion cpu).Valid
  counterRead : ∀ p, (xorCounterRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  countRead : ∀ p, (xorCountRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  separation : ∀ p, (xorBufferScope base cpu).exclusive p → ¬(xorBufferScope base cpu).shared p
  entry : XorEntry (xorBufferState cpu)
  slots : WrapperStackGrants (wrapperReserve (xorBufferState cpu)) cpu.mem
  grants : StreamGrants (streamSetup (xorBufferState cpu)) cpu.mem

private theorem body_pc {base : Addr} (c : XorBufferCall base) :
    (xorBufferState c.cpu).pc = atByte base xorBodyOffset := by
  change c.cpu.pc + 10#64 = _
  rw [c.pc]
  exact atByte_add base xorOffset 10

private theorem block_owned {base : Addr} (c : XorBufferCall base) (i : Nat) (fit : i < blockSize) :
    (xorBufferScope base c.cpu).protected (atByte base i) :=
  .inl (.inr (.inr (.inl (.inr (.inr (.inr (.inl
    (caller_region_contains_offset _ c.blockExtent i (by change i < blockSize + 2; omega)))))))))

private theorem wrapper_owned {base : Addr} (c : XorBufferCall base) (i : Nat) (fit : i < xorSize) :
    (xorBufferScope base c.cpu).protected (atByte (atByte base xorOffset) i) :=
  .inl (.inr (.inr (.inr (caller_region_contains_offset _ c.imageExtent i (by change i < xorSize + 2; omega)))))

private theorem buffer_registers (s : CPU) :
    (xorBufferState s).reg 10#5 = s.reg 10#5 ∧ (xorBufferState s).reg 11#5 = s.reg 11#5 ∧
    ((xorBufferState s).reg 12#5).setWidth 32 = s.mem.read32 (xorCounterAddress s) ∧
    (xorBufferState s).reg 13#5 = s.reg 13#5 ∧ (xorBufferState s).reg 14#5 = s.reg 15#5 ∧
    (xorBufferState s).reg 15#5 = s.mem.read64 (xorCountAddress s) := by
  simp (config := {decide := true}) [xorBufferState, Crypto.HMACSHA256.RISCV64.setPC, CPU.reg, CPU.put]
  generalize Arm64.Memory.read32 s.mem (xorCounterAddress s) = x
  bv_decide

theorem xor_prefix_data (s : CPU) :
    dataObservations xorPrefix s = [.read (xorCounterAddress s) .word, .read (xorCountAddress s) .double] := by
  simp (config := {decide := true}) [xorPrefix, dataObservations, xorScalar, xorMove, Op.step, Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses, xorCounterAddress,
    xorCountAddress, CPU.reg, CPU.put, CPU.advance, Vector.getElem_set, Crypto.RISCV64.Width.bytes]

private theorem counter_aligned {base : Addr} (c : XorBufferCall base) :
    (xorCounterAddress c.cpu).toNat % 4 = 0 := by
  have align := c.argsAligned 12#5 (by decide)
  change (c.cpu.reg 12#5).toNat % 4 = 0
  omega

private theorem count_aligned {base : Addr} (c : XorBufferCall base) :
    (xorCountAddress c.cpu).toNat % 8 = 0 := c.argsAligned 14#5 (by decide)

private theorem prefix_grants {base : Addr} (c : XorBufferCall base) :
    ∀ a ∈ dataObservations xorPrefix c.cpu, a.permitted c.cpu.mem = true := by
  rw [xor_prefix_data]
  intro a h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · simp only [Access.permitted, Crypto.RISCV64.Width.bytes, counter_aligned c, beq_self_eq_true, Bool.true_and]
    simpa [xorCounterRegion] using Crypto.ARM64.Imported.caller_region_read _ _ c.counterExtent c.counterRead 0 4 (by decide : 0 + 4 ≤ 4)
  · simp only [Access.permitted, Crypto.RISCV64.Width.bytes, count_aligned c, beq_self_eq_true, Bool.true_and]
    simpa [xorCountRegion] using Crypto.ARM64.Imported.caller_region_read _ _ c.countExtent c.countRead 0 8 (by decide : 0 + 8 ≤ 8)

def xorWholePath (s : CPU) : List Op := xorPrefix ++ xorPath (xorBufferState s)

theorem xor_buffer_replay {base : Addr} (c : XorBufferCall base) :
    LinkedExecution base c.cpu (xorWholePath c.cpu)
      (observations (xorWholePath c.cpu) c.cpu) (runXor (xorBufferState c.cpu)) := by
  have front := linked_fragment xor_prefix_decoded c.pc
  rw [xor_prefix_effect] at front
  exact (front.append (xor_path _ c.entry c.aligned (body_pc c))).replay
    c.code c.aligned c.blockExec c.xorExec (by
      rw [data_observations_append, xor_prefix_effect]
      intro a h
      exact (List.mem_append.mp h).elim (prefix_grants c a)
        (xor_data_granted _ c.entry c.slots c.grants c.aligned (body_pc c) c.blockExec a))

structure SameXorBuffers (a b : CPU) : Prop where
  pc : a.pc = b.pc
  counter : xorCounterAddress a = xorCounterAddress b
  count : xorCountAddress a = xorCountAddress b
  body : SameXorInputs (xorBufferState a) (xorBufferState b)

private theorem prefix_trace (s : CPU) :
    observations xorPrefix s =
    [[.fetch s.pc 2, .read (xorCounterAddress s) .word],
     [.fetch (s.pc + 2#64) 4, .read (xorCountAddress s) .double],
     [.fetch (s.pc + 6#64) 2], [.fetch (s.pc + 8#64) 2]] := by
  simp (config := {decide := true}) [xorPrefix, observations, xorScalar, xorMove, Op.step,
    Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses, xorCounterAddress,
    xorCountAddress, CPU.reg, CPU.put, CPU.advance, Vector.getElem_set, BitVec.add_assoc,
    Crypto.RISCV64.Width.bytes]

private theorem observations_concat (a b : List Op) (s : CPU) :
    observations (a ++ b) s = observations a s ++ observations b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [List.cons_append, observations, execute, List.foldl_cons, ih]

set_option maxRecDepth 8192 in
theorem xor_whole_trace {base : Addr} {a b : CPU}
    (same : SameXorBuffers a b) (entryA : XorEntry (xorBufferState a)) (entryB : XorEntry (xorBufferState b))
    (pc : (xorBufferState a).pc = atByte base xorBodyOffset)
    (aligned : base.toNat % 2 = 0) :
    observations (xorWholePath a) a = observations (xorWholePath b) b := by
  simp only [xorWholePath, observations_concat, xor_prefix_effect, prefix_trace, same.pc, same.counter, same.count]
  rw [xor_public_trace same.body entryA entryB pc aligned]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem xor_buffer_trace {base : Addr} {a b : XorBufferCall base}
    (same : SameXorBuffers a.cpu b.cpu) :
    observations (xorWholePath a.cpu) a.cpu = observations (xorWholePath b.cpu) b.cpu :=
  xor_whole_trace same a.entry b.entry (body_pc a) a.aligned

private theorem view_read {scope : BorrowScope} {m : Arm64.Memory} {region : Region}
    (valid : region.Valid) (held : ∀ p, region.Contains p → scope.protected p)
    (grant : ∀ p, region.Contains p → m.canRead p 1 = true) :
    (blocksPermissionView scope m).canRead region.base region.bytes = true := by
  apply Crypto.ARM64.Imported.caller_read_of_bytes
  intro i hi
  have inside := caller_region_contains_offset _ valid i hi
  exact Crypto.Poly1305.blocksView_read _ _ _ (held _ inside) (grant _ inside)

private theorem view_frame {base : Addr} (c : XorBufferCall base) (i : Nat) (fit : i < 272) :
    (xorBufferScope base c.cpu).exclusive (atByte ((xorBufferState c.cpu).reg 2#5 - 272#64) i) :=
  .inl (caller_region_contains_offset _ c.frameExtent i fit)

private theorem view_slots {base : Addr} (c : XorBufferCall base) :
    WrapperStackGrants (wrapperReserve (bodyView base c.cpu)) (bodyView base c.cpu).mem := by
  let ready := xorBufferState c.cpu
  have reserve : wrapperReserve ready = atByte (ready.reg 2#5 - 272#64) 96 := by
    simp only [wrapperReserve, atByte, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  refine ⟨c.slots.aligned, ?_, ?_⟩
  · intro i hi
    apply blocksView_canRead
    · intro j hj
      apply Or.inr
      change (xorBufferScope base c.cpu).exclusive (atByte (atByte (wrapperReserve ready) (64 + 8 * i)) j)
      rw [reserve, atByte_add, atByte_add]
      exact view_frame c _ (by omega)
    · exact c.slots.readable i hi
  · intro i hi
    apply blocksView_canWrite
    · intro j hj
      change (xorBufferScope base c.cpu).exclusive (atByte (atByte (wrapperReserve ready) (64 + 8 * i)) j)
      rw [reserve, atByte_add, atByte_add]
      exact view_frame c _ (by omega)
    · exact c.slots.writable i hi

private theorem view_geometry (s : CPU) (m : Arm64.Memory) :
    let normal := streamSetup s
    let view := streamSetup (s.write m)
    view.pc = normal.pc ∧ view.reg 2#5 = normal.reg 2#5 ∧ streamKey view = streamKey normal ∧
    streamNonce view = streamNonce normal ∧ streamCounter view = streamCounter normal ∧
    source view = source normal ∧ target view = target normal ∧ remainingBytes view = remainingBytes normal := by
  simp (config := {decide := true}) [streamSetup, setup_effect, streamKey, streamNonce, streamCounter, source,
    target, remainingBytes, Crypto.HMACSHA256.RISCV64.enteredFrame_reg, Crypto.HMACSHA256.RISCV64.enteredFrame_pc,
    Crypto.HMACSHA256.RISCV64.enteredFrame_sp, Crypto.HMACSHA256.RISCV64.setPC_reg,
    Crypto.RISCV64.reg_write]

private theorem view_entry {base : Addr} (c : XorBufferCall base) : XorEntry (bodyView base c.cpu) := by
  obtain ⟨pc, sp, key, nonce, counter, src, dst, count⟩ :=
    view_geometry (xorBufferState c.cpu) (blocksPermissionView (xorBufferScope base c.cpu) c.cpu.mem)
  refine ⟨c.entry.link, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_,
    c.entry.stacksKey, c.entry.stacksNonce, c.entry.stacksSource, ?_⟩
  · rw [bodyView, pc]; exact c.entry.stream.nested.aligned
  · simpa only [bodyView, key, sp] using c.entry.stream.nested.keyScratch
  · simpa only [bodyView, nonce, sp] using c.entry.stream.nested.nonceScratch
  · simpa only [bodyView, frameBase, key, sp] using c.entry.stream.nested.keyFrame
  · simpa only [bodyView, frameBase, nonce, sp] using c.entry.stream.nested.nonceFrame
  · simpa only [bodyView, counterAddress, key, sp] using c.entry.stream.nested.keyCounter
  · simpa only [bodyView, counterAddress, nonce, sp] using c.entry.stream.nested.nonceCounter
  · simpa only [bodyView, frameBase, counterAddress, src, count, sp] using c.entry.stream.sourceStable
  · simpa only [bodyView, frameBase, counterAddress, dst, count, sp] using c.entry.stream.targetStable
  · simpa only [bodyView, src, dst, count] using c.entry.stream.sourceTarget
  · simpa only [bodyView, key, dst, count] using c.entry.stream.keyTarget
  · simpa only [bodyView, nonce, dst, count] using c.entry.stream.nonceTarget
  · simpa only [bodyView, counter, count] using c.entry.counterBound
  · simpa only [bodyView, dst, count] using c.entry.savedOutside

private theorem view_grants {base : Addr} (c : XorBufferCall base) :
    StreamGrants (streamSetup (bodyView base c.cpu)) (bodyView base c.cpu).mem := by
  let ready := xorBufferState c.cpu
  let m := blocksPermissionView (xorBufferScope base c.cpu) c.cpu.mem
  let start := streamSetup ready
  obtain ⟨_, sp, key, nonce, _, sourceEq, targetEq, count⟩ := view_geometry ready m
  have whereStack : start.reg 2#5 = atByte (ready.reg 2#5 - 272#64) 96 := by
    rw [(stream_setup_registers ready).1, Crypto.HMACSHA256.RISCV64.enteredFrame_sp]
    simp only [atByte, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have whereFrame : frameBase start = ready.reg 2#5 - 272#64 := by
    rw [frameBase, whereStack]
    exact BitVec.add_sub_cancel _ _
  have whereCounter : counterAddress start = atByte (ready.reg 2#5 - 272#64) 264 := by
    rw [counterAddress, whereStack]
    exact atByte_add _ 96 168
  obtain ⟨_, _, origKey, origNonce, _, origSource, origTarget, origCount⟩ := stream_setup_registers ready
  change StreamGrants (streamSetup (ready.write m)) m
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sp]; exact c.grants.stackAlign
  · rw [key]; exact c.grants.keyAlign
  · rw [nonce]; exact c.grants.nonceAlign
  · rw [sourceEq, count]; exact c.grants.sourceAlign
  · rw [targetEq, count]; exact c.grants.targetAlign
  · rw [key]
    apply blocksView_canRead _ _ _ _ _ c.grants.keyRead
    intro i hi
    rw [origKey]
    exact .inl (.inr (.inr (.inl (.inl (caller_region_contains_offset _ c.keyExtent i hi)))))
  · rw [nonce]
    apply blocksView_canRead _ _ _ _ _ c.grants.nonceRead
    intro i hi
    rw [origNonce]
    exact .inl (.inr (.inr (.inl (.inr (.inl (caller_region_contains_offset _ c.nonceExtent i hi))))))
  · rw [frameBase, sp, ← frameBase, whereFrame]
    apply blocksView_canRead _ _ _ _ _ (by rw [← whereFrame]; exact c.grants.frameRead)
    exact fun i hi => .inr (view_frame c i (by omega))
  · rw [frameBase, sp, ← frameBase, whereFrame]
    apply blocksView_canWrite _ _ _ _ _ (by rw [← whereFrame]; exact c.grants.frameWrite)
    exact fun i hi => view_frame c i (by omega)
  · intro i hi
    rw [sp]
    apply Crypto.Poly1305.blocksView_read _ _ _ _ (c.grants.scratchRead i hi)
    rw [whereStack, atByte_add]
    exact .inr (view_frame c _ (by omega))
  · intro i hi
    rw [sp]
    apply Crypto.Poly1305.blocksView_write _ _ _ _ (c.grants.scratchWrite i hi)
    rw [whereStack, atByte_add]
    exact view_frame c _ (by omega)
  · rw [counterAddress, sp, ← counterAddress]
    apply blocksView_canRead _ _ _ _ _ c.grants.counterRead
    intro i hi
    change (xorBufferScope base c.cpu).protected (atByte (counterAddress start) i)
    rw [whereCounter, atByte_add]
    exact .inr (view_frame c _ (by omega))
  · rw [counterAddress, sp, ← counterAddress]
    apply blocksView_canWrite _ _ _ _ _ c.grants.counterWrite
    intro i hi
    change (xorBufferScope base c.cpu).exclusive (atByte (counterAddress start) i)
    rw [whereCounter, atByte_add]
    exact view_frame c _ (by omega)
  · intro i hi
    rw [count] at hi
    rw [sourceEq]
    apply Crypto.Poly1305.blocksView_read _ _ _ _ (c.grants.sourceRead i hi)
    rw [origSource]
    exact .inl (.inr (.inr (.inl (.inr (.inr (.inl
      (caller_region_contains_offset _ c.inputExtent i (by change i < (ready.reg 15#5).toNat; rw [← origCount]; exact hi))))))))
  · intro i hi
    rw [count] at hi
    rw [targetEq]
    apply Crypto.Poly1305.blocksView_write _ _ _ _ (c.grants.targetWrite i hi)
    rw [origTarget]
    exact .inr (caller_region_contains_offset _ c.outputExtent i (by change i < (ready.reg 15#5).toNat; rw [← origCount]; exact hi))

private theorem body_view_allowed {base : Addr} (c : XorBufferCall base) :
    ∀ e ∈ observations (xorWholePath c.cpu) c.cpu, ∀ a ∈ e, CallAccess (xorBufferScope base c.cpu) (memoryEvent a) := by
  let view := c.cpu.write (blocksPermissionView (xorBufferScope base c.cpu) c.cpu.mem)
  have ready : xorBufferState view = bodyView base c.cpu := by
    simp [view, bodyView, xorBufferState, Crypto.RISCV64.CPU.write, CPU.put, Crypto.HMACSHA256.RISCV64.setPC,
      Arm64.Memory.read32, xorCounterAddress, xorCountAddress, CPU.reg, Crypto.Poly1305.blocksView_read8]
  have bodyEntry : XorEntry (xorBufferState view) := by
    rw [ready]
    exact view_entry c
  have loaded : loadedLinked base view := by
    rcases c.code with ⟨block, wrapper⟩
    constructor
    · intro i h
      exact (congrArg UInt8.ofBitVec (Crypto.Poly1305.blocksView_read8 _ _ _)).trans (block i h)
    · intro i h
      exact (congrArg UInt8.ofBitVec (Crypto.Poly1305.blocksView_read8 _ _ _)).trans (wrapper i h)
  have block : view.mem.canExec base blockSize = true :=
    blocksView_exec _ _ _ _ (block_owned c) c.blockExec
  have wrapper : view.mem.canExec (atByte base xorOffset) xorSize = true :=
    blocksView_exec _ _ _ _ (wrapper_owned c) c.xorExec
  have front := linked_fragment xor_prefix_decoded (show view.pc = _ from c.pc)
  rw [xor_prefix_effect] at front
  have next : (xorBufferState view).pc = atByte base xorBodyOffset := by rw [ready]; exact body_pc c
  have serial := (front.append (xor_path _ bodyEntry c.aligned next)).replay loaded c.aligned block wrapper (by
    rw [data_observations_append, xor_prefix_effect]
    intro a h
    rcases List.mem_append.mp h with seen | seen
    · rw [xor_prefix_data] at seen
      simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
      rcases seen with rfl | rfl
      · change (((xorCounterAddress c.cpu).toNat % 4 == 0) && view.mem.canRead (xorCounterAddress c.cpu) 4) = true
        simp only [counter_aligned c, beq_self_eq_true, Bool.true_and]
        exact view_read (scope := xorBufferScope base c.cpu) c.counterExtent (fun p h => .inl (.inl h)) c.counterRead
      · change (((xorCountAddress c.cpu).toNat % 8 == 0) && view.mem.canRead (xorCountAddress c.cpu) 8) = true
        simp only [count_aligned c, beq_self_eq_true, Bool.true_and]
        exact view_read (scope := xorBufferScope base c.cpu) c.countExtent (fun p h => .inl (.inr (.inl h))) c.countRead
    · exact xor_data_granted _ bodyEntry (ready.symm ▸ view_slots c) (ready.symm ▸ view_grants c)
        c.aligned next block a seen)
  have sameBody : SameXorInputs (xorBufferState c.cpu) (xorBufferState view) := by
    rw [ready]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have traces : observations (xorWholePath c.cpu) c.cpu =
      observations (xorWholePath view) view := by
    simp only [xorWholePath, observations_concat, xor_prefix_effect, prefix_trace]
    rw [xor_public_trace sameBody c.entry bodyEntry (body_pc c) c.aligned]
    rfl
  rw [traces]
  exact serial.borrowed_accesses blocksView_rv


theorem xor_buffer_serial_frame {base : Addr} (c : XorBufferCall base) (p : Addr)
    (frame : ¬(xorFrameRegion (xorBufferState c.cpu)).Contains p)
    (target : ¬(xorOutputRegion (xorBufferState c.cpu)).Contains p) :
    (runXor (xorBufferState c.cpu)).mem.cells p = c.cpu.mem.cells p :=
  (xor_serial _ c.entry).exterior p
    (caller_outside_delta _ c.frameExtent p frame)
    (caller_outside_delta _ c.outputExtent p target)

structure XorBufferCall.Environment {base : Addr} (c : XorBufferCall base) where
  schedule : MemorySchedule (xorBufferScope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick s, EnvironmentAccess (xorBufferScope base c.cpu) (event tick s)

structure XorBufferResult {base : Addr} (c : XorBufferCall base) (out : CPU) : Prop where
  output : Crypto.Reference.chacha20Xor (readBytes c.cpu.mem (c.cpu.reg 10#5) 32)
    (UInt32.ofBitVec (c.cpu.mem.read32 (xorCounterAddress c.cpu))) (readBytes c.cpu.mem (c.cpu.reg 11#5) 12)
    (buffer c.cpu.mem (c.cpu.reg 13#5) (c.cpu.mem.read64 (xorCountAddress c.cpu)).toNat) =
      .ok (buffer out.mem (c.cpu.reg 15#5) (c.cpu.mem.read64 (xorCountAddress c.cpu)).toNat)
  status : out.reg 10#5 = 0#64
  returns : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  globalPointer : out.reg 3#5 = c.cpu.reg 3#5
  threadPointer : out.reg 4#5 = c.cpu.reg 4#5
  readonly : ∀ p, (xorBufferScope base c.cpu).shared p → out.mem.cells p = c.cpu.mem.cells p

private theorem buffer_saved (s : CPU) (i : Fin 13) :
    (xorBufferState s).reg (frameSlot i.val).register = s.reg (frameSlot i.val).register := by
  have fixed : ∀ j : Fin 13, let r := (frameSlot j.val).register.toNat
      12 ≠ r ∧ 5 ≠ r ∧ 14 ≠ r ∧ 15 ≠ r := by decide +kernel
  obtain ⟨a, b, c, d⟩ := fixed i
  simp [xorBufferState, Crypto.HMACSHA256.RISCV64.setPC, CPU.reg, CPU.put, Vector.getElem_set,
    a, b, c, d]

theorem xor_buffer_bound (s : CPU) : (xorWholePath s).length ≤
    45 + 1901 * (((s.mem.read64 (xorCountAddress s)).toNat + 63) / 64) := by
  have bound := xor_path_bound (xorBufferState s)
  rw [(buffer_registers s).2.2.2.2.2] at bound
  simp only [xorWholePath, List.length_append, show xorPrefix.length = 4 by decide]
  omega

attribute [local irreducible] runXor xorPath

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8500000 in
theorem xor_buffer_schedule {base : Addr} (c : XorBufferCall base) (env : c.Environment) :
    ∃ out, ScheduledLinkedExecution base env.schedule 0 c.cpu (xorWholePath c.cpu)
      (observations (xorWholePath c.cpu) c.cpu) out ∧ XorBufferResult c out ∧
      ∀ e ∈ observations (xorWholePath c.cpu) c.cpu, ∀ a ∈ e, CallAccess (xorBufferScope base c.cpu) (memoryEvent a) := by
  let ready := xorBufferState c.cpu
  let done := runXor ready
  have serial := xor_buffer_replay c
  have owns := body_view_allowed c
  obtain ⟨out, scheduled, same⟩ := serial.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e he a ha => within_scope (owns e he a ha)) (block_owned c) (wrapper_owned c)
  have result := xor_serial ready c.entry
  have reg (r : Reg) : out.reg r = done.reg r := by
    simp only [CPU.reg, done, ready, same.registers]
  have unchanged : ready.reg 1#5 = c.cpu.reg 1#5 ∧ ready.reg 2#5 = c.cpu.reg 2#5 ∧
      ready.reg 3#5 = c.cpu.reg 3#5 ∧ ready.reg 4#5 = c.cpu.reg 4#5 := by
    simp (config := {decide := true}) [ready, xorBufferState, Crypto.HMACSHA256.RISCV64.setPC,
      CPU.reg, CPU.put, Vector.getElem_set]
  have sameMemory : ready.mem = c.cpu.mem := rfl
  have ⟨gp, tp⟩ := (xor_replay ready c.entry c.slots c.grants c.aligned (body_pc c) c.code c.blockExec c.xorExec).keeps_platform
  obtain ⟨key, nonce, counter, source, target, count⟩ := buffer_registers c.cpu
  change ready.reg 10#5 = _ at key
  change ready.reg 11#5 = _ at nonce
  change (ready.reg 12#5).setWidth 32 = _ at counter
  change ready.reg 13#5 = _ at source
  change ready.reg 14#5 = _ at target
  change ready.reg 15#5 = _ at count
  have value : readBytes done.mem (ready.reg 14#5) (ready.reg 15#5).toNat =
      readBytes out.mem (ready.reg 14#5) (ready.reg 15#5).toNat := by
    apply Vector.ext
    intro i hi
    have cell := same.memory _ (.inr (.inr (caller_region_contains_offset _ c.outputExtent i hi)))
    change done.mem.cells (ready.reg 14#5 + BitVec.ofNat 64 i) =
      out.mem.cells (ready.reg 14#5 + BitVec.ofNat 64 i) at cell
    simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8, cell]
  refine ⟨out, scheduled, ⟨?_, (reg _).trans result.status, same.pc.symm.trans (result.returns.trans unchanged.1),
    (reg _).trans (result.stack.trans unchanged.2.1), fun i => (reg _).trans ((result.saved i).trans (buffer_saved c.cpu i)),
    (reg _).trans (gp.trans unchanged.2.2.1), (reg _).trans (tp.trans unchanged.2.2.2), ?_⟩, owns⟩
  · have reference := result.reference
    change _ = Except.ok (buffer done.mem (ready.reg 14#5) (ready.reg 15#5).toNat) at reference
    unfold buffer at reference ⊢
    rw [value, key, nonce, counter, source, target, count, sameMemory] at reference
    exact reference
  · intro p held
    have away : ¬(xorBufferScope base c.cpu).exclusive p := fun h => c.separation p h held
    exact (same.memory p (.inl held)).symm.trans
      (result.exterior p (caller_outside_delta _ c.frameExtent p (fun h => away (.inl h)))
        (caller_outside_delta _ c.outputExtent p (fun h => away (.inr h))))

def xorBufferSpecification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := XorBufferCall
  Environment := XorBufferCall.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => xorBufferScope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess := fun env => env.event
  permittedEnvironment := fun env => env.permitted
  result := XorBufferResult
  stepBound := fun c => 45 + 1901 * (((c.cpu.mem.read64 (xorCountAddress c.cpu)).toNat + 63) / 64)
  scheduled := fun {base} c env events out => ScheduledLinkedExecution base env.schedule 0 c.cpu (xorWholePath c.cpu) events out
  costed := fun {base} c env _ events out cost =>
    ScheduledLinkedExecution base env.schedule 0 c.cpu (xorWholePath c.cpu) events out ∧ cost = events.length
  samePublic a b := SameXorBuffers a.cpu b.cpu

namespace chacha20_xor

theorem symbolicEqual : Stateless.Equal xorBufferSpecification.requirements := by
  refine xorBufferSpecification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨out, run, result, allowed⟩ := xor_buffer_schedule c env
    refine ⟨out, _, run, (xor_buffer_replay c).event_count.le.trans (xor_buffer_bound c.cpu), result, ?_⟩
    intro event visited access appears
    obtain ⟨a, member, rfl⟩ := List.mem_map.mp appears
    exact allowed event visited a member
  · intro base a b envA envB same _
    obtain ⟨outA, runA, _, _⟩ := xor_buffer_schedule a envA
    obtain ⟨outB, runB, _, _⟩ := xor_buffer_schedule b envB
    have trace := xor_buffer_trace (a := a) (b := b) same
    rw [← trace] at runB
    exact ⟨outA, outB, _, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩
  · intro base c env profile events out cost execution
    exact execution.1

/-- Live Sail machine and board constraints for each scheduled memory snapshot. -/
structure SailEnvironment {base : Addr} (call : XorBufferCall base) where
  legacy : call.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine call.cpu
  placement : SailLinkedPlacement base call.cpu.mem
  codeExecutable : ∀ tick cpu address n, cpu.mem.canExec address n = true →
    (address, n) ∈ [(base, Crypto.Keccak256.byteLength blockInstructions + 2),
      (atByte base xorOffset, Crypto.Keccak256.byteLength xorInstructions + 2)] →
    (legacy.schedule.advance tick cpu).canExec address n = true
  ram : ∀ p, (xorBufferScope base call.cpu).protected p → RAMWindow p 1


def sailTransfer : SailTransfer xorBufferSpecification where
  Environment := SailEnvironment
  lower env := env.legacy
  execution := fun {_base} {call} env events out actual =>
    OpSchedule chachaInstruction Op.width Op.step Op.accesses env.legacy.schedule 0 env.machine
      call.cpu events actual out ∧ StateAgrees actual out ∧ SystemRegistersAgree env.machine actual
  realize := by
    intro base call env events out path
    have certify (m : Machine) (idx : Nat) (profile : DecodeProfile m)
        (hi : idx < blockInstructions.length) :
        ChunkImageDecodeAt chachaInstruction decodeChunk blockInstructions m idx := by
      apply chacha20blockDecodeAtStarts m profile idx
      rw [← Option.some.inj chacha20blockDecodeStartsComplete]
      exact List.mem_range.mpr hi
    have certifyXor (m : Machine) (idx : Nat) (profile : DecodeProfile m)
        (hi : idx < xorInstructions.length) :
        ChunkImageDecodeAt chachaInstruction decodeChunk xorInstructions m idx := by
      apply chacha20xorDecodeAtStarts m profile idx
      rw [← Option.some.inj chacha20xorDecodeStartsComplete]
      exact List.mem_range.mpr hi
    have valid : ((blockInstructions ++ xorInstructions).all fun bytes => (decodeChunk bytes).any validChaCha) = true := by
      decide +kernel
    obtain ⟨_, checked, _, allowed⟩ := xor_buffer_schedule call env.legacy
    have observed := ScheduledLinkedExecution.events_eq path checked
    have blockLength : Crypto.Keccak256.byteLength blockInstructions = blockSize := by decide +kernel
    have xorLength : Crypto.Keccak256.byteLength xorInstructions = xorSize := by decide +kernel
    have block (i : Nat) (fit : i < Crypto.Keccak256.byteLength blockInstructions) :=
      block_owned call i (blockLength ▸ fit)
    have wrapper (i : Nat) (fit : i < Crypto.Keccak256.byteLength xorInstructions) :=
      wrapper_owned call i (xorLength ▸ fit)
    have facts := ScheduledLinkedExecution.placement path call.code env.placement block wrapper env.codeExecutable (by
      intro e he a ha kind
      exact data_window_of_scope (allowed e (observed ▸ he) a ha) env.ram kind)
    obtain ⟨actual, run, final, system⟩ :=
      ScheduledLinkedExecution.to_sail path facts valid certify certifyXor env.board env.initial
    exact ⟨actual, run, final, system⟩

def requirements : Stateless.Requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal symbolicEqual (fun _ => ()) (fun timed => timed.1)


end chacha20_xor
end Crypto.ChaCha20.RISCV64
