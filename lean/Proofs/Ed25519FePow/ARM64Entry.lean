import Proofs.Ed25519FePow.ARM64Contract
import Proofs.Ed25519PublicKey.ARM64CallerSaveTrace
import Proofs.Ed25519PublicKey.ARM64PowerSeed
import Proofs.Ed25519PublicKey.ARM64LinkedGrantsCore

namespace Crypto.Ed25519.FePow.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded caller_outside_delta caller_region_contains_offset caller_region_read caller_region_write)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.Ed25519.PublicKey.ARM64
  (LinkedPath PowerSeedAccess callerEnter_tracePublic fieldAt fieldProgram powerSeed_memory powerSeedSource
    powerStoreWords_outside)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameMem writeWords_outside)
open Crypto.Poly1305.ARM64 (enter_caller run_append)
open Crypto.X25519.Mul.ARM64 (scratch)
open EthLib.Base.ByteOrder (ofLE)

private def seedPointers : List Instr :=
  [.logicalShift .W64 .ORR .x19 .xzr .x2 .LSL 0, .logicalShift .W64 .ORR .x21 .xzr .x1 .LSL 0]

private def seedInput : List Instr :=
  [.ldp .W64 false .x9 .x10 (.Offset .x0 0), .ldp .W64 false .x11 .x12 (.Offset .x0 16#64),
    .stp .W64 .x9 .x10 (.Offset .sp 0), .stp .W64 .x11 .x12 (.Offset .sp 16#64)]

private def seedAccumulator : List Instr :=
  [.moveWide .W64 .MOVZ .x9 1#16 0, .stp .W64 .x9 .xzr (.Offset .sp 32#64),
    .stp .W64 .xzr .xzr (.Offset .sp 48#64)]

private def seedCounter : List Instr := [.moveWide .W64 .MOVZ .x20 254#16 0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem input_control (s : State) (access : PowerSeedAccess s true) :
    let out := runDecoded seedInput s
    out.status = s.status ∧ out.pc = s.pc + 16#64 ∧ out.sp = s.sp := by
  have r0 := access.read 0
  have r1 := access.read 1
  have r2 := access.read 2
  have r3 := access.read 3
  have w0 := access.write 0
  have w1 := access.write 1
  have w2 := access.write 2
  have w3 := access.write 3
  have aligned := access.aligned
  unfold State.spAligned at aligned
  simp (config := {decide := true}) [powerSeedSource, State.readReg64, RegFile.read]
    at r0 r1 r2 r3 w0 w1 w2 w3
  simp (config := {decide := true}) [seedInput, runDecoded, execInstWithSvc, execLdp, execStp,
    evalAddrMode, State.spAligned, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    State.readReg64, State.writeReg64, State.writeReg, State.readReg, State.setMem, State.advancePC,
    RegFile.read, RegFile.write, Memory.readSized, Memory.writeSized, aligned, r0, r1, r2, r3,
    w0, w1, w2, w3, BitVec.add_assoc]

private theorem seedAccumulator_write (s : State) (access : PowerSeedAccess s true) (i : Fin 8) :
    (runDecoded seedInput s).mem.canWrite ((runDecoded seedInput s).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [show (runDecoded seedInput s).sp = s.sp from (input_control s access).2.2]
  exact Crypto.Ed25519.PublicKey.ARM64.decoded_keepsWritable seedInput s _ _ (by decide +kernel) (access.write i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem accumulator_control (s : State) (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite (s.sp + 32#64) 8 = true) (w1 : s.mem.canWrite (s.sp + 40#64) 8 = true)
    (w2 : s.mem.canWrite (s.sp + 48#64) 8 = true) (w3 : s.mem.canWrite (s.sp + 56#64) 8 = true) :
    let out := runDecoded seedAccumulator s
    out.status = s.status ∧ out.pc = s.pc + 12#64 := by
  unfold State.spAligned at aligned
  simp (config := {decide := true}) [seedAccumulator, runDecoded, execInstWithSvc, execMoveWide,
    execStp, evalAddrMode, State.spAligned, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    State.readReg64, State.writeReg64, State.writeReg, State.readReg, State.setMem, State.advancePC,
    RegFile.read, RegFile.write, Memory.writeSized, aligned, w0, w1, w2, w3, BitVec.add_assoc]

private theorem pointers_pc (s : State) : (runDecoded seedPointers s).pc = s.pc + 8#64 := by
  change s.pc + 4#64 + 4#64 = _
  rw [BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
private theorem setup_control (s : State) (access : PowerSeedAccess s true) :
    let out := runDecoded powerSetup s
    out.status = s.status ∧ out.pc = s.pc + 40#64 ∧ out.readReg64 .x20 = 254#64 ∧
      out.readReg64 .x21 = s.readReg64 .x1 ∧ out.readReg64 .x19 = s.readReg64 .x2 := by
  let moved := runDecoded seedPointers s
  let copied := runDecoded seedInput moved
  let acc := runDecoded seedAccumulator copied
  let done := runDecoded seedCounter acc
  have shape : powerSetup = seedPointers ++ seedInput ++ seedAccumulator ++ seedCounter := rfl
  have movedAccess : PowerSeedAccess moved true := ⟨access.aligned, access.read, access.write⟩
  have input := input_control moved movedAccess
  have loc := seedAccumulator_write moved movedAccess
  have align : copied.spAligned = true := by
    unfold State.spAligned
    rw [show copied.sp = moved.sp from input.2.2]
    exact access.aligned
  have seeded := accumulator_control copied align (loc 4) (loc 5) (loc 6) (loc 7)
  have regFrame := decoded_register_frame (fun r => r == 19 || r == 21)
    (seedInput ++ seedAccumulator ++ seedCounter) moved (by decide +kernel)
  have keep (r : BitVec 5) (ok : r.toNat == 19 || r.toNat == 21) :
      done.readReg64 (.gpr r) = moved.readReg64 (.gpr r) := by
    simpa only [run_append] using regFrame.regs r ok
  have ptrs : moved.readReg64 .x21 = s.readReg64 .x1 ∧ moved.readReg64 .x19 = s.readReg64 .x2 := by
    simp (config := {decide := true}) [moved, seedPointers, runDecoded, execInstWithSvc,
      execLogicalShift, evalLogical, shiftVal, shift64, State.readReg64, State.writeReg64, State.writeReg,
      State.readReg, State.advancePC, RegFile.read, RegFile.write]
  rw [shape]
  simp only [run_append]
  change done.status = s.status ∧ done.pc = s.pc + 40#64 ∧ done.readReg64 .x20 = 254#64 ∧
    done.readReg64 .x21 = s.readReg64 .x1 ∧ done.readReg64 .x19 = s.readReg64 .x2
  refine ⟨seeded.1.trans input.1, ?_, rfl, (keep 21 (by decide)).trans ptrs.1, (keep 19 (by decide)).trans ptrs.2⟩
  change acc.pc + 4#64 = _
  rw [show acc.pc = _ from seeded.2, show copied.pc = _ from input.2.1,
    show moved.pc = _ from pointers_pc s, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
  rfl

private theorem save_control (s : State) (access : SetupAccess s) :
    (powerSaved s).pc = s.pc + 32#64 ∧ (powerSaved s).status = s.status := by
  unfold powerSaved powerSave
  rw [enter_caller s 64#12 access.save.aligned access.save.frameAligned access.save.write]
  refine ⟨?_, rfl⟩
  change s.pc + 28#64 + 4#64 = s.pc + 32#64
  simp only [BitVec.add_assoc]
  rfl

structure Started (base : Word) (s : State) : Prop where
  loop : LoopStart base (powerEntered s)
  cursor : (powerEntered s).readReg64 .x20 = 254#64
  table : (powerEntered s).readReg64 .x21 = s.readReg64 .x1
  output : (powerEntered s).readReg64 .x19 = s.readReg64 .x2
  stack : (powerEntered s).sp = s.sp - 160#64
  path : LinkedPath s (powerEntered s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem enter {base : Word} (call : Invocation base) : Started base call.cpu := by
  let s := call.cpu
  have access := call.setupAccess
  have grants := seed_grants s access
  have save := save_control s access
  have savePC := save.1.trans (congrArg (· + 32#64) call.entry)
  have savedLive := save.2.trans call.live
  have savePath := PowerPath.fragment power_decodes.1 (by simpa using call.entry) call.code savedLive
  have body := setup_control (powerSaved s) grants
  have live := body.1.trans savedLive
  have setupPath := PowerPath.fragment power_decodes.2.1 savePC (savePath.keepCode call.code) live
  have path := savePath.linked.trans setupPath.linked
  obtain ⟨events, native⟩ := path
  have sp : (powerEntered s).sp = s.sp - 160#64 :=
    (powerSeed_memory true (powerSaved s) grants).1.trans (save_frame s access.save).1
  have pc : (powerEntered s).pc = base + 72#64 := by
    rw [show (powerEntered s).pc = _ from body.2.1, savePC, BitVec.add_assoc]
    rfl
  have source := (decoded_register_frame (· == 1) powerSave s (by decide +kernel)).regs 1 (by decide)
  have output := (decoded_register_frame (· == 2) powerSave s (by decide +kernel)).regs 2 (by decide)
  have localBase : (powerEntered s).sp = (stackRegion s).base + 64#64 := by
    rw [sp]
    change s.sp - 160#64 = s.sp - 224#64 + 64#64
    have cut : (224#64 : Word) = 160#64 + 64#64 := rfl
    rw [cut, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have localAcc : (powerEntered s).sp + 32#64 = (stackRegion s).base + 96#64 := by
    rw [localBase, BitVec.add_assoc]
    rfl
  have localScratch : scratch (powerEntered s) = (stackRegion s).base := by
    unfold scratch
    rw [localBase]
    exact BitVec.add_sub_cancel _ _
  have slots : FieldSlots (powerEntered s) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold State.spAligned
      rw [sp, ← (save_frame s access.save).1]
      exact grants.aligned
    · intro i
      rw [localBase, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply native.keepsReadable
      exact caller_region_read _ _ call.stack_valid call.stackRead _ _ (by
        change 64 + i.val * 8 + 8 ≤ 224
        have := i.isLt
        omega)
    · intro i
      rw [localAcc, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply native.keepsReadable
      exact caller_region_read _ _ call.stack_valid call.stackRead _ _ (by
        change 96 + i.val * 8 + 8 ≤ 224
        have := i.isLt
        omega)
    · intro i
      rw [localAcc, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply native.keepsWritable
      exact caller_region_write _ _ call.stack_valid call.stackWrite _ _ (by
        change 96 + i.val * 8 + 8 ≤ 224
        have := i.isLt
        omega)
    · intro i
      rw [localScratch]
      apply native.keepsReadable
      exact caller_region_read _ _ call.stack_valid call.stackRead _ _ (by
        change i.val * 8 + 8 ≤ 224
        have := i.isLt
        omega)
    · intro i
      rw [localScratch]
      apply native.keepsWritable
      exact caller_region_write _ _ call.stack_valid call.stackWrite _ _ (by
        change i.val * 8 + 8 ≤ 224
        have := i.isLt
        omega)
  exact ⟨⟨pc, live, native.keepsCode call.code, native.keepsCode call.multiplier, slots⟩,
    body.2.2.1, body.2.2.2.1.trans source, body.2.2.2.2.trans output, sp, ⟨events, native⟩⟩

private theorem outside_stack_slice {base p : Word} (call : Invocation base)
    (outside : ¬(stackRegion call.cpu).Contains p) (offset count : Nat)
    (nonempty : 0 < count) (room : offset + count ≤ 224) :
    count ≤ (p - ((stackRegion call.cpu).base + BitVec.ofNat 64 offset)).toNat := by
  let stack := stackRegion call.cpu
  let start := stack.base + BitVec.ofNat 64 offset
  let slice : Region := ⟨start, count⟩
  have extent : stack.base.toNat + 224 ≤ 2 ^ 64 := call.stack_valid
  have offsetFits : offset < 2 ^ 64 := by omega
  have startFits : stack.base.toNat + offset < 2 ^ 64 := by omega
  have address : start.toNat = stack.base.toNat + offset := by
    simp only [start, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offsetFits,
      Nat.mod_eq_of_lt startFits]
  have valid : slice.Valid := by
    change start.toNat + count ≤ 2 ^ 64
    rw [address]
    omega
  apply caller_outside_delta slice valid
  intro member
  apply outside
  change stack.base.toNat ≤ p.toNat ∧ p.toNat < stack.base.toNat + 224
  change start.toNat ≤ p.toNat ∧ p.toNat < start.toNat + count at member
  rw [address] at member
  omega

theorem stack_pointer (s : State) (offset distance : Nat) (sum : offset + distance = 224) :
    (stackRegion s).base + BitVec.ofNat 64 offset = s.sp - BitVec.ofNat 64 distance := by
  change s.sp - 224#64 + BitVec.ofNat 64 offset = _
  have total : (224#64 : Word) = BitVec.ofNat 64 distance + BitVec.ofNat 64 offset := by
    rw [← BitVec.ofNat_add, Nat.add_comm, sum]
  rw [total, ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem exponent_outside_stack {base : Word} (call : Invocation base) (i : Fin 32) :
    ¬(stackRegion call.cpu).Contains (call.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val) := by
  intro hit
  exact call.stackExponent _ ⟨hit, caller_region_contains_offset _ call.exponentExtent _ i.isLt⟩

theorem entered_table {base : Word} (call : Invocation base) (start : Started base call.cpu) :
    ExponentTable (call.cpu.readReg64 .x1)
      (ofLE (fieldAt call.cpu (call.cpu.readReg64 .x1))) (powerEntered call.cpu) := by
  apply call.table.transport start.path
  intro i
  let s := call.cpu
  let p := s.readReg64 .x1 + BitVec.ofNat 64 i.val
  have outside := exponent_outside_stack call i
  have saveOutside := outside_stack_slice call outside 128 96 (by decide) (by decide)
  rw [stack_pointer s 128 96 (by decide)] at saveOutside
  have baseOutside := outside_stack_slice call outside 64 32 (by decide) (by decide)
  rw [stack_pointer s 64 160 (by decide)] at baseOutside
  have accOutside := outside_stack_slice call outside 96 32 (by decide) (by decide)
  have saved := save_frame s call.setupAccess.save
  have acc : (powerSaved s).sp + 32#64 = (stackRegion s).base + 96#64 := by
    rw [saved.1, ← stack_pointer s 64 160 (by decide), BitVec.add_assoc]
    rfl
  rw [← acc] at accOutside
  have mem := (powerSeed_memory true (powerSaved s) (seed_grants s call.setupAccess)).2
  change (powerEntered s).mem.cells p = s.mem.cells p
  rw [show (powerEntered s).mem = _ from mem]
  rw [powerStoreWords_outside _ _ _ _ accOutside, powerStoreWords_outside _ _ _ _ (by rw [saved.1]; exact baseOutside)]
  rw [saved.2, frameMem]
  exact writeWords_outside _ _ _ _ _ saveOutside

theorem entered_table_apart {base : Word} (call : Invocation base) (start : Started base call.cpu) :
    TableApart (call.cpu.readReg64 .x1) (powerEntered call.cpu).sp := by
  intro i
  have outside := exponent_outside_stack call i
  have acc := outside_stack_slice call outside 96 32 (by decide) (by decide)
  have scratchGap := outside_stack_slice call outside 0 64 (by decide) (by decide)
  have localBase : (powerEntered call.cpu).sp = (stackRegion call.cpu).base + 64#64 := by
    rw [start.stack, stack_pointer call.cpu 64 160 (by decide)]
  have localAcc : (powerEntered call.cpu).sp + 32#64 = (stackRegion call.cpu).base + 96#64 := by
    rw [localBase, BitVec.add_assoc]
    rfl
  have localScratch : (powerEntered call.cpu).sp - 64#64 = (stackRegion call.cpu).base := by
    rw [localBase]
    exact BitVec.add_sub_cancel _ _
  rw [localAcc, localScratch]
  exact ⟨acc, by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using scratchGap⟩

theorem entered_loop_table {base : Word} (call : Invocation base) (start : Started base call.cpu) :
    ExponentTable ((powerEntered call.cpu).readReg64 .x21)
      (ofLE (fieldAt call.cpu (call.cpu.readReg64 .x1))) (powerEntered call.cpu) :=
  (congrArg (fun address => ExponentTable address (ofLE (fieldAt call.cpu (call.cpu.readReg64 .x1)))
    (powerEntered call.cpu)) start.table).mpr (entered_table call start)

theorem entered_loop_apart {base : Word} (call : Invocation base) (start : Started base call.cpu) :
    TableApart ((powerEntered call.cpu).readReg64 .x21) (powerEntered call.cpu).sp :=
  (congrArg (fun address => TableApart address (powerEntered call.cpu).sp) start.table).mpr
    (entered_table_apart call start)

private def inputEvents (pc sp src : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, [⟨false, src, 8⟩, ⟨false, src + 8#64, 8⟩]⟩,
    ⟨pc + 4#64, pc + 8#64, sp, sp, [⟨false, src + 16#64, 8⟩, ⟨false, src + 24#64, 8⟩]⟩,
    ⟨pc + 8#64, pc + 12#64, sp, sp, [⟨true, sp, 8⟩, ⟨true, sp + 8#64, 8⟩]⟩,
    ⟨pc + 12#64, pc + 16#64, sp, sp, [⟨true, sp + 16#64, 8⟩, ⟨true, sp + 24#64, 8⟩]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem input_observes (s : State) (access : PowerSeedAccess s true) :
    decodedEvents seedInput s = inputEvents s.pc s.sp (s.readReg64 .x0) := by
  have r0 := access.read 0
  have r1 := access.read 1
  have r2 := access.read 2
  have r3 := access.read 3
  have w0 := access.write 0
  have w1 := access.write 1
  have w2 := access.write 2
  have w3 := access.write 3
  have aligned := access.aligned
  unfold State.spAligned at aligned
  simp (config := {decide := true}) [powerSeedSource, State.readReg64, RegFile.read]
    at r0 r1 r2 r3 w0 w1 w2 w3
  simp (config := {decide := true}) [seedInput, inputEvents, decodedEvents, instructionObservation, dataAccesses,
    execInstWithSvc, execLdp, execStp, evalAddrMode, State.spAligned, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.readReg64, State.writeReg64, State.writeReg, State.readReg, State.setMem,
    State.advancePC, RegFile.read, RegFile.write, Memory.readSized, Memory.writeSized, aligned, r0, r1, r2, r3,
    w0, w1, w2, w3, BitVec.add_assoc]

private def accumulatorEvents (pc sp : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩,
    ⟨pc + 4#64, pc + 8#64, sp, sp, [⟨true, sp + 32#64, 8⟩, ⟨true, sp + 40#64, 8⟩]⟩,
    ⟨pc + 8#64, pc + 12#64, sp, sp, [⟨true, sp + 48#64, 8⟩, ⟨true, sp + 56#64, 8⟩]⟩,
    ⟨pc + 12#64, pc + 16#64, sp, sp, []⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem accumulator_observes (s : State) (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite (s.sp + 32#64) 8 = true) (w1 : s.mem.canWrite (s.sp + 40#64) 8 = true)
    (w2 : s.mem.canWrite (s.sp + 48#64) 8 = true) (w3 : s.mem.canWrite (s.sp + 56#64) 8 = true) :
    decodedEvents (seedAccumulator ++ seedCounter) s = accumulatorEvents s.pc s.sp := by
  unfold State.spAligned at aligned
  simp (config := {decide := true}) [seedAccumulator, seedCounter, accumulatorEvents, decodedEvents,
    instructionObservation, dataAccesses, execInstWithSvc, execMoveWide, execStp, evalAddrMode,
    State.spAligned, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64,
    State.writeReg64, State.writeReg, State.readReg, State.setMem, State.advancePC, RegFile.read,
    RegFile.write, Memory.writeSized, aligned, w0, w1, w2, w3, BitVec.add_assoc]

private def pointerEvents (pc sp : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩, ⟨pc + 4#64, pc + 4#64 + 4#64, sp, sp, []⟩]

private theorem setup_events (s : State) (access : PowerSeedAccess s true) :
    decodedEvents powerSetup s =
      pointerEvents s.pc s.sp ++ inputEvents (s.pc + 8#64) s.sp (s.readReg64 .x0) ++
        accumulatorEvents (s.pc + 24#64) s.sp := by
  let moved := runDecoded seedPointers s
  let copied := runDecoded seedInput moved
  have shape : powerSetup = seedPointers ++ seedInput ++ (seedAccumulator ++ seedCounter) := rfl
  have movedAccess : PowerSeedAccess moved true := ⟨access.aligned, access.read, access.write⟩
  have input := input_control moved movedAccess
  have copiedAlign : copied.spAligned = true := by
    unfold State.spAligned
    rw [show copied.sp = moved.sp from input.2.2]
    exact access.aligned
  have w := seedAccumulator_write moved movedAccess
  have seed := accumulator_observes copied copiedAlign (w 4) (w 5) (w 6) (w 7)
  rw [shape, decodedEvents_append, decodedEvents_append]
  change decodedEvents seedPointers s ++ decodedEvents seedInput moved ++
    decodedEvents (seedAccumulator ++ seedCounter) copied = _
  rw [input_observes moved movedAccess, seed, show copied.pc = _ from input.2.1,
    show moved.pc = _ from pointers_pc s, show copied.sp = moved.sp from input.2.2, BitVec.add_assoc]
  rfl

theorem entry_observations {base : Word} {a b : Invocation base} (same : SamePublic a b) :
    decodedEvents powerSave a.cpu ++ decodedEvents powerSetup (powerSaved a.cpu) =
      decodedEvents powerSave b.cpu ++ decodedEvents powerSetup (powerSaved b.cpu) := by
  have aAccess := a.setupAccess
  have bAccess := b.setupAccess
  have pc : a.cpu.pc = b.cpu.pc := a.entry.trans b.entry.symm
  have save := callerEnter_tracePublic 64 pc same.stack aAccess.save.aligned bAccess.save.aligned
    aAccess.save.frameAligned bAccess.save.frameAligned aAccess.save.write bAccess.save.write
  have aControl := save_control a.cpu aAccess
  have bControl := save_control b.cpu bAccess
  have sPC := aControl.1.trans ((congrArg (· + 32#64) pc).trans bControl.1.symm)
  have sSP := (save_frame _ aAccess.save).1.trans
    ((congrArg (· - 160#64) same.stack).trans (save_frame _ bAccess.save).1.symm)
  have sInput := (save_source a.cpu).trans (same.inputPointer.trans (save_source b.cpu).symm)
  have saved : decodedEvents powerSave a.cpu = decodedEvents powerSave b.cpu := save
  rw [saved, setup_events _ (seed_grants _ aAccess), setup_events _ (seed_grants _ bAccess), sPC, sSP, sInput]

theorem entry_placement {base : Word} (call : Invocation base) :
    (powerSaved call.cpu).pc = base + 32#64 ∧ (powerSaved call.cpu).status = .Running := by
  have state := save_control call.cpu call.setupAccess
  exact ⟨state.1.trans (congrArg (· + 32#64) call.entry), state.2.trans call.live⟩

end Crypto.Ed25519.FePow.ARM64
