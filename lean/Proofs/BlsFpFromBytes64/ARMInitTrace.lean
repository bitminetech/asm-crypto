import Proofs.BlsFpFromBytes64.ARMInitial
import Proofs.BlsFpFromBytes64.ARMTraceSequence
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsFpFromBytes64.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (subImm callerEnter)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append save_code_events frameEnterEvents
  enter_code enteredState saveCode)
open Crypto.AES128CTR.ARM64 (PublicRegisters needsFlags)

structure SamePublic (s t : State) : Prop where
  pc : s.pc = t.pc
  stack : s.sp = t.sp
  source : s.readReg64 .x1 = t.readReg64 .x1
  destination : s.readReg64 .x0 = t.readReg64 .x0
  link : s.readReg64 .lr = t.readReg64 .lr

private def quiet (pc sp : Word) : InstructionObservation :=
  ⟨pc, pc + 4#64, sp, sp, []⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private theorem reserve_trace (s : State) :
    decodedEvents [subImm .sp .sp 144, move .x19 .x0, move .x20 .x1] s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp - 144#64, []⟩,
       quiet (s.pc + 4#64) (s.sp - 144#64), quiet (s.pc + 8#64) (s.sp - 144#64)] := by
  simp (config := {decide := true}) [decodedEvents, instructionObservation, dataAccesses, subImm,
    execInstWithSvc, execAddSubImm, evalAddSub, addWithCarry64_sub, move, execLogicalShift,
    evalLogical, State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.advancePC,
    quiet, BitVec.add_assoc, BitVec.reduceAdd]
  exact addWithCarry64_sub s.sp 144#64

private theorem entry_trace {base : Word} (c : Invocation base) :
    decodedEvents capture c.cpu = frameEnterEvents c.cpu.pc c.cpu.sp 96#64 ++
      [⟨c.cpu.pc + 28#64, c.cpu.pc + 32#64, c.cpu.sp - 96#64, c.cpu.sp - 240#64, []⟩,
       quiet (c.cpu.pc + 32#64) (c.cpu.sp - 240#64), quiet (c.cpu.pc + 36#64) (c.cpu.sp - 240#64)] := by
  have aligned := aligned_sub c.cpu.sp 96#64 (beq_iff_eq.mp c.alignedStack) (by decide)
  have shape : capture = saveCode 96#64 ++ [subImm .sp .sp 144, move .x19 .x0, move .x20 .x1] := by
    simp [capture, callerEnter, List.append_assoc]
  rw [shape, decodedEvents_append, save_code_events _ _ c.alignedStack aligned (frame_write c),
    enter_code _ _ c.alignedStack aligned (frame_write c), reserve_trace]
  simp [enteredState, State.setPC, State.setMem, State.writeReg64, RegFile.write, BitVec.sub_sub,
    BitVec.add_assoc, BitVec.reduceAdd]

def ClearGrants (s : State) : Prop :=
  ∀ i : Fin 4, s.mem.canWrite (s.sp + BitVec.ofNat 64 (64 + 8 * i.val)) 8 = true

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem clear_public (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (left : ClearGrants s) (right : ClearGrants t) :
    decodedEvents clearUpper s = decodedEvents clearUpper t := by
  have s0 := left 0
  have s1 := left 1
  have s2 := left 2
  have s3 := left 3
  have t0 := right 0
  have t1 := right 1
  have t2 := right 2
  have t3 := right 3
  change s.mem.canWrite (s.sp + 64#64) 8 = true at s0
  change s.mem.canWrite (s.sp + 72#64) 8 = true at s1
  change s.mem.canWrite (s.sp + 80#64) 8 = true at s2
  change s.mem.canWrite (s.sp + 88#64) 8 = true at s3
  change t.mem.canWrite (t.sp + 64#64) 8 = true at t0
  change t.mem.canWrite (t.sp + 72#64) 8 = true at t1
  change t.mem.canWrite (t.sp + 80#64) 8 = true at t2
  change t.mem.canWrite (t.sp + 88#64) 8 = true at t3
  rw [sp] at s0 s1 s2 s3
  simp (config := {decide := true}) [clearUpper, decodedEvents, instructionObservation, dataAccesses,
    Crypto.Poly1305.ARM64.addImm, execInstWithSvc, execAddSubImm, evalAddSub, execStp, evalAddrMode,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg, State.writeReg,
    State.readReg64, State.writeReg64, State.advancePC, State.setMem, State.setPC, RegFile.read, RegFile.write,
    Memory.writeSized, addWithCarry64_add, BitVec.add_assoc, BitVec.reduceAdd, canWrite_write64,
    s0, s1, s2, s3, t0, t1, t2, t3, pc, sp]

private theorem clear_grants {base : Word} (c : Invocation base) {s : State} (facts : Loading c.cpu s 4) :
    ClearGrants s := by
  intro i
  rw [facts.pointers.localStack]
  exact load_write c facts (64 + 8 * i.val) (by have := i.isLt; omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5500000 in
theorem init_public {base : Word} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {e f : List InstructionObservation} (one : InitTrace base a.cpu e) (two : InitTrace base b.cpu f) : e = f := by
  obtain ⟨_, _, entryA, inputA, rfl⟩ := one
  obtain ⟨_, _, entryB, inputB, rfl⟩ := two
  have entry : _ := (events_of_replay entryA).trans ((entry_trace a).trans (by
    rw [same.pc, same.stack, ← entry_trace b, ← events_of_replay entryB]))
  have shape : loadInput = pairs 4 ++ clearUpper := by decide +kernel
  rw [shape] at inputA inputB
  obtain ⟨_, _, pairsA, zeroA, outA⟩ := replay_split inputA
  obtain ⟨_, _, pairsB, zeroB, outB⟩ := replay_split inputB
  have captureA := capture_effect a
  have captureB := capture_effect b
  have start : PublicRegisters [20] (captured a.cpu) (captured b.cpu) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [captureA.pc, captureB.pc, same.pc]
    · rw [captureA.pointers.localStack, captureB.pointers.localStack, low_address, low_address, same.stack]
    · intro r hr
      rcases List.mem_singleton.mp hr with rfl
      change (captured a.cpu).readReg64 .x20 = (captured b.cpu).readReg64 .x20
      rw [captureA.pointers.input, captureB.pointers.input]
      exact same.source
  have noFlags : needsFlags (pairs 4) = false := by decide +kernel
  have pairTrace := public_sequence pairsA pairsB start (by simp [noFlags]) load_pairs_public
  have loadedA := pairs_load a 4 (by decide)
  have loadedB := pairs_load b 4 (by decide)
  have zeroTrace := clear_public _ _
    (by rw [loadedA.pc, loadedB.pc, same.pc])
    (by rw [loadedA.pointers.localStack, loadedB.pointers.localStack, low_address, low_address, same.stack])
    (clear_grants a loadedA) (clear_grants b loadedB)
  rw [entry, outA, outB, pairTrace, events_of_replay zeroA, events_of_replay zeroB, zeroTrace]

end Crypto.BlsFpFromBytes64.ARM64
