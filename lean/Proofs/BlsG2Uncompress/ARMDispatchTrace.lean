import Proofs.BlsG2Uncompress.ARMHeadTrace
import Proofs.BlsG2Uncompress.ARMContext

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.ARM64.Linked (LinkedExecution Operation PureOperation test_bit_step)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.Poly1305.ARM64 (decodeAt routineImage)

private theorem comp_decode : decodeAt (routineImage arm64Instructions) 0x2c = some compressedTest :=
  compression_bit_checked.2.1
private theorem inf_decode : decodeAt (routineImage arm64Instructions) 0x30 = some infinityTest :=
  infinity_bit_checked.2.1

private theorem widened (a : BitVec 8) (i : Nat) (check : i < 8) :
    (a.zeroExtend 64).getLsbD i = a.getLsbD i := by simp [show i < 64 by omega]

def headerBranchEvents (base sp : Address) (header : BitVec 8) : List InstructionObservation :=
  if header.getLsbD 7 then
    [⟨base + 0x2c, base + 0x30, sp, sp, []⟩,
     ⟨base + 0x30, base + BitVec.ofNat 64 (if header.getLsbD 6 then 0x34 else 0x134), sp, sp, []⟩]
  else [⟨base + 0x2c, base + 0x2f0, sp, sp, []⟩]

structure Dispatched (base : Address) (origin out : State) : Prop where
  cursor : Cursor base origin out (laneOffset (lane (wireHeader origin)))
  context : Context base origin out
  memory : out.mem = frameMem origin 96#64

private theorem head_context {base : Address} (c : Invocation base)
    (path : LinkedExecution (imageAt base) c.cpu (headEvents base c.cpu.sp (input c.cpu).base) (headState c.cpu)) :
    Context base c.cpu (headState c.cpu) := by
  have stable (p : Address) (away : ¬(frame c.cpu).Contains p) :
      (headState c.cpu).mem.cells p = c.cpu.mem.cells p := by
    rw [(head_effect c).memory]
    exact saved_exterior c p away
  exact (initial_context c).advance path
    (fun p held => stable p (fun h => c.separated p (.inr h) (.inl held)))
    (fun p ⟨kind, held⟩ => stable p (fun h => c.separated p (.inr h) (.inr (.inr ⟨kind, held⟩))))

private theorem branch_event (s : State) (nonzero : Bool) (i : Nat) (off : Address) :
    instructionObservation (.tbz .W32 nonzero .x21 i off) s =
      ⟨s.pc, if (s.readReg64 .x21).getLsbD i == nonzero then s.pc + off else s.pc + 4#64, s.sp, s.sp, []⟩ := by
  have exec := test_bit_step .W32 nonzero .x21 i off s
  change (⟨s.pc, (execute (.tbz .W32 nonzero .x21 i off) s).pc, s.sp,
    (execute (.tbz .W32 nonzero .x21 i off) s).sp, []⟩ : InstructionObservation) = _
  rw [exec]
  split <;> rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3700000 in
theorem dispatch_trace {base : Address} (c : Invocation base) :
    ∃ out, LinkedExecution (imageAt base) c.cpu
        (headEvents base c.cpu.sp (input c.cpu).base ++ headerBranchEvents base (workingStack c.cpu) (wireHeader c.cpu)) out ∧
      Dispatched base c.cpu out := by
  let s := headState c.cpu
  let mid := execute compressedTest s
  let final := execute infinityTest mid
  have head := head_linked c
  have ctx := head_context c head
  have facts := head_effect c
  have startPC : s.pc = base + 44#64 := facts.pc
  have startSP : s.sp = c.cpu.sp - 496#64 := facts.stack
  have bit7 : (s.readReg64 .x21).getLsbD 7 = (wireHeader c.cpu).getLsbD 7 := by
    rw [facts.value, widened _ _ (by decide)]
  have move : mid =
      if (wireHeader c.cpu).getLsbD 7 then s.advancePC else s.setPC (s.pc + 0x2c4) := by
    unfold mid compressedTest
    rw [test_bit_step, bit7]
    cases (wireHeader c.cpu).getLsbD 7 <;> rfl
  have midLive : mid.status = .Running := by rw [move]; split <;> exact facts.live
  have first := wrapper_step (Operation.pure (PureOperation.testBit .W32 false .x21 7 0x2c4))
    facts.pc (by decide) comp_decode (ctx.loaded .wrapper) facts.live midLive
  have midMem : mid.mem = s.mem := by rw [move]; split <;> rfl
  have midCtx := ctx.advance first
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) midMem)
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) midMem)
  cases bit : (wireHeader c.cpu).getLsbD 7
  · have result : mid = s.setPC (s.pc + 0x2c4) := by simpa only [bit, Bool.false_eq_true, if_false] using move
    have trace : headerBranchEvents base (workingStack c.cpu) (wireHeader c.cpu) =
        [instructionObservation compressedTest s] := by
      simp only [headerBranchEvents, bit, Bool.false_eq_true, if_false, compressedTest, branch_event, bit7,
        startPC, startSP, workingStack, BitVec.add_assoc]
      rfl
    rw [trace]
    refine ⟨mid, head.append first, ⟨⟨?_, ?_, ?_, ?_, ?_, midLive⟩, midCtx, midMem.trans facts.memory⟩⟩
    · rw [result]
      change s.pc + 0x2c4 = _
      rw [facts.pc, BitVec.add_assoc]
      simp only [lane, bit, Bool.false_eq_true, if_false, laneOffset]
      rfl
    · rw [result]; exact facts.stack
    · rw [result]; exact facts.input
    · rw [result]; exact facts.output
    · rw [result]; exact facts.value
  case true =>
    have onward : mid = s.advancePC := by simpa only [bit, if_true] using move
    have atInf : mid.pc = base + 0x30 := by
      rw [onward]
      change s.pc + 4#64 = _
      rw [facts.pc, BitVec.add_assoc]
      rfl
    have bit6 : (mid.readReg64 .x21).getLsbD 6 = (wireHeader c.cpu).getLsbD 6 := by
      rw [onward]
      change (s.readReg64 .x21).getLsbD 6 = _
      rw [facts.value, widened _ _ (by decide)]
    have last : final =
        if (wireHeader c.cpu).getLsbD 6 then mid.advancePC else mid.setPC (mid.pc + 0x104) := by
      unfold final infinityTest
      rw [test_bit_step, bit6]
      cases (wireHeader c.cpu).getLsbD 6 <;> rfl
    have live : final.status = .Running := by rw [last]; split <;> exact midLive
    have second := wrapper_step (Operation.pure (PureOperation.testBit .W32 false .x21 6 0x104))
      atInf (by decide) inf_decode (midCtx.loaded .wrapper) midLive live
    have lastMem : final.mem = mid.mem := by rw [last]; split <;> rfl
    have context := midCtx.advance second
      (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) lastMem)
      (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) lastMem)
    have midStack : mid.sp = workingStack c.cpu := by rw [onward]; exact facts.stack
    have trace : headerBranchEvents base (workingStack c.cpu) (wireHeader c.cpu) =
        [instructionObservation compressedTest s, instructionObservation infinityTest mid] := by
      simp only [headerBranchEvents, bit, if_true, compressedTest, infinityTest, branch_event, bit7, bit6,
        startPC, startSP, atInf, midStack, workingStack, BitVec.add_assoc]
      cases (wireHeader c.cpu).getLsbD 6 <;> rfl
    rw [trace]
    refine ⟨final, head.append (first.append second),
      ⟨⟨?_, ?_, ?_, ?_, ?_, live⟩, context, lastMem.trans (midMem.trans facts.memory)⟩⟩
    · rw [last]
      simp only [lane, bit, if_true]
      cases (wireHeader c.cpu).getLsbD 6 <;>
        simp [State.setPC, State.advancePC, atInf, laneOffset, BitVec.add_assoc]
    · rw [last]; split <;> exact midStack
    · rw [last, onward]; split <;> exact facts.input
    · rw [last, onward]; split <;> exact facts.output
    · rw [last, onward]; split <;> exact facts.value

theorem same_wire_header {a b : State} (same : SamePublic a b) : wireHeader a = wireHeader b := by
  have byte := congrArg (fun val : Input => val[0]) same.encoding
  change (inputBytes a)[0] = (inputBytes b)[0] at byte
  rw [input_head, input_head] at byte
  exact congrArg UInt8.toBitVec byte

set_option maxHeartbeats 2200000 in
theorem paired_dispatch {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    ∃ outA outB events, events.length ≤ 13 ∧
      LinkedExecution (imageAt base) a.cpu events outA ∧ LinkedExecution (imageAt base) b.cpu events outB ∧
      Dispatched base a.cpu outA ∧ Dispatched base b.cpu outB := by
  obtain ⟨outA, pathA, disA⟩ := dispatch_trace a
  obtain ⟨outB, pathB, disB⟩ := dispatch_trace b
  have wire := same_wire_header same
  refine ⟨outA, outB, _, ?_, pathA, ?_, disA, disB⟩
  · rw [List.length_append, head_events_length]
    by_cases compressed : (wireHeader a.cpu).getLsbD 7 = true
    · rw [headerBranchEvents, if_pos compressed]
      change 11 + 2 ≤ 13
      decide +kernel
    · rw [headerBranchEvents, if_neg compressed]
      change 11 + 1 ≤ 13
      decide +kernel
  · have stack : workingStack a.cpu = workingStack b.cpu := congrArg (· - 496#64) same.stack
    rw [same.stack, same.inputAddress, stack, wire]
    exact pathB

#print axioms dispatch_trace
#print axioms same_wire_header
#print axioms paired_dispatch

end Crypto.BlsG2Uncompress.ARM64
