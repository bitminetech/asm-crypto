import Proofs.BlsG2Uncompress.ARMHead

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (InstructionObservation runDecoded instructionObservation)
open Crypto.ARM64.Linked (LinkedExecution Operation PureOperation test_bit_step)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt routineImage)

def compressedTest : Instr := .tbz .W32 false .x21 7 0x2c4

def infinityTest : Instr := .tbz .W32 false .x21 6 0x104

private theorem compressed_decodes : decodeAt (routineImage arm64Instructions) 0x2c = some compressedTest :=
  compression_bit_checked.2.1

private theorem infinity_decodes : decodeAt (routineImage arm64Instructions) 0x30 = some infinityTest :=
  infinity_bit_checked.2.1

private theorem compressed_step (s : State) : execute compressedTest s =
    if (s.readReg64 .x21).getLsbD 7 then s.advancePC else s.setPC (s.pc + 0x2c4) := by
  unfold compressedTest
  rw [test_bit_step]
  cases (s.readReg64 .x21).getLsbD 7 <;> rfl

private theorem infinity_step (s : State) : execute infinityTest s =
    if (s.readReg64 .x21).getLsbD 6 then s.advancePC else s.setPC (s.pc + 0x104) := by
  unfold infinityTest
  rw [test_bit_step]
  cases (s.readReg64 .x21).getLsbD 6 <;> rfl

inductive EncodingLane where
  | invalid | finite | infinity

def lane (header : BitVec 8) : EncodingLane :=
  if header.getLsbD 7 then if header.getLsbD 6 then .infinity else .finite else .invalid

def laneOffset : EncodingLane → Nat
  | .invalid => 0x2f0
  | .finite => 0x134
  | .infinity => 0x34

private theorem header_bit (byte : BitVec 8) (bit : Nat) (inside : bit < 8) :
    (byte.zeroExtend 64).getLsbD bit = byte.getLsbD bit := by
  simp [show bit < 64 by omega]

structure HeaderChoice {base : Address} (c : Invocation base) (out : State) : Prop where
  pc : out.pc = base + BitVec.ofNat 64 (laneOffset (lane (wireHeader c.cpu)))
  stack : out.sp = c.cpu.sp - 496#64
  input : out.readReg64 .x19 = (input c.cpu).base
  output : out.readReg64 .x20 = (output c.cpu).base
  header : out.readReg64 .x21 = (wireHeader c.cpu).zeroExtend 64
  memory : out.mem = (headState c.cpu).mem
  live : out.status = .Running

set_option maxRecDepth 15000 in
set_option maxHeartbeats 1800000 in
theorem classify_header {base : Address} (c : Invocation base) :
    ∃ out events, LinkedExecution (imageAt base) c.cpu events out ∧ HeaderChoice c out := by
  obtain ⟨first, initial, facts⟩ := head_segment c
  let head := headState c.cpu
  have atHead : head.pc = base + BitVec.ofNat 64 0x2c := facts.pc
  have readFlag : (head.readReg64 .x21).getLsbD 7 = (wireHeader c.cpu).getLsbD 7 := by
    rw [facts.value, header_bit _ _ (by decide)]
  have running : (execute compressedTest head).status = .Running := by
    rw [compressed_step]
    split <;> exact facts.live
  have firstDecision := wrapper_step (op := compressedTest) (Operation.pure (PureOperation.testBit .W32 false .x21 7 0x2c4))
    atHead (by decide) compressed_decodes (initial.keeps_code (c.loaded .wrapper)) facts.live running
  cases accepted : (wireHeader c.cpu).getLsbD 7 with
  | false =>
    have destination : execute compressedTest head = head.setPC (base + BitVec.ofNat 64 0x2f0) := by
      rw [compressed_step, readFlag, accepted]
      change head.setPC (head.pc + 0x2c4) = _
      rw [atHead, BitVec.add_assoc]
      rfl
    refine ⟨_, _, initial.append firstDecision, ?_⟩
    rw [destination]
    exact ⟨by simp only [State.setPC, lane, accepted, Bool.false_eq_true, if_false, laneOffset], facts.stack, facts.input, facts.output, facts.value, rfl, facts.live⟩
  | true =>
    have onward : execute compressedTest head = head.advancePC := by simp [compressed_step, readFlag, accepted]
    let next := head.advancePC
    rw [onward] at firstDecision
    have atNext : next.pc = base + BitVec.ofNat 64 0x30 := by
      change head.pc + 4#64 = _
      rw [atHead, BitVec.add_assoc]
      rfl
    have infinityFlag : (next.readReg64 .x21).getLsbD 6 = (wireHeader c.cpu).getLsbD 6 := by
      change (head.readReg64 .x21).getLsbD 6 = _
      rw [facts.value, header_bit _ _ (by decide)]
    have nextLive : (execute infinityTest next).status = .Running := by
      rw [infinity_step]
      split <;> exact facts.live
    have second := wrapper_step (op := infinityTest) (Operation.pure (PureOperation.testBit .W32 false .x21 6 0x104))
      atNext (by decide) infinity_decodes ((initial.append firstDecision).keeps_code (c.loaded .wrapper)) facts.live nextLive
    refine ⟨_, _, initial.append (firstDecision.append second), ?_⟩
    rw [infinity_step, infinityFlag]
    cases infinity : (wireHeader c.cpu).getLsbD 6
    · simp only [Bool.false_eq_true, if_false]
      refine ⟨?_, facts.stack, facts.input, facts.output, facts.value, rfl, facts.live⟩
      change next.pc + 0x104 = _
      rw [atNext, BitVec.add_assoc]
      simp only [lane, accepted, infinity, laneOffset, Bool.false_eq_true, if_false, if_true]
      rfl
    · simp only [if_true]
      refine ⟨?_, facts.stack, facts.input, facts.output, facts.value, rfl, facts.live⟩
      change next.pc + 4#64 = _
      rw [atNext, BitVec.add_assoc]
      simp only [lane, accepted, infinity, laneOffset, if_true]
      rfl

#print axioms classify_header

end Crypto.BlsG2Uncompress.ARM64
