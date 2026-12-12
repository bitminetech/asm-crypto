import Proofs.KzgBlobToPoly.ARMProgress
import Proofs.KzgBlobToPoly.ARMParserEffect

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.AES128CTR.ARM64 (call_observation_public)

structure SamePublic {base : Word} (c d : Invocation base) : Prop where
  stack : c.cpu.sp = d.cpu.sp
  output : c.cpu.readReg64 .x2 = d.cpu.readReg64 .x2
  input : c.cpu.readReg64 .x0 = d.cpu.readReg64 .x0
  countPointer : c.cpu.readReg64 .x1 = d.cpu.readReg64 .x1
  count : c.n = d.n
  link : c.cpu.readReg64 .lr = d.cpu.readReg64 .lr
  encodings : inputs c = inputs d

theorem SamePublic.outputs {base : Word} {c d : Invocation base} (same : SamePublic c d) :
    (outputs c) = (outputs d) := congrArg writtenPrefix same.encodings

private theorem cmp_fields (s : State) :
    let cmp : Instr := .addSubShift .W64 .SUBS .xzr .x22 .x21 .LSL 0
    (execute cmp s).pc = s.pc + 4#64 ∧ (execute cmp s).sp = s.sp ∧ dataAccesses cmp s = [] := by
  exact ⟨rfl, rfl, rfl⟩

theorem test_trace {base : Word} {c d : Invocation base} {s t : State} {i : Nat}
    (same : SamePublic c d) (left : Cursor c s i) (right : Cursor d t i) (bound : i ≤ c.n) :
    decodedEvents testIndex s = decodedEvents testIndex t := by
  have pc := left.pc.trans right.pc.symm
  have stack := left.stack.trans ((congrArg (· - 96#64) same.stack).trans right.stack.symm)
  have afterPC := (test_address left bound).trans
    ((congrArg (fun n => base + (if n ≤ i then 76#64 else 52#64)) same.count).trans
      (test_address right (same.count ▸ bound)).symm)
  have obs (u : State) : decodedEvents testIndex u =
      [⟨u.pc, u.pc + 4#64, u.sp, u.sp, []⟩, ⟨u.pc + 4#64, (tested u).pc, u.sp, u.sp, []⟩] := by
    change [_, _] = _
    have cmp := cmp_fields u
    have sp : (tested u).sp = u.sp := by rw [test_effect]; rfl
    simp only [instructionObservation, cmp.1, cmp.2.1, cmp.2.2]
    change ([_, ⟨u.pc + 4#64, (tested u).pc, u.sp, (tested u).sp, []⟩] : List InstructionObservation) = _
    rw [sp]
    rfl
  rw [obs, obs, pc, stack, afterPC]

private theorem operand_trace (s : State) : decodedEvents operands s =
    [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
      ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp, []⟩] := by
  change [_, _] = _
  have pc : (arguments s).pc = s.pc + 8#64 := by rw [arguments_effect]; rfl
  change ([⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 4#64, (arguments s).pc, s.sp, s.sp, []⟩] : List InstructionObservation) = _
  rw [pc]

theorem preparation_matched {base : Word} {c d : Invocation base} {s t : State} {i : Nat}
    (same : SamePublic c d) (left : Cursor c s i) (right : Cursor d t i) (inside : i < c.n) :
    preparationTrace s = preparationTrace t := by
  have good : i < d.n := same.count ▸ inside
  have a : (tested s).pc = base + 52#64 := by
    rw [test_address left (Nat.le_of_lt inside), if_neg (Nat.not_le.mpr inside)]
  have b : (tested t).pc = base + 52#64 := by
    rw [test_address right (Nat.le_of_lt good), if_neg (Nat.not_le.mpr good)]
  have stack : (tested s).sp = (tested t).sp := by
    rw [test_effect, test_effect]
    change s.sp = t.sp
    exact left.stack.trans ((congrArg (· - 96#64) same.stack).trans right.stack.symm)
  have pc := a.trans b.symm
  have argsPC : (arguments (tested s)).pc = (arguments (tested t)).pc := by
    rw [arguments_effect, arguments_effect]
    exact congrArg (· + 8#64) pc
  have argsSP : (arguments (tested s)).sp = (arguments (tested t)).sp := by
    rw [arguments_effect, arguments_effect]
    exact stack
  have called : instructionObservation call (arguments (tested s)) =
      instructionObservation call (arguments (tested t)) :=
    call_observation_public _ argsPC argsSP
  unfold preparationTrace
  rw [test_trace same left right (Nat.le_of_lt inside), operand_trace, operand_trace, pc, stack, called]

theorem Iteration.matched {base : Word} {c d : Invocation base} {s t a b : State} {i : Nat}
    {leftEvents rightEvents : List InstructionObservation} (same : SamePublic c d)
    (left : Cursor c s i) (right : Cursor d t i) (inside : i < c.n)
    (first : ∀ p, (inputArea c.cpu c.n).Contains p → s.mem.cells p = c.cpu.mem.cells p)
    (second : ∀ p, (inputArea d.cpu d.n).Contains p → t.mem.cells p = d.cpu.mem.cells p)
    (leftRes : ParserResources c s) (rightRes : ParserResources d t)
    (one : Iteration c s a i leftEvents) (two : Iteration d t b i rightEvents) :
    leftEvents = rightEvents := by
  have far : i < d.n := same.count ▸ inside
  have x := prepare left inside leftRes
  have y := prepare right far rightRes
  obtain ⟨h, childLeft, childTraceLeft, eqLeft⟩ := one.observation
  obtain ⟨k, childRight, childTraceRight, eqRight⟩ := two.observation
  have paired : Crypto.Kzg.FrFromBytes.ARM64.SamePublic (Parser.projected h) (Parser.projected k) := by
    refine ⟨x.atParser.stack.trans ((congrArg (· - 96#64) same.stack).trans y.atParser.stack.symm), ?_, ?_,
      x.atParser.link.trans y.atParser.link.symm, ?_⟩
    · change (callState s).readReg64 .x0 = (callState t).readReg64 .x0
      rw [x.atParser.input, y.atParser.input]
      exact congrArg (· + BitVec.ofNat 64 (32 * i)) same.input
    · change (callState s).readReg64 .x1 = (callState t).readReg64 .x1
      rw [x.atParser.output, y.atParser.output]
      exact congrArg (· + BitVec.ofNat 64 (32 * i)) same.output
    · change digestAt (Crypto.BlsFp6Mul.RISCV64.restrictMem _ (callState s).mem) (callState s |>.readReg64 .x0) =
        digestAt (Crypto.BlsFp6Mul.RISCV64.restrictMem _ (callState t).mem) (callState t |>.readReg64 .x0)
      rw [Parser.digest_view, Parser.digest_view, x.memory, y.memory, x.atParser.input, y.atParser.input]
      change digestAt s.mem (inputAt c i).base = digestAt t.mem (inputAt d i).base
      rw [input_preserved inside first, input_preserved far second]
      exact Option.some.inj ((inputs_lookup c inside).symm.trans
        ((congrArg (fun xs => xs[i]?) same.encodings).trans (inputs_lookup d far)))
  rw [eqLeft, eqRight, preparation_matched same left right inside,
    childTraceLeft.matched paired childTraceRight]

end Crypto.Kzg.BlobToPoly.ARM64
