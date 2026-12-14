import Proofs.BlsFp12MulLineStandard.ARMInvocation

namespace Crypto.BlsFp12MulLineStandard.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (addImm)

structure Pointers (origin current : State) : Prop where
  input : current.readReg64 .x20 = (layout origin).inputBase 0
  rightInput : current.readReg64 .x21 = (layout origin).inputBase 1
  line : current.readReg64 .x22 = (layout origin).inputBase 2
  result : current.readReg64 .x19 = (layout origin).resultBase
  work : current.sp = (layout origin).workBase

def argumentAddress (s : State) (a : Operand) : Address :=
  s.readReg64 (baseRegister a.group) + BitVec.ofNat 64 a.offset

theorem Pointers.address {origin current : State} (h : Pointers origin current) (a : Operand) :
    argumentAddress current a = a.address (layout origin) := by
  unfold argumentAddress Operand.address
  cases group : a.group
  · rename_i right
    fin_cases right <;> simp [baseRegister, Layout.group, h.input, h.rightInput, h.line]
  · change current.sp + _ = _
    rw [h.work]
    rfl
  · rw [baseRegister, h.result]
    rfl

def destination (reg : BitVec 5) (op : Operand) : Instr :=
  addImm (.gpr reg) (baseRegister op.group) (BitVec.ofNat 12 op.offset)

private def put (s : State) (r : BitVec 5) (v : Address) := (s.writeReg64 (.gpr r) v).advancePC

private theorem encoded (op : Operand) :
    (BitVec.ofNat 12 op.offset).zeroExtend 64 = BitVec.ofNat 64 op.offset := by
  rcases op with ⟨b, i⟩ | i
  · fin_cases b <;> fin_cases i <;> decide +kernel
  · fin_cases i <;> decide +kernel

private theorem destination_step (s : State) (r : BitVec 5) (op : Operand) (ordinary : r ≠ 31#5) :
    execute (destination r op) s = put s r (argumentAddress s op) := by
  have width := encoded op
  unfold destination argumentAddress
  cases op.group <;> (try (rename_i b; fin_cases b)) <;>
    simp (config := {decide := true}) [execute, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, addWithCarry64_add, baseRegister, put, addImm, width, ordinary,
      State.readReg64, State.readReg, State.writeReg64, State.writeReg]

private theorem reg_put_other (s : State) (r q : BitVec 5) (v : Address) (away : q ≠ r) :
    (put s r v).readReg64 (.gpr q) = s.readReg64 (.gpr q) := by
  by_cases special : r = 31#5
  · simp [put, State.writeReg64, State.readReg64, State.advancePC, RegFile.read, special]
  · simp [put, State.writeReg64, State.readReg64, State.advancePC, RegFile.write, RegFile.read, special, away]

private theorem reg_put_same (s : State) (r : BitVec 5) (v : Address) (ordinary : r ≠ 31#5) :
    (put s r v).readReg64 (.gpr r) = v := by
  simp [put, State.writeReg64, State.readReg64, State.advancePC, RegFile.write, RegFile.read, ordinary]

private theorem address_put (s : State) (r : BitVec 5) (v : Address) (op : Operand)
    (left : r ≠ 19#5) (right : r ≠ 20#5) (third : r ≠ 21#5) (fourth : r ≠ 22#5) : argumentAddress (put s r v) op = argumentAddress s op := by
  unfold argumentAddress
  cases op.group
  · rename_i b
    fin_cases b
    · rw [baseRegister, reg_put_other _ _ _ _ (Ne.symm right)]
    · rw [baseRegister, reg_put_other _ _ _ _ (Ne.symm third)]
    · rw [baseRegister, reg_put_other _ _ _ _ (Ne.symm fourth)]
  · rfl
  · rw [baseRegister, reg_put_other _ _ _ _ (Ne.symm left)]

structure ArgumentsEffect (s t : State) (actual : List Operand) : Prop where
  argument0 : ∀ a, actual[0]? = some a → t.readReg64 .x0 = argumentAddress s a
  argument1 : ∀ a, actual[1]? = some a → t.readReg64 .x1 = argumentAddress s a
  argument2 : ∀ a, actual[2]? = some a → t.readReg64 .x2 = argumentAddress s a
  input : t.readReg64 .x20 = s.readReg64 .x20
  rightInput : t.readReg64 .x21 = s.readReg64 .x21
  line : t.readReg64 .x22 = s.readReg64 .x22
  result : t.readReg64 .x19 = s.readReg64 .x19
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  status : t.status = s.status
  pc : t.pc = s.pc + BitVec.ofNat 64 (4 * actual.length)

private theorem binary_effect (s : State) (a b : Operand) :
    ArgumentsEffect s (runDecoded [destination 0#5 a, destination 1#5 b] s) [a, b] := by
  change ArgumentsEffect s (execute (destination 1#5 b) (execute (destination 0#5 a) s)) _
  rw [destination_step _ _ _ (by decide), destination_step _ _ _ (by decide),
    address_put _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · intro x each
    obtain rfl : a = x := Option.some.inj each
    rw [show Reg.x0 = .gpr 0#5 from rfl, reg_put_other _ _ _ _ (by decide), reg_put_same _ _ _ (by decide)]
  · intro x each
    obtain rfl : b = x := Option.some.inj each
    rw [show Reg.x1 = .gpr 1#5 from rfl, reg_put_same _ _ _ (by decide)]
  · intro _ impossible; contradiction
  · simp only [Reg.x20, reg_put_other _ _ _ _ (by decide : 20#5 ≠ 1#5),
      reg_put_other _ _ _ _ (by decide : 20#5 ≠ 0#5)]
  · simp only [Reg.x21, reg_put_other _ _ _ _ (by decide : 21#5 ≠ 1#5),
      reg_put_other _ _ _ _ (by decide : 21#5 ≠ 0#5)]
  · simp only [Reg.x22, reg_put_other _ _ _ _ (by decide : 22#5 ≠ 1#5),
      reg_put_other _ _ _ _ (by decide : 22#5 ≠ 0#5)]
  · simp only [Reg.x19, reg_put_other _ _ _ _ (by decide : 19#5 ≠ 1#5),
      reg_put_other _ _ _ _ (by decide : 19#5 ≠ 0#5)]
  · change s.pc + 4#64 + 4#64 = s.pc + 8#64
    rw [BitVec.add_assoc]
    rfl

private theorem ternary_effect (s : State) (a b c : Operand) :
    ArgumentsEffect s (runDecoded [destination 0#5 a, destination 1#5 b, destination 2#5 c] s)
      [a, b, c] := by
  let inner := runDecoded [destination 0#5 a, destination 1#5 b] s
  have first := binary_effect s a b
  change ArgumentsEffect s (execute (destination 2#5 c) inner) _
  have addr : argumentAddress inner c = argumentAddress s c := by
    change argumentAddress (execute (destination 1#5 b) (execute (destination 0#5 a) s)) c = _
    rw [destination_step _ _ _ (by decide), address_put _ _ _ _ (by decide) (by decide) (by decide) (by decide),
      destination_step _ _ _ (by decide), address_put _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
  rw [destination_step _ _ _ (by decide), addr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, first.stack, first.memory, first.status, ?_⟩
  · intro x eq
    rw [show Reg.x0 = .gpr 0#5 from rfl, reg_put_other _ _ _ _ (by decide)]
    exact first.argument0 x eq
  · intro x eq
    rw [show Reg.x1 = .gpr 1#5 from rfl, reg_put_other _ _ _ _ (by decide)]
    exact first.argument1 x eq
  · intro x eq
    obtain rfl : c = x := Option.some.inj eq
    rw [show Reg.x2 = .gpr 2#5 from rfl, reg_put_same _ _ _ (by decide)]
  · rw [Reg.x20, reg_put_other _ _ _ _ (by decide)]
    exact first.input
  · rw [Reg.x21, reg_put_other _ _ _ _ (by decide)]
    exact first.rightInput
  · rw [Reg.x22, reg_put_other _ _ _ _ (by decide)]
    exact first.line
  · rw [Reg.x19, reg_put_other _ _ _ _ (by decide)]
    exact first.result
  · change inner.pc + 4#64 = s.pc + 12#64
    rw [first.pc, BitVec.add_assoc]
    rfl

theorem arguments_effect (site : Site) (s : State) :
    ArgumentsEffect s (runDecoded (arguments site) s) site.arguments := by
  rcases site with ⟨out, op⟩
  cases op
  · exact ternary_effect _ _ _ _
  · exact ternary_effect _ _ _ _
  · exact ternary_effect _ _ _ _
  · exact binary_effect _ _ _

end Crypto.BlsFp12MulLineStandard.ARM64
