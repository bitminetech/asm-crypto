import Proofs.BlsFp12Mul.ARMEntry

namespace Crypto.BlsFp12Mul.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (addImm call_state)

def Operation.firstArg : Operation → Operand
  | .multiply a _ | .add a _ | .subtract a _ | .rotate a => a

def Operation.secondArg : Operation → Option Operand
  | .multiply _ b | .add _ b | .subtract _ b => some b
  | .rotate _ => none

def outputAddress (s : Arm64.State) : Output → Word
  | .scratch i => s.sp + BitVec.ofNat 64 (288 * i.val)
  | .low => s.readReg64 .x19

theorem Pointers.output {s t : Arm64.State} (p : Pointers s t) (o : Output) :
    outputAddress t o = o.address (layout s) := by
  cases o with
  | scratch i => exact congrArg (· + BitVec.ofNat 64 (288 * i.val)) p.work
  | low => exact p.result

structure Prepared (site : Site) (s t : Arm64.State) : Prop where
  output : t.readReg64 .x0 = outputAddress s site.output
  first : t.readReg64 .x1 = s.readReg64 (baseReg (Operation.firstArg site.operation)) +
    BitVec.ofNat 64 (Operation.firstArg site.operation).offset
  second : ∀ b, Operation.secondArg site.operation = some b →
    t.readReg64 .x2 = s.readReg64 (baseReg b) + BitVec.ofNat 64 b.offset
  dst : t.readReg64 .x19 = s.readReg64 .x19
  left : t.readReg64 .x20 = s.readReg64 .x20
  right : t.readReg64 .x21 = s.readReg64 .x21
  stack : t.sp = s.sp
  mem : t.mem = s.mem
  live : t.status = s.status
  pc : t.pc = s.pc + BitVec.ofNat 64 (4 * (arguments site).length)

open Crypto.ChaCha20.ARM64 (execute)

private def put (s : Arm64.State) (r : Arm64.Reg) (v : Word) := (s.writeReg64 r v).advancePC

private theorem run_address (s : Arm64.State) (r : Fin 3) (a : Operand) :
    execute (addImm (.gpr (BitVec.ofNat 5 r.val)) (baseReg a) a.offset) s =
      put s (.gpr (BitVec.ofNat 5 r.val)) (s.readReg64 (baseReg a) + BitVec.ofNat 64 a.offset) := by
  have width := encoded_offset a
  change execute (.addSubImm .W64 .ADD (.gpr (BitVec.ofNat 5 r.val)) (baseReg a)
    (BitVec.ofNat 12 a.offset) false) s = _
  cases a <;> fin_cases r <;>
    simp (config := {decide := true}) [execute, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, addWithCarry64_add, baseReg, put] at width ⊢ <;>
    simp_all [Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg]

set_option maxHeartbeats 1800000 in
private theorem run_output (s : Arm64.State) (o : Output) :
    execute (outputInstr o) s = put s .x0 (outputAddress s o) := by
  cases o with
  | scratch i => exact run_address s 0 (.scratch i)
  | low =>
    simp (config := {decide := true}) [outputInstr, outputAddress, execute, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, addImm, addWithCarry64_add, put, Arm64.State.readReg, Arm64.State.writeReg]

private theorem reg_put_other (s : Arm64.State) (r q : BitVec 5) (v : Word) (away : q ≠ r) :
    (put s (.gpr r) v).readReg64 (.gpr q) = s.readReg64 (.gpr q) := by
  by_cases special : r = 31#5
  · simp [put, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.advancePC,
      Arm64.RegFile.write, Arm64.RegFile.read, special]
  · simp [put, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.advancePC,
      Arm64.RegFile.write, Arm64.RegFile.read, special, away]

private theorem reg_put_same (s : Arm64.State) (r : BitVec 5) (v : Word) (ordinary : r ≠ 31#5) :
    (put s (.gpr r) v).readReg64 (.gpr r) = v := by
  simp [put, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.advancePC,
    Arm64.RegFile.write, Arm64.RegFile.read, ordinary]

private theorem base_put (s : Arm64.State) (r : Fin 3) (a : Operand) (v : Word) :
    (put s (.gpr (BitVec.ofNat 5 r.val)) v).readReg64 (baseReg a) = s.readReg64 (baseReg a) := by
  cases a <;> fin_cases r
  all_goals first | exact reg_put_other _ _ _ _ (by decide) | rfl

private theorem base_put_zero (s : Arm64.State) (a : Operand) (v : Word) :
    (put s (.gpr 0#5) v).readReg64 (baseReg a) = s.readReg64 (baseReg a) := base_put s 0 a v

private theorem base_put_one (s : Arm64.State) (a : Operand) (v : Word) :
    (put s (.gpr 1#5) v).readReg64 (baseReg a) = s.readReg64 (baseReg a) := base_put s 1 a v

private theorem binary_effect {site : Site} {a b : Operand} (head : Operation.firstArg site.operation = a)
    (tail : Operation.secondArg site.operation = some b)
    (shape : arguments site = [outputInstr site.output,
      addImm .x1 (baseReg a) a.offset, addImm .x2 (baseReg b) b.offset]) (s : Arm64.State) :
    Prepared site s (stateArgs site s) := by
  unfold stateArgs
  rw [shape]
  change Prepared site s (execute (addImm .x2 (baseReg b) b.offset)
    (execute (addImm .x1 (baseReg a) a.offset) (execute (outputInstr site.output) s)))
  rw [run_output, show addImm .x1 (baseReg a) a.offset = addImm (.gpr (BitVec.ofNat 5 (1 : Fin 3).val)) (baseReg a) a.offset from rfl,
    run_address, show addImm .x2 (baseReg b) b.offset = addImm (.gpr (BitVec.ofNat 5 (2 : Fin 3).val)) (baseReg b) b.offset from rfl,
    run_address]
  simp only [show BitVec.ofNat 5 (0 : Fin 3).val = 0#5 from rfl,
    show BitVec.ofNat 5 (1 : Fin 3).val = 1#5 from rfl,
    show BitVec.ofNat 5 (2 : Fin 3).val = 2#5 from rfl,
    Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · rw [reg_put_other _ _ _ _ (by decide), reg_put_other _ _ _ _ (by decide), reg_put_same _ _ _ (by decide)]
  · rw [reg_put_other _ _ _ _ (by decide), reg_put_same _ _ _ (by decide), base_put_zero, head]
  · intro x h
    rw [tail] at h
    obtain rfl := Option.some.inj h
    rw [reg_put_same _ _ _ (by decide), base_put_one, base_put_zero]
  · rw [reg_put_other _ _ _ _ (by decide), reg_put_other _ _ _ _ (by decide), reg_put_other _ _ _ _ (by decide)]
  · rw [reg_put_other _ _ _ _ (by decide), reg_put_other _ _ _ _ (by decide), reg_put_other _ _ _ _ (by decide)]
  · rw [reg_put_other _ _ _ _ (by decide), reg_put_other _ _ _ _ (by decide), reg_put_other _ _ _ _ (by decide)]
  · rw [shape]
    change s.pc + 4#64 + 4#64 + 4#64 = s.pc + 12#64
    simp [BitVec.add_assoc]

private theorem unary_effect (i : Output) (a : Operand) (s : Arm64.State) :
    Prepared ⟨i, .rotate a⟩ s (stateArgs ⟨i, .rotate a⟩ s) := by
  change Prepared ⟨i, .rotate a⟩ s (execute (addImm .x1 (baseReg a) a.offset)
    (execute (outputInstr i) s))
  rw [run_output, show addImm .x1 (baseReg a) a.offset = addImm (.gpr (BitVec.ofNat 5 (1 : Fin 3).val)) (baseReg a) a.offset from rfl,
    run_address]
  simp only [show BitVec.ofNat 5 (0 : Fin 3).val = 0#5 from rfl,
    show BitVec.ofNat 5 (1 : Fin 3).val = 1#5 from rfl,
    show BitVec.ofNat 5 (2 : Fin 3).val = 2#5 from rfl,
    Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · rw [reg_put_other _ _ _ _ (by decide), reg_put_same _ _ _ (by decide)]
  · rw [reg_put_same _ _ _ (by decide), base_put_zero]; rfl
  · intro _ no
    cases no
  · rw [reg_put_other _ _ _ _ (by decide), reg_put_other _ _ _ _ (by decide)]
  · rw [reg_put_other _ _ _ _ (by decide), reg_put_other _ _ _ _ (by decide)]
  · rw [reg_put_other _ _ _ _ (by decide), reg_put_other _ _ _ _ (by decide)]
  · change s.pc + 4#64 + 4#64 = s.pc + 8#64
    simp [BitVec.add_assoc]

theorem arguments_effect (site : Site) (s : Arm64.State) : Prepared site s (stateArgs site s) := by
  rcases site with ⟨i, op⟩
  cases op
  · exact binary_effect rfl rfl rfl s
  · exact binary_effect rfl rfl rfl s
  · exact binary_effect rfl rfl rfl s
  · exact unary_effect i _ s

end Crypto.BlsFp12Mul.ARM64
