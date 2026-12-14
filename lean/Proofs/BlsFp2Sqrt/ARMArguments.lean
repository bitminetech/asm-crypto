import Proofs.BlsFp2Sqrt.ARMCalls

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm)

def address (s : State) : Pointer → Address
  | .input i => s.readReg64 .x20 + BitVec.ofNat 64 (48 * i.val)
  | .work i => s.sp + BitVec.ofNat 64 (48 * i.val)
  | .sqrtExponent => s.readReg64 .x23

structure Prepared (base : Address) (site : CallSite) (s t : State) : Prop where
  arg0 : t.readReg64 .x0 = address s site.firstArg
  arg1 : site.half = false → t.readReg64 .x1 = address s site.secondArg
  arg2 : ∀ operand, site.thirdArg = some operand → t.readReg64 .x2 = address s operand
  half : site.half = true → t.readReg64 .x1 = (halfArea base).base
  input : t.readReg64 .x20 = s.readReg64 .x20
  output : t.readReg64 .x19 = s.readReg64 .x19
  exponent : t.readReg64 .x23 = s.readReg64 .x23
  norm : t.readReg64 .x21 = s.readReg64 .x21
  delta : t.readReg64 .x22 = s.readReg64 .x22
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  status : t.status = s.status
  pc : t.pc = base + BitVec.ofNat 64 site.offset

open Crypto.ChaCha20.ARM64 (execute)

private def put (s : State) (r : Reg) (v : Address) : State := (s.writeReg64 r v).advancePC

private theorem put_pc (s : State) (r : Reg) (v : Address) : (put s r v).pc = s.pc + 4#64 := rfl
private theorem put_mem (s : State) (r : BitVec 5) (v : Address) : (put s (.gpr r) v).mem = s.mem := rfl
private theorem put_status (s : State) (r : BitVec 5) (v : Address) :
    (put s (.gpr r) v).status = s.status := rfl
private theorem put_stack (s : State) (r : BitVec 5) (v : Address) : (put s (.gpr r) v).sp = s.sp := rfl
private theorem put_aligned (s : State) (r : BitVec 5) (v : Address) :
    (put s (.gpr r) v).spAligned = s.spAligned := rfl

private theorem put_same (s : State) (r : BitVec 5) (v : Address) (ordinary : r ≠ 31#5) :
    (put s (.gpr r) v).readReg64 (.gpr r) = v := by
  simp [put, State.writeReg64, State.readReg64, State.advancePC, RegFile.write, RegFile.read, ordinary]

private theorem put_other (s : State) (r q : BitVec 5) (v : Address) (away : q ≠ r) :
    (put s (.gpr r) v).readReg64 (.gpr q) = s.readReg64 (.gpr q) := by
  by_cases special : r = 31#5 <;>
    simp [put, State.writeReg64, State.readReg64, State.advancePC, RegFile.write, RegFile.read,
      special, away]

private theorem pointer_effect (s : State) (i : Fin 3) (operand : Pointer) (aligned : s.spAligned = true) :
    execute (operand.arg (.gpr (BitVec.ofNat 5 i.val))) s =
      put s (.gpr (BitVec.ofNat 5 i.val)) (address s operand) := by
  cases operand with
  | input lane =>
    fin_cases lane <;> fin_cases i <;>
      simp (config := {decide := true}) [execute, Pointer.arg, addImm, execInstWithSvc, execAddSubImm,
        evalAddSub, addWithCarry64_add, put, address, State.readReg64, State.writeReg64, State.writeReg, State.readReg, State.advancePC]
  | work lane =>
    fin_cases lane <;> fin_cases i <;>
      simp (config := {decide := true}) [execute, Pointer.arg, addImm, execInstWithSvc, execAddSubImm,
        evalAddSub, addWithCarry64_add, put, address, checkRegSPAligned, aligned,
        State.readReg64, State.readReg, State.writeReg64, State.writeReg, State.readReg, State.advancePC]
  | sqrtExponent =>
    fin_cases i <;>
      simp (config := {decide := true}) [execute, Pointer.arg, addImm, execInstWithSvc, execAddSubImm,
        evalAddSub, addWithCarry64_add, put, address, State.readReg64, State.writeReg64, State.writeReg, State.readReg, State.advancePC]
  all_goals rfl

private theorem step_first (s : State) (operand : Pointer) (aligned : s.spAligned = true) :
    execute (operand.arg .x0) s = put s .x0 (address s operand) := pointer_effect s 0 operand aligned
private theorem step_second (s : State) (operand : Pointer) (aligned : s.spAligned = true) :
    execute (operand.arg .x1) s = put s .x1 (address s operand) := pointer_effect s 1 operand aligned
private theorem step_third (s : State) (operand : Pointer) (aligned : s.spAligned = true) :
    execute (operand.arg .x2) s = put s .x2 (address s operand) := pointer_effect s 2 operand aligned

private theorem step_literal (s : State) (d : Address) :
    execute (.adr false .x1 d) s = put s .x1 (s.pc + d) := rfl

private theorem step_copy (s : State) :
    execute (move .x1 .x0) s = put s .x1 (s.readReg64 .x0) := by
  simp (config := {decide := true}) [execute, move, execInstWithSvc, execLogicalShift, evalLogical,
    shiftVal, shift64, State.readReg, State.writeReg, put]

private theorem run_cons (i : Instr) (ops : List Instr) (s : State) :
    runDecoded (i :: ops) s = runDecoded ops (execute i s) := rfl
private theorem run_nil (s : State) : runDecoded [] s = s := rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem prepare_effect (base : Address) (site : CallSite) (s : State)
    (member : site ∈ callSites) (pc : s.pc = base + BitVec.ofNat 64 site.start)
    (aligned : s.spAligned = true) :
    Prepared base site s (runDecoded site.prepare s) := by
  simp only [callSites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h|h|h|h|h|h|h|h|h|h|h|h <;> subst site
  all_goals
    simp only [CallSite.prepare, Bool.false_eq_true, if_false, if_true, Option.toList, List.cons_append,
      List.nil_append, List.map_cons, List.map_nil, run_cons, run_nil]
    change Prepared base _ s _
    simp only [step_first, step_second, step_third, step_literal, step_copy, put_aligned, aligned]
    constructor <;>
      simp (config := {decide := true}) [address, CallSite.start, CallSite.prepare, Reg.x0, Reg.x1, Reg.x2,
        Reg.x19, Reg.x20, Reg.x21, Reg.x22, Reg.x23, put_same, put_other, put_mem, put_status,
        put_stack, put_pc, halfArea, atDelta, arm64HalfDelta, BitVec.add_assoc, pc]
  all_goals rfl

end Crypto.BlsFp2Sqrt.ARM64
