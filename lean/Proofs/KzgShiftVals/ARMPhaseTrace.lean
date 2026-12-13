import Proofs.KzgShiftVals.ARMIteration

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)
open Crypto.Poly1305.ARM64 (call_state)

def SameSetup (s t : State) : Prop :=
  s.pc = t.pc ∧ s.sp = t.sp ∧ s.readReg64 .x0 = t.readReg64 .x0 ∧
    s.readReg64 .x1 = t.readReg64 .x1 ∧ s.readReg64 .x2 = t.readReg64 .x2

private def LinearObservation (op : Instr) : Prop :=
  ∀ s : State, instructionObservation op s = ⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩

private theorem linear_events {code : List Instr} {s t : State}
    (pc : s.pc = t.pc) (stack : s.sp = t.sp) (linear : ∀ op ∈ code, LinearObservation op) :
    decodedEvents code s = decodedEvents code t := by
  induction code generalizing s t with
  | nil => rfl
  | cons op rest ih =>
    have h := linear op List.mem_cons_self
    have after (u : State) :
        (execInstWithSvc noSyscalls op u).pc = u.pc + 4#64 ∧
          (execInstWithSvc noSyscalls op u).sp = u.sp :=
      ⟨congrArg InstructionObservation.nextPC (h u), congrArg InstructionObservation.nextSP (h u)⟩
    simp only [decodedEvents, List.cons.injEq]
    constructor
    · rw [h s, h t, pc, stack]
    · apply ih
      · rw [(after s).1, (after t).1, pc]
      · rw [(after s).2, (after t).2, stack]
      · intro i hi
        exact linear i (List.mem_cons_of_mem _ hi)

private theorem phase_setup_events (ret : Word) {s t : State} (pc : s.pc = t.pc) (stack : s.sp = t.sp) :
    decodedEvents (phaseSetup ret) s = decodedEvents (phaseSetup ret) t := by
  apply linear_events pc stack
  intro op member u
  by_cases value : ret = 116#64
  · simp only [phaseSetup, value, if_true, valueOperands, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with eq | eq | eq <;> subst op <;> rfl
  · simp only [phaseSetup, value, if_false, powerOperands, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with eq | eq | eq <;> subst op <;> rfl

private theorem public_call {s t : State} (offset : Nat) (shared : SameSetup s t) :
    PublicRegisters (Crypto.Kzg.FrMul.ARM64.publicArgs false) (callIntoProduct offset s) (callIntoProduct offset t) := by
  unfold callIntoProduct
  rw [call_state, call_state]
  refine ⟨congrArg (· + _) shared.1, shared.2.1, ?_⟩
  intro r member
  simp only [Crypto.Kzg.FrMul.ARM64.publicArgs, Bool.false_eq_true, if_false,
    List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact shared.2.2.1
  · exact shared.2.2.2.1
  · exact shared.2.2.2.2
  · exact congrArg (· + 4#64) shared.1

theorem phase_public {base : Word} {s t u v : State} {one other : List InstructionObservation}
    {ret : Word} {outS outT scratchS scratchT : Region} {a b : Nat}
    (beforeS : Phase (base := base) s u one ret outS scratchS a) (beforeT : Phase (base := base) t v other ret outT scratchT b)
    (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (destination : outS.base = outT.base)
    (ready : SameSetup (runDecoded (phaseSetup ret) s) (runDecoded (phaseSetup ret) t)) :
    one = other := by
  obtain ⟨left, midS, spS, pcS, copyS, ranLeft, _, _, traceLeft⟩ := beforeS.observations
  obtain ⟨right, midT, spT, pcT, copyT, ranRight, _, _, traceRight⟩ := beforeT.observations
  have precise := public_call (phaseOffset ret) ready
  have child := Crypto.Kzg.FrMul.ARM64.public_trace ranLeft ranRight precise
  have call := call_observation_public (BitVec.ofInt 64 (arm64MultiplyDelta - phaseOffset ret))
    ready.1 ready.2.1
  rw [traceLeft, traceRight, phase_setup_events ret pc stack, call, child, copyS, copyT,
    spS, spT, pcS, pcT, stack, destination]

theorem value_public {base : Word} {s t u v : State} {one other : List InstructionObservation}
    {outS outT scratchS scratchT : Region} {a b : Nat}
    (beforeS : Phase (base := base) s u one 116#64 outS scratchS a) (beforeT : Phase (base := base) t v other 116#64 outT scratchT b)
    (pc : s.pc = t.pc) (stack : s.sp = t.sp) (address : s.readReg64 .x19 = t.readReg64 .x19)
    (index : s.readReg64 .x22 = t.readReg64 .x22) (destination : outS.base = outT.base) : one = other := by
  apply phase_public beforeS beforeT pc stack destination
  change SameSetup (valueArguments s) (valueArguments t)
  have left := value_arguments s
  have right := value_arguments t
  have dest : s.readReg64 .x19 + (s.readReg64 .x22 <<< 5) = t.readReg64 .x19 + (t.readReg64 .x22 <<< 5) := by
    rw [address, index]
  exact ⟨left.pc.trans ((congrArg (· + 12#64) pc).trans right.pc.symm), left.stack.trans (stack.trans right.stack.symm),
    left.left.trans (dest.trans right.left.symm), left.right.trans (stack.trans right.right.symm),
    left.destination.trans ((congrArg (· + 32#64) stack).trans right.destination.symm)⟩

theorem power_public {base : Word} {s t u v : State} {one other : List InstructionObservation}
    {outS outT scratchS scratchT : Region} {a b : Nat}
    (beforeS : Phase (base := base) s u one 148#64 outS scratchS a) (beforeT : Phase (base := base) t v other 148#64 outT scratchT b)
    (pc : s.pc = t.pc) (stack : s.sp = t.sp) (factor : s.readReg64 .x21 = t.readReg64 .x21)
    (destination : outS.base = outT.base) :
    one = other := by
  apply phase_public beforeS beforeT pc stack destination
  change SameSetup (powerArguments s) (powerArguments t)
  have left := power_arguments s
  have right := power_arguments t
  exact ⟨left.pc.trans ((congrArg (· + 12#64) pc).trans right.pc.symm), left.stack.trans (stack.trans right.stack.symm),
    left.left.trans (stack.trans right.left.symm), left.right.trans (factor.trans right.right.symm),
    left.destination.trans ((congrArg (· + 32#64) stack).trans right.destination.symm)⟩

end Crypto.Kzg.ShiftVals.ARM64
