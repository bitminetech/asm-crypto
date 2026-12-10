import Proofs.BlsG1InSubgroup.ARMLinked
import Proofs.KzgFrInverse.ARMLinked

set_option maxRecDepth 17000
set_option maxHeartbeats 10000000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.BlsG1InSubgroup.Image
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Kzg.FrInverse.ARM64 (declared_instruction)
open Crypto.Poly1305.ARM64 (Replay addImm checkStraightLine_permitted fragment_replay call_state)

def Operand.location (operand : Operand) (base : Word) (s : State) : Word :=
  match operand with
  | .input off => s.readReg64 .x19 + off.zeroExtend 64
  | .stack off => s.sp + off.zeroExtend 64
  | .beta => base + BitVec.ofInt 64 arm64BetaDelta

def fieldPrepared (step : FieldStep) (site : Nat) (s : State) :=
  runDecoded (fieldArgs step site) s

def fieldEntered (step : FieldStep) (site : Nat) (s : State) :=
  execute (fieldCall step site) (fieldPrepared step site s)

structure FieldArguments (step : FieldStep) (base : Word) (s t : State) : Prop where
  left : t.readReg64 .x0 = step.left.location base s
  right : t.readReg64 .x1 = step.right.location base s
  dst : t.readReg64 .x2 = s.sp + step.result.zeroExtend 64
  pc : t.pc = s.pc + 12#64
  sp : t.sp = s.sp
  mem : t.mem = s.mem
  live : t.status = s.status
  input : t.readReg64 .x19 = s.readReg64 .x19
  output : t.readReg64 .x20 = s.readReg64 .x20
  infinity : t.readReg64 .x21 = s.readReg64 .x21
  guard : t.readReg64 .x22 = s.readReg64 .x22

private theorem prepare_field {step : FieldStep} {offset : Nat} {base : Word} {s : State}
    (member : (step, offset) ∈ xCalls ++ yCalls)
    (site : s.pc = base + BitVec.ofNat 64 (offset - 12)) :
    FieldArguments step base s (fieldPrepared step offset s) := by
  simp only [xCalls, yCalls, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at member
  rcases member with h | h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;>
    constructor <;>
    simp (config := {decide := true}) [fieldPrepared, fieldArgs, operandAddress, Operand.location,
      addImm, Crypto.X25519.Mul.ARM64.mov, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      State.readReg64, State.writeReg64, State.readReg, State.writeReg, Arm64.RegFile.read,
      Arm64.RegFile.write, State.advancePC, addWithCarry64_add, BitVec.add_assoc,
      site, arm64BetaDelta]

private theorem field_jump_pos {step : FieldStep} {offset : Nat} {base : Word} {s : State}
    (member : (step, offset) ∈ xCalls ++ yCalls)
    (site : s.pc = base + BitVec.ofNat 64 (offset - 12)) :
    (fieldPrepared step offset s).pc = base + BitVec.ofNat 64 offset := by
  rw [(prepare_field member site).pc, site, BitVec.add_assoc, ← BitVec.ofNat_add]
  have extent : 12 ≤ offset := by
    simp only [xCalls, yCalls, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at member
    rcases member with h | h | h | h | h | h | h | h | h | h <;> rw [h.2] <;> decide
  rw [Nat.sub_add_cancel extent]

structure FieldEntered (step : FieldStep) (offset : Nat) (base : Word) (s t : State) : Prop where
  left : t.readReg64 .x0 = step.left.location base s
  right : t.readReg64 .x1 = step.right.location base s
  dst : t.readReg64 .x2 = s.sp + step.result.zeroExtend 64
  pc : t.pc = if step.add then sumBase base else productBase base
  lr : t.readReg64 .lr = base + BitVec.ofNat 64 (offset+4)
  sp : t.sp = s.sp
  mem : t.mem = s.mem
  live : t.status = s.status
  input : t.readReg64 .x19 = s.readReg64 .x19
  output : t.readReg64 .x20 = s.readReg64 .x20
  infinity : t.readReg64 .x21 = s.readReg64 .x21
  guard : t.readReg64 .x22 = s.readReg64 .x22

theorem enter_field {step : FieldStep} {offset : Nat} {base : Word} {s : State}
    (member : (step, offset) ∈ xCalls ++ yCalls)
    (site : s.pc = base + BitVec.ofNat 64 (offset - 12)) :
    FieldEntered step offset base s (fieldEntered step offset s) := by
  have params := prepare_field member site
  have loc := field_jump_pos member site
  rw [fieldEntered, fieldCall, call_state]
  refine ⟨params.left, params.right, params.dst, ?_, ?_, params.sp, params.mem, params.live,
    params.input, params.output, params.infinity, params.guard⟩
  · have delta : BitVec.ofNat 64 offset +
        BitVec.ofInt 64 ((if step.add then arm64AddFieldDelta else arm64MulFieldDelta) - (offset : Int)) =
        BitVec.ofInt 64 (if step.add then arm64AddFieldDelta else arm64MulFieldDelta) := by
      simp only [xCalls, yCalls, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false, Prod.mk.injEq] at member
      rcases member with h | h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;> decide +kernel
    change (fieldPrepared step offset s).pc + _ = _
    rw [loc, BitVec.add_assoc, delta]
    cases step.add <;> rfl
  · have lr (t : State) (target : Word) :
        ((t.writeReg64 .lr (t.pc+4#64)).setPC target).readReg64 .lr = t.pc+4#64 := by
      simp [State.setPC, State.readReg64, State.writeReg64, Arm64.Reg.lr, Arm64.RegFile.read, Arm64.RegFile.write]
    rw [lr, loc, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem field_transfer {step : FieldStep} {offset : Nat} {base : Word} {s : State}
    (member : (step, offset) ∈ xCalls ++ yCalls)
    (site : s.pc = base + BitVec.ofNat 64 (offset - 12))
    (loaded : (wrapperImageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ events, Replay (wrapperImageAt base .wrapper) s (fieldArgs step offset) events (fieldPrepared step offset s) ∧
      LinkedExecution (wrapperImageAt base) s (events ++ [instructionObservation (fieldCall step offset) (fieldPrepared step offset s)])
        (fieldEntered step offset s) ∧
      FieldEntered step offset base s (fieldEntered step offset s) := by
  let t := fieldPrepared step offset s
  have params := prepare_field member site
  have ready : t.status = .Running := params.live.trans live
  have checks := List.all_eq_true.mp wrapper_calls.2.2 _ member
  have args := (Bool.and_eq_true_iff.mp checks).1
  have bytes := of_decide_eq_true (Bool.and_eq_true_iff.mp checks).2
  obtain ⟨_, walk⟩ := fragment_replay args site loaded ready
  have start := replay_linked (imageAt := wrapperImageAt base) (routine := .wrapper) walk
    (checkStraightLine_permitted args)
  have atBranch := field_jump_pos member site
  have bounded : offset < 2^64 := by
    simp only [xCalls, yCalls, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at member
    rcases member with h | h | h | h | h | h | h | h | h | h <;> rw [h.2] <;> decide
  have relative : (t.pc-base).toNat = offset := by
    rw [show t.pc = _ from atBranch, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounded]
  let jump := fieldCall step offset
  have declared := declared_instruction arm64Instructions base t.pc offset jump relative bytes
  have fetched := loaded_fetch_of_fetch (prog := wrapperImageAt base .wrapper) (start.keeps_code loaded) declared
  have arrived := enter_field member site
  have running : (execute jump t).status = .Running := arrived.live.trans live
  have permission : Crypto.ARM64.Linked.Operation jump := .call _
  have transfer := LinkedExecution.step (imageAt := wrapperImageAt base) (s := t)
    (out := execute jump t) (op := jump) (routine := .wrapper) (events := [])
    permission ready declared fetched (.nil _ running)
  exact ⟨_, walk, start.append transfer, arrived⟩

end Crypto.BlsG1InSubgroup.ARM64
