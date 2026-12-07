import Proofs.BlsPsi2.ARMPlatform
import Proofs.BlsPsi2.ARMInvocation

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted decodeAt fragment_replay routineImage
  call_state)

inductive Child where
  | affine | multiply | negate
  deriving DecidableEq

def setupStart : Child → Nat
  | .affine => 124
  | .multiply => 136
  | .negate => 208

def callSite : Child → Nat
  | .affine => 132
  | .multiply => 148
  | .negate => 216

def childDelta : Child → Int
  | .affine => arm64AffineDelta
  | .multiply => arm64MulDelta
  | .negate => arm64NegDelta

def dstOffset : Child → BitVec 12
  | .affine => 0
  | _ => 192

def sourceOffset : Child → BitVec 12
  | .negate => 96
  | _ => 0

def setup (child : Child) : List Instr :=
  [.addSubImm .W64 .ADD .x0 .x19 (dstOffset child) false,
    .addSubImm .W64 .ADD .x1 .sp (sourceOffset child) false] ++
    if child = .multiply then [.adr false .x2 (BitVec.ofInt 64 (arm64ScalarDelta-144))] else []

def branchCall (child : Child) : BitVec 64 :=
  BitVec.ofInt 64 (childDelta child - (callSite child : Int))

theorem setup_checked (child : Child) :
    checkStraightLine (routineImage arm64Instructions) (setupStart child) (setup child) = true ∧
    decodeAt (routineImage arm64Instructions) (callSite child) = some (.bl (branchCall child)) := by
  cases child <;> decide +kernel

def atCall (child : Child) (s : State) : State := runDecoded (setup child) s

structure Setup (child : Child) (s t : State) : Prop where
  pc : t.pc = s.pc + BitVec.ofNat 64 (4 * (setup child).length)
  dst : t.readReg64 .x0 = s.readReg64 .x19 + (dstOffset child).zeroExtend 64
  src : t.readReg64 .x1 = s.sp + (sourceOffset child).zeroExtend 64
  scalar : child = .multiply → t.readReg64 .x2 = s.pc + BitVec.ofInt 64 (arm64ScalarDelta-136)
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = s.status
  keeps : ∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → t.readReg64 r = s.readReg64 r

private theorem add_arg (s : State) (d r : Reg) (n : BitVec 12) :
    execute (.addSubImm .W64 .ADD d r n false) s =
      (s.writeReg64 d (s.readReg64 r+n.zeroExtend 64)).advancePC := by
  simp [execute,execInstWithSvc,execAddSubImm,evalAddSub,State.readReg,State.writeReg,addWithCarry64_add]

private theorem adr_arg (s : State) (d : Reg) (offset : Address) :
    execute (.adr false d offset) s = (s.writeReg64 d (s.pc+offset)).advancePC := rfl

private theorem arg_reg (s : State) (d : BitVec 5) (v : Address) (r : Reg)
    (other : r ≠ .gpr d) : ((s.writeReg64 (.gpr d) v).advancePC).readReg64 r = s.readReg64 r := by
  cases r with
  | sp => rfl
  | xzr => rfl
  | gpr i =>
    have apart : i ≠ d := fun h => other (congrArg Reg.gpr h)
    by_cases zero : i = 31#5
    · simp [zero,State.readReg64,State.advancePC]
    · by_cases reserved : d = 31#5 <;>
        simp [zero,reserved,apart,State.readReg64,State.writeReg64,State.advancePC,RegFile.read,RegFile.write]

private theorem arg_value (s : State) (d : BitVec 5) (v : Address) (w : d ≠ 31#5) :
    ((s.writeReg64 (.gpr d) v).advancePC).readReg64 (.gpr d) = v := by
  simp [w,State.readReg64,State.writeReg64,State.advancePC,RegFile.read,RegFile.write]

private def afterArgs (child : Child) (s : State) : State :=
  let first := (s.writeReg64 .x0 (s.readReg64 .x19+(dstOffset child).zeroExtend 64)).advancePC
  (first.writeReg64 .x1 (first.sp+(sourceOffset child).zeroExtend 64)).advancePC

private theorem common_args (child : Child) (s : State) :
    runDecoded [.addSubImm .W64 .ADD .x0 .x19 (dstOffset child) false,
      .addSubImm .W64 .ADD .x1 .sp (sourceOffset child) false] s = afterArgs child s := by
  change execute (.addSubImm .W64 .ADD .x1 .sp (sourceOffset child) false)
    (execute (.addSubImm .W64 .ADD .x0 .x19 (dstOffset child) false) s) = _
  rw [add_arg,add_arg]
  rfl

private theorem after_args_facts (child : Child) (s : State) :
    let t := afterArgs child s
    t.pc = s.pc+8#64 ∧ t.readReg64 .x0 = s.readReg64 .x19+(dstOffset child).zeroExtend 64 ∧
    t.readReg64 .x1 = s.sp+(sourceOffset child).zeroExtend 64 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
    t.status = s.status ∧ (∀ r, r ≠ .x0 → r ≠ .x1 → t.readReg64 r = s.readReg64 r) := by
  let first := (s.writeReg64 .x0 (s.readReg64 .x19+(dstOffset child).zeroExtend 64)).advancePC
  refine ⟨?_,?_,?_,rfl,rfl,rfl,?_⟩
  · change s.pc+4#64+4#64 = _
    rw [BitVec.add_assoc]
    rfl
  · change ((first.writeReg64 (.gpr 1) _).advancePC).readReg64 .x0 = _
    rw [arg_reg first 1 _ .x0 (by decide)]
    exact arg_value s 0 _ (by decide)
  · change ((first.writeReg64 .x1 _).advancePC).readReg64 .x1 = _
    exact arg_value first 1 _ (by decide)
  · intro r h0 h1
    exact (arg_reg first 1 _ r h1).trans (arg_reg s 0 _ r h0)

private theorem args_suffix (child : Child) (s : State) :
    atCall child s = if child = .multiply then
      ((afterArgs child s).writeReg64 .x2 ((afterArgs child s).pc+BitVec.ofInt 64 (arm64ScalarDelta-144))).advancePC
      else afterArgs child s := by
  unfold atCall setup
  rw [Crypto.Poly1305.ARM64.run_append,common_args]
  split
  · change execute (.adr false .x2 (BitVec.ofInt 64 (arm64ScalarDelta-144))) (afterArgs child s) = _
    exact adr_arg _ _ _
  · rfl

private theorem affine_setup (s : State) : Setup .affine s (atCall .affine s) := by
  have facts := after_args_facts .affine s
  have equal : atCall .affine s = afterArgs .affine s := by rw [args_suffix,if_neg (by decide)]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [equal]; exact facts.1
  · rw [equal]; exact facts.2.1
  · rw [equal]; exact facts.2.2.1
  · intro impossible; cases impossible
  · rw [equal]; exact facts.2.2.2.1
  · rw [equal]; exact facts.2.2.2.2.1
  · rw [equal]; exact facts.2.2.2.2.2.1
  · intro r a b _
    rw [equal]
    exact facts.2.2.2.2.2.2 r a b

private theorem negate_setup (s : State) : Setup .negate s (atCall .negate s) := by
  have facts := after_args_facts .negate s
  have equal : atCall .negate s = afterArgs .negate s := by rw [args_suffix,if_neg (by decide)]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [equal]; exact facts.1
  · rw [equal]; exact facts.2.1
  · rw [equal]; exact facts.2.2.1
  · intro impossible; cases impossible
  · rw [equal]; exact facts.2.2.2.1
  · rw [equal]; exact facts.2.2.2.2.1
  · rw [equal]; exact facts.2.2.2.2.2.1
  · intro r a b _
    rw [equal]
    exact facts.2.2.2.2.2.2 r a b

private def mulArgValue (s : State) : Address :=
  (afterArgs .multiply s).pc+BitVec.ofInt 64 (arm64ScalarDelta-144)

private theorem mulArgState (s : State) :
    atCall .multiply s = ((afterArgs .multiply s).writeReg64 .x2 (mulArgValue s)).advancePC := by
  rw [args_suffix,if_pos rfl]
  rfl

private theorem mulArgPC (s : State) :
    (atCall .multiply s).pc = s.pc+BitVec.ofNat 64 (4 * (setup .multiply).length) := by
  rw [mulArgState]
  change (afterArgs .multiply s).pc+4#64 = s.pc+12#64
  rw [show (afterArgs .multiply s).pc = s.pc+8#64 from (after_args_facts .multiply s).1,
    BitVec.add_assoc]
  rfl

private theorem mulArgDest (s : State) :
    (atCall .multiply s).readReg64 .x0 = s.readReg64 .x19+(dstOffset .multiply).zeroExtend 64 := by
  rw [mulArgState]
  exact (arg_reg _ 2 (mulArgValue s) .x0 (by decide)).trans (after_args_facts .multiply s).2.1

private theorem mulArgSource (s : State) :
    (atCall .multiply s).readReg64 .x1 = s.sp+(sourceOffset .multiply).zeroExtend 64 := by
  rw [mulArgState]
  exact (arg_reg _ 2 (mulArgValue s) .x1 (by decide)).trans (after_args_facts .multiply s).2.2.1

private theorem mulArgScalar (s : State) :
    (atCall .multiply s).readReg64 .x2 = s.pc+BitVec.ofInt 64 (arm64ScalarDelta-136) := by
  rw [mulArgState]
  change (((afterArgs .multiply s).writeReg64 (.gpr 2) (mulArgValue s)).advancePC).readReg64 (.gpr 2) = _
  rw [arg_value _ 2 _ (by decide)]
  unfold mulArgValue
  rw [show (afterArgs .multiply s).pc = s.pc+8#64 from (after_args_facts .multiply s).1,
    BitVec.add_assoc]
  rfl

private theorem argument_mem (s : State) (r : BitVec 5) (v : Address) :
    ((s.writeReg64 (.gpr r) v).advancePC).mem = s.mem := rfl

private theorem argument_sp (s : State) (r : BitVec 5) (v : Address) :
    ((s.writeReg64 (.gpr r) v).advancePC).sp = s.sp := rfl

private theorem argument_status (s : State) (r : BitVec 5) (v : Address) :
    ((s.writeReg64 (.gpr r) v).advancePC).status = s.status := rfl

private theorem mulArgMemory (s : State) : (atCall .multiply s).mem = s.mem :=
  (congrArg State.mem (mulArgState s)).trans
    ((argument_mem (afterArgs .multiply s) 2 (mulArgValue s)).trans (after_args_facts .multiply s).2.2.2.1)

private theorem mulArgStack (s : State) : (atCall .multiply s).sp = s.sp :=
  (congrArg State.sp (mulArgState s)).trans
    ((argument_sp (afterArgs .multiply s) 2 (mulArgValue s)).trans (after_args_facts .multiply s).2.2.2.2.1)

private theorem mulArgLive (s : State) : (atCall .multiply s).status = s.status :=
  (congrArg State.status (mulArgState s)).trans
    ((argument_status (afterArgs .multiply s) 2 (mulArgValue s)).trans (after_args_facts .multiply s).2.2.2.2.2.1)

private theorem mulArgKeeps (s : State) (r : Reg) (h0 : r ≠ .x0) (h1 : r ≠ .x1) (h2 : r ≠ .x2) :
    (atCall .multiply s).readReg64 r = s.readReg64 r := by
  rw [mulArgState]
  exact (arg_reg _ 2 (mulArgValue s) r h2).trans ((after_args_facts .multiply s).2.2.2.2.2.2 r h0 h1)

private theorem multiply_setup (s : State) : Setup .multiply s (atCall .multiply s) :=
  ⟨mulArgPC s,mulArgDest s,mulArgSource s,fun _ => mulArgScalar s,mulArgMemory s,
    mulArgStack s,mulArgLive s,mulArgKeeps s⟩

theorem setup_effect (child : Child) (s : State) : Setup child s (atCall child s) :=
  match child with
  | .affine => affine_setup s
  | .multiply => multiply_setup s
  | .negate => negate_setup s

def setupEvents (child : Child) (pc sp : Address) : List InstructionObservation :=
  let pair : List InstructionObservation := [⟨pc,pc+4#64,sp,sp,[]⟩,⟨pc+4#64,pc+8#64,sp,sp,[]⟩]
  if child = .multiply then pair ++ [⟨pc+8#64,pc+12#64,sp,sp,[]⟩] else pair

theorem setup_events (child : Child) (s : State) : decodedEvents (setup child) s = setupEvents child s.pc s.sp := by
  cases child <;>
    simp [setup,dstOffset,sourceOffset,setupEvents,decodedEvents,instructionObservation,dataAccesses,
      execInstWithSvc,execAddSubImm,evalAddSub,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setPC,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]

theorem setup_platform (child : Child) (s : State) : PlatformFrame s (atCall child s) := by
  apply Crypto.AES128CTR.ARM64.decoded_register_frame
  cases child <;> decide +kernel

def childEntry (child : Child) (s : State) : State := execute (.bl (branchCall child)) (atCall child s)

theorem childStack (child : Child) (s : State) :
    (childEntry child s).sp = (atCall child s).sp := rfl

theorem childMemory (child : Child) (s : State) :
    (childEntry child s).mem = (atCall child s).mem := rfl

theorem childLive (child : Child) (s : State) :
    (childEntry child s).status = (atCall child s).status := rfl

theorem childLink (child : Child) (s : State) :
    (childEntry child s).readReg64 .lr = (atCall child s).pc+4#64 := by
  rw [childEntry,call_state]
  rfl

theorem childReg (child : Child) (s : State) (i : BitVec 5) (apart : i ≠ 30#5) :
    (childEntry child s).readReg64 (.gpr i) = (atCall child s).readReg64 (.gpr i) := by
  rw [childEntry,call_state]
  simp [State.readReg64,State.writeReg64,State.setPC,RegFile.read,RegFile.write,Reg.lr,apart]

theorem entered_platform (child : Child) (s : State) : PlatformFrame s (childEntry child s) := by
  apply (setup_platform child s).trans
  exact platform_of_x18 (childReg child s 18#5 (by decide)) rfl rfl rfl

def callEvents (child : Child) (base sp : Address) : List InstructionObservation :=
  setupEvents child (base+BitVec.ofNat 64 (setupStart child)) sp ++
    [⟨base+BitVec.ofNat 64 (callSite child),childBase base (childDelta child),sp,sp,[]⟩]

theorem call_site {base : Address} {s : State} (child : Child)
    (entry : s.pc = base+BitVec.ofNat 64 (setupStart child)) :
    (atCall child s).pc = base+BitVec.ofNat 64 (callSite child) := by
  rw [(setup_effect child s).pc,entry,BitVec.add_assoc]
  cases child <;> rfl

theorem entered_pc {base : Address} {s : State} (child : Child)
    (entry : s.pc = base+BitVec.ofNat 64 (setupStart child)) :
    (childEntry child s).pc = childBase base (childDelta child) := by
  rw [childEntry, call_state]
  change (atCall child s).pc + branchCall child = _
  rw [call_site child entry, childBase, BitVec.add_assoc]
  cases child <;> rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7000000 in
theorem setup_linked {base : Address} {s : State} (child : Child)
    (entry : s.pc = base+BitVec.ofNat 64 (setupStart child))
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (callEvents child base s.sp) (childEntry child s) := by
  have first := setup_effect child s
  have active : (atCall child s).status = .Running := first.live.trans live
  obtain ⟨events,path⟩ := fragment_replay (setup_checked child).1 entry loaded active
  have head : LinkedExecution (imageAt base) s events (atCall child s) :=
    @replay_linked Image (imageAt base) Image.wrapper s (atCall child s) (setup child) events
      path (checkStraightLine_permitted (setup_checked child).1)
  have pc := call_site child entry
  have last := linked_call pc (by cases child <;> decide +kernel) active
    (head.keeps_code loaded) (setup_checked child).2
  have callObs : instructionObservation (.bl (branchCall child)) (atCall child s) =
      ⟨base+BitVec.ofNat 64 (callSite child),childBase base (childDelta child),s.sp,s.sp,[]⟩ := by
    change (⟨(atCall child s).pc,(childEntry child s).pc,(atCall child s).sp,
      (childEntry child s).sp,[]⟩ : InstructionObservation) = _
    have sameSP : (childEntry child s).sp = (atCall child s).sp := rfl
    rw [pc,entered_pc child entry,sameSP,first.stack]
  rw [callObs] at last
  rw [callEvents,← entry,← setup_events,← path.decoded_events]
  exact head.append last

end Crypto.BlsPsi2.ARM64
