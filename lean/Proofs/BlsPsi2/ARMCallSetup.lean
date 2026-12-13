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

def dstReg : Child → Reg
  | .affine => .x0
  | .multiply => .x2
  | .negate => .x1

def sourceReg : Child → Reg
  | .affine => .x1
  | _ => .x0

def setup : Child → List Instr
  | .affine => [.addSubImm .W64 .ADD .x0 .x19 0 false,
      .addSubImm .W64 .ADD .x1 .sp 0 false]
  | .multiply => [.addSubImm .W64 .ADD .x0 .sp 0 false,
      .adr false .x1 (BitVec.ofInt 64 (arm64ScalarDelta-140)),
      .addSubImm .W64 .ADD .x2 .x19 192 false]
  | .negate => [.addSubImm .W64 .ADD .x0 .sp 96 false,
      .addSubImm .W64 .ADD .x1 .x19 192 false]

def branchCall (child : Child) : BitVec 64 :=
  BitVec.ofInt 64 (childDelta child - (callSite child : Int))

theorem setup_checked (child : Child) :
    checkStraightLine (routineImage arm64Instructions) (setupStart child) (setup child) = true ∧
    decodeAt (routineImage arm64Instructions) (callSite child) = some (.bl (branchCall child)) := by
  cases child <;> decide +kernel

def atCall (child : Child) (s : State) : State := runDecoded (setup child) s

structure Setup (child : Child) (s t : State) : Prop where
  pc : t.pc = s.pc + BitVec.ofNat 64 (4 * (setup child).length)
  dst : t.readReg64 (dstReg child) = s.readReg64 .x19 + (dstOffset child).zeroExtend 64
  src : t.readReg64 (sourceReg child) = s.sp + (sourceOffset child).zeroExtend 64
  scalar : child = .multiply → t.readReg64 .x1 = s.pc + BitVec.ofInt 64 (arm64ScalarDelta-136)
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = s.status
  keeps : ∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → t.readReg64 r = s.readReg64 r

private theorem add_arg (s : State) (d r : Reg) (n : BitVec 12) :
    execInstWithSvc noSyscalls (.addSubImm .W64 .ADD d r n false) s =
      (s.writeReg64 d (s.readReg64 r+n.zeroExtend 64)).advancePC := by
  simp [execute,execInstWithSvc,execAddSubImm,evalAddSub,State.readReg,State.writeReg,addWithCarry64_add]

private theorem adr_arg (s : State) (d : Reg) (offset : Address) :
    execInstWithSvc noSyscalls (.adr false d offset) s = (s.writeReg64 d (s.pc+offset)).advancePC := rfl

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

private theorem write_read_same (s : State) (d : BitVec 5) (v : Address)
    (nonreserved : d ≠ 31#5) :
    ((s.writeReg64 (.gpr d) v).advancePC).readReg64 (.gpr d) = v :=
  arg_value s d v nonreserved

private def writeNext (s : State) (d : BitVec 5) (v : Address) : State :=
  (s.writeReg64 (.gpr d) v).advancePC

private theorem writeNext_sp (s : State) (d : BitVec 5) (v : Address) :
    (writeNext s d v).sp = s.sp := rfl

private theorem writeNext_read (s : State) (d : BitVec 5) (v : Address) (r : Reg)
    (other : r ≠ .gpr d) : (writeNext s d v).readReg64 r = s.readReg64 r :=
  arg_reg s d v r other

private theorem writeNext_same (s : State) (d : BitVec 5) (v : Address) (h : d ≠ 31#5) :
    (writeNext s d v).readReg64 (.gpr d) = v :=
  write_read_same s d v h

private theorem read_sp (s : State) : s.readReg64 .sp = s.sp := rfl
private theorem extend_zero : (0 : BitVec 12).zeroExtend 64 = 0#64 := rfl

private theorem advance_args (s : State) (child : Child) :
    atCall child s =
      match child with
      | .affine => writeNext (writeNext s 0 (s.readReg64 .x19)) 1 s.sp
      | .multiply => writeNext
          (writeNext (writeNext s 0 s.sp) 1 (s.pc+BitVec.ofInt 64 (arm64ScalarDelta-136)))
          2 (s.readReg64 .x19+192#64)
      | .negate => writeNext (writeNext s 0 (s.sp+96#64)) 1 (s.readReg64 .x19+192#64) := by
  cases child <;>
    simp only [atCall, setup, runDecoded, add_arg, adr_arg, Reg.x0, Reg.x1, Reg.x2,
      read_sp, extend_zero, BitVec.add_zero]
  · rfl
  · change writeNext (writeNext (writeNext s 0 s.sp)
        (1 : BitVec 5) ((writeNext s 0 s.sp).pc+BitVec.ofInt 64 (arm64ScalarDelta-140)))
        2 ((writeNext (writeNext s 0 s.sp) 1
          ((writeNext s 0 s.sp).pc+BitVec.ofInt 64 (arm64ScalarDelta-140))).readReg64 .x19 + 192#64) = _
    simp only [writeNext_read _ _ _ _ (by decide : Reg.x19 ≠ Reg.gpr 1),
      writeNext_read _ _ _ _ (by decide : Reg.x19 ≠ Reg.gpr 0)]
    change writeNext (writeNext (writeNext s 0 s.sp) 1
        (s.pc + 4#64+BitVec.ofInt 64 (arm64ScalarDelta-140))) 2 (s.readReg64 .x19+192#64) = _
    rw [BitVec.add_assoc]
    rfl
  · change writeNext (writeNext s 0 (s.sp+96#64)) 1
        ((writeNext s 0 (s.sp+96#64)).readReg64 .x19+192#64) = _
    rw [writeNext_read _ _ _ _ (by decide : Reg.x19 ≠ Reg.gpr 0)]

theorem setup_effect (child : Child) (s : State) : Setup child s (atCall child s) := by
  rw [advance_args]
  cases child <;> constructor
  all_goals first
    | assumption
    | rfl
    | simp only [setup, List.length_cons, List.length_nil, writeNext, State.advancePC, State.writeReg64,
        State.setPC, BitVec.add_assoc]; rfl
    | simp (config := {decide := true}) [dstReg, sourceReg, dstOffset, sourceOffset, Reg.x0, Reg.x1,
        Reg.x2, writeNext_same, writeNext_read]; done
    | intro r h0 h1 h2
      change r ≠ Reg.gpr 0 at h0
      change r ≠ Reg.gpr 1 at h1
      change r ≠ Reg.gpr 2 at h2
      simp only [writeNext_read _ _ _ _ h0, writeNext_read _ _ _ _ h1, writeNext_read _ _ _ _ h2]; done
    | intro h; cases h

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
