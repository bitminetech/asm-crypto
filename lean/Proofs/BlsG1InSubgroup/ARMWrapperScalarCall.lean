import Proofs.BlsG1InSubgroup.ARMLinked
import Proofs.KzgFrInverse.ARMLinked

set_option maxRecDepth 15000
set_option maxHeartbeats 10000000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.BlsG1InSubgroup.Image
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Kzg.FrInverse.ARM64 (declared_instruction)
open Crypto.Poly1305.ARM64 (addImm checkStraightLine checkStraightLine_permitted decodeAt fragment_replay call_state)
open Crypto.BlsG1Double (coordinates decode pointValue readPoint)
open EthLib.Cryptography.Bls (blsX)

def scalarCallSite (again : Bool) : Nat := if again then 120 else 104

def prepareScalar (again : Bool) (s : State) :=
  runDecoded (scalarArgs again (scalarCallSite again)) s

def enterScalar (again : Bool) (s : State) := execute (scalarCall (scalarCallSite again)) (prepareScalar again s)

structure ScalarArguments (again : Bool) (s t : State) : Prop where
  dst : t.readReg64 .x2 = s.sp + (if again then 0 else 144)
  src : t.readReg64 .x0 = if again then s.sp + 144 else s.readReg64 .x19
  scalar : t.readReg64 .x1 = s.pc+BitVec.ofNat 64 (53884 - scalarCallSite again)
  pc : t.pc = s.pc+12#64
  sp : t.sp = s.sp
  mem : t.mem = s.mem
  status : t.status = s.status

private theorem scalar_stack_arg (s : State) (dst : Arm64.Reg) (offset : BitVec 12) :
    runDecoded [addImm dst .sp offset] s =
      (s.writeReg64 dst (s.sp + offset.zeroExtend 64)).advancePC := by
  simp [State.writeReg,addImm,runDecoded,Arm64.execInstWithSvc,Arm64.execAddSubImm,Arm64.evalAddSub,
    State.readReg,State.readReg64,addWithCarry64_add]

private theorem scalar_input_arg (s : State) :
    runDecoded [Crypto.X25519.Mul.ARM64.mov .x0 .x19] s =
      (s.writeReg64 .x0 (s.readReg64 .x19)).advancePC := by
  simp [State.writeReg,Crypto.X25519.Mul.ARM64.mov,runDecoded,Arm64.execInstWithSvc,Arm64.execLogicalShift,
    Arm64.evalLogical,Arm64.shiftVal,Arm64.shift64,State.readReg,State.readReg64]

private theorem scalar_address_arg (s : State) (off : Word) :
    runDecoded [.adr false .x1 off] s = (s.writeReg64 .x1 (s.pc + off)).advancePC := rfl

private def scalarArgumentState (again : Bool) (s : State) : State :=
  let u := (s.writeReg64 .x0 (if again then s.sp + 144 else s.readReg64 .x19)).advancePC
  let offset := BitVec.ofInt 64 (arm64ScalarDelta - (scalarCallSite again : Int) + 8)
  let v := (u.writeReg64 .x1 (u.pc + offset)).advancePC
  (v.writeReg64 .x2 (s.sp + (if again then 0 else 144))).advancePC

private theorem scalar_arguments_effect (again : Bool) (s : State) :
    prepareScalar again s = scalarArgumentState again s := by
  have prep : prepareScalar again s =
      runDecoded [addImm .x2 .sp (if again then 0 else 144)]
        (runDecoded [.adr false .x1 (BitVec.ofInt 64 (arm64ScalarDelta - (scalarCallSite again : Int) + 8))]
          (runDecoded [if again then addImm .x0 .sp 144 else Crypto.X25519.Mul.ARM64.mov .x0 .x19] s)) := rfl
  rw [prep]
  cases again
  · simp only [Bool.false_eq_true, if_false]
    rw [scalar_input_arg, scalar_address_arg, scalar_stack_arg]
    rfl
  · simp only [if_true]
    rw [scalar_stack_arg, scalar_address_arg, scalar_stack_arg]
    rfl

private theorem scalar_arguments_projection (again : Bool) (s : State) :
    ScalarArguments again s (scalarArgumentState again s) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · cases again <;> rfl
  · rfl
  · change (s.pc+4#64) + BitVec.ofInt 64 (arm64ScalarDelta - (scalarCallSite again : Int) + 8) = _
    rw [BitVec.add_assoc]
    congr 1
    cases again <;> decide +kernel
  · change s.pc+4#64+4#64+4#64 = _
    rw [BitVec.add_assoc,BitVec.add_assoc]
    rfl
  · rfl
  · rfl
  · rfl

theorem prepared_scalar (again : Bool) (s : State) : ScalarArguments again s (prepareScalar again s) :=
  (scalar_arguments_effect again s).symm ▸ scalar_arguments_projection again s

structure ScalarEntered (again : Bool) (base : Word) (s t : State) : Prop where
  dst : t.readReg64 .x2 = s.sp + (if again then 0 else 144)
  src : t.readReg64 .x0 = if again then s.sp + 144 else s.readReg64 .x19
  scalar : t.readReg64 .x1 = base+53872#64
  pc : t.pc = scalarBase base
  lr : t.readReg64 .lr = base+BitVec.ofNat 64 (scalarCallSite again+4)
  sp : t.sp = s.sp
  mem : t.mem = s.mem
  status : t.status = s.status

theorem entered_scalar {again : Bool} {base : Word} {s : State}
    (site : s.pc = base+BitVec.ofNat 64 (scalarCallSite again-12)) :
    ScalarEntered again base s (enterScalar again s) := by
  have args := prepared_scalar again s
  let t := prepareScalar again s
  have localPC : t.pc = base+BitVec.ofNat 64 (scalarCallSite again) := by
    have reached : t.pc = s.pc+12#64 := args.pc
    rw [reached,site,BitVec.add_assoc,← BitVec.ofNat_add]
    cases again <;> rfl
  rw [enterScalar,scalarCall,call_state]
  refine ⟨args.dst,args.src,?_,?_,?_,args.sp,args.mem,args.status⟩
  · have simple : t.readReg64 .x1 = s.pc+BitVec.ofNat 64 (53884-scalarCallSite again) := args.scalar
    change t.readReg64 .x1 = _
    rw [simple,site,BitVec.add_assoc,← BitVec.ofNat_add]
    cases again <;> rfl
  · change t.pc + BitVec.ofInt 64 (arm64MulPointDelta - (scalarCallSite again : Nat)) = _
    rw [localPC,scalarBase,BitVec.add_assoc]
    cases again <;> rfl
  · have lr_read (u : State) (dest : Word) :
        ((u.writeReg64 .lr (u.pc+4#64)).setPC dest).readReg64 .lr = u.pc+4#64 := by
      simp [State.readReg64,State.writeReg64,State.setPC,Arm64.Reg.lr,Arm64.RegFile.read,Arm64.RegFile.write]
    rw [lr_read,show (prepareScalar again s).pc = _ from localPC,BitVec.add_assoc,← BitVec.ofNat_add]

theorem scalar_transfer_replay {again : Bool} {base : Word} {s : State}
    (site : s.pc = base+BitVec.ofNat 64 (scalarCallSite again-12))
    (loaded : (wrapperImageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ events,
      Crypto.Poly1305.ARM64.Replay (wrapperImageAt base .wrapper) s (scalarArgs again (scalarCallSite again))
        events (prepareScalar again s) ∧
      LinkedExecution (wrapperImageAt base) s
        (events ++ [instructionObservation (scalarCall (scalarCallSite again)) (prepareScalar again s)]) (enterScalar again s) ∧
      ScalarEntered again base s (enterScalar again s) := by
  let atBranch := prepareScalar again s
  have args := prepared_scalar again s
  have branchLive : atBranch.status = .Running := args.status.trans live
  have bytes : checkStraightLine wrapperProgram (scalarCallSite again-12)
      (scalarArgs again (scalarCallSite again)) = true := by cases again <;> decide +kernel
  obtain ⟨prior,progress⟩ := fragment_replay bytes site loaded branchLive
  have begin := replay_linked (imageAt := wrapperImageAt base) (routine := .wrapper) progress
    (checkStraightLine_permitted bytes)
  have callPC : atBranch.pc = base+BitVec.ofNat 64 (scalarCallSite again) := by
    have reached : atBranch.pc = s.pc+12#64 := args.pc
    rw [reached,site,BitVec.add_assoc,← BitVec.ofNat_add]
    cases again <;> rfl
  have bound : scalarCallSite again < 2^64 := by cases again <;> decide +kernel
  have relative : (atBranch.pc-base).toNat = scalarCallSite again := by
    rw [callPC,address_delta,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  have decode : decodeAt wrapperProgram (scalarCallSite again) =
    some (scalarCall (scalarCallSite again)) := by cases again <;> decide +kernel
  let jump := scalarCall (scalarCallSite again)
  have declared := declared_instruction arm64Instructions base atBranch.pc (scalarCallSite again) jump relative decode
  have fetch := loaded_fetch_of_fetch (prog := wrapperImageAt base .wrapper) (begin.keeps_code loaded) declared
  have endFacts := entered_scalar site
  have running : (execute jump atBranch).status = .Running := endFacts.status.trans live
  have permit : Crypto.ARM64.Linked.Operation jump := .call _
  have transfer := LinkedExecution.step (imageAt := wrapperImageAt base) (s := atBranch)
    (out := execute jump atBranch) (op := jump) (routine := .wrapper) (events := [])
    permit branchLive declared fetch (.nil _ running)
  exact ⟨prior,progress,begin.append transfer,endFacts⟩

theorem scalar_transfer {again : Bool} {base : Word} {s : State}
    (site : s.pc = base+BitVec.ofNat 64 (scalarCallSite again-12))
    (loaded : (wrapperImageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ events, LinkedExecution (wrapperImageAt base) s events (enterScalar again s) ∧
      ScalarEntered again base s (enterScalar again s) := by
  obtain ⟨_,_,run,entry⟩ := scalar_transfer_replay site loaded live
  exact ⟨_,run,entry⟩

open Crypto.AES128CTR.ARM64 (PublicRegisters needsFlags checkPublicFragment replay_public call_observation_public)

theorem paired_scalar_transfer {again : Bool} {base : Word} {s t : State}
    (pcS : s.pc = base+BitVec.ofNat 64 (scalarCallSite again-12))
    (pcT : t.pc = base+BitVec.ofNat 64 (scalarCallSite again-12))
    (loadS : (wrapperImageAt base .wrapper).CodeLoaded s.mem) (loadT : (wrapperImageAt base .wrapper).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (stack : s.sp = t.sp)
    (input : s.readReg64 .x19 = t.readReg64 .x19) :
    ∃ events, LinkedExecution (wrapperImageAt base) s events (enterScalar again s) ∧
      LinkedExecution (wrapperImageAt base) t events (enterScalar again t) ∧
      ScalarEntered again base s (enterScalar again s) ∧ ScalarEntered again base t (enterScalar again t) ∧ events.length = 4 := by
  obtain ⟨a,stepsA,runA,factsA⟩ := scalar_transfer_replay pcS loadS liveS
  obtain ⟨b,stepsB,runB,factsB⟩ := scalar_transfer_replay pcT loadT liveT
  have share : PublicRegisters [19] s t := ⟨pcS.trans pcT.symm,stack,by intro i hi; simp only [List.mem_singleton] at hi; subst i; exact input⟩
  have noFlags : needsFlags (scalarArgs again (scalarCallSite again)) = false := by cases again <;> decide +kernel
  have check : checkPublicFragment [19] (scalarArgs again (scalarCallSite again)) = true := by cases again <;> decide +kernel
  obtain ⟨agree,after⟩ := replay_public stepsA stepsB share (by simp [noFlags]) check
  have jump := call_observation_public (BitVec.ofInt 64 (arm64MulPointDelta - (scalarCallSite again : Nat))) after.pc after.stack
  have matched : a ++ [instructionObservation (scalarCall (scalarCallSite again)) (prepareScalar again s)] =
      b ++ [instructionObservation (scalarCall (scalarCallSite again)) (prepareScalar again t)] := by
    rw [agree,scalarCall,jump]
  refine ⟨_,runA,matched.symm ▸ runB,factsA,factsB,?_⟩
  rw [List.length_append,List.length_singleton,stepsA.event_count]
  cases again <;> rfl

end Crypto.BlsG1InSubgroup.ARM64
