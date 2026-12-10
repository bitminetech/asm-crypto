import Proofs.BlsG1Add.ARMStandardDoubling
import Proofs.BlsG1Add.Representation

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Add.Standard.ARM64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.ARM64 (layout)
open Crypto.BlsG1Add.StandardImage (arm64DoubleDelta)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (call_state fragment_replay checkStraightLine_permitted)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFpNeg (modulus)

abbrev FamilyPath (base : Word) :=
  Crypto.ARM64.Linked.LinkedExecution (fun i : Image => i.program base)

theorem to_family_path {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (path : LinkedExecution base s events t) : FamilyPath base s events t := by
  induction path with
  | nil s live => exact .nil _ live
  | @step _ _ op routine _ allowed running site fetched _ ih =>
    have grant : Crypto.ARM64.Linked.Operation op := by
      cases allowed with
      | localStep ok => exact .localStep ok
      | call d => exact .call d
    exact .step (routine := routine) grant running site fetched ih

def doubleArguments (s : Arm64.State) : Arm64.State := runDecoded doubleArgs s

structure DoublerArgumentFacts (s t : Arm64.State) : Prop where
  dst : t.readReg64 .x1 = s.sp + 288#64
  src : t.readReg64 .x0 = s.readReg64 .x19
  x19 : t.readReg64 .x19 = s.readReg64 .x19
  x20 : t.readReg64 .x20 = s.readReg64 .x20
  x21 : t.readReg64 .x21 = s.readReg64 .x21
  sp : t.sp = s.sp
  mem : t.mem = s.mem
  pc : t.pc = s.pc + 8#64
  live : t.status = s.status

theorem double_arguments (s : Arm64.State) : DoublerArgumentFacts s (doubleArguments s) := by
  constructor <;>
    simp (config := {decide := true}) [doubleArguments, doubleArgs, runDecoded,
      Crypto.Poly1305.ARM64.addImm, Crypto.BlsFp12Conjugate.ARM64.move,
      Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.State.advancePC, addWithCarry64_add, BitVec.add_assoc]

def doubleCall : Arm64.Instr := .bl (BitVec.ofInt 64 (Crypto.BlsG1Add.StandardImage.arm64DoubleDelta - 516))

def doubleEntered (s : Arm64.State) : Arm64.State := execute doubleCall (doubleArguments s)

theorem double_entered_memory (s : Arm64.State) : (doubleEntered s).mem = s.mem := by
  rw [doubleEntered, doubleCall, call_state]
  exact (double_arguments s).mem


private theorem call_link (s : Arm64.State) (d : Word) :
    (execute (.bl d) s).readReg64 .lr = s.pc+4#64 := by
  rw [call_state]
  simp [Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64,
    Arm64.RegFile.read, Arm64.RegFile.write]

theorem linked_double_call {base : Word} {i s : Arm64.State}
    (ready : AtWrapper base i s 508) (canonical : ∀ j, inputValue (layout i) s.mem false j < modulus) :
    ∃ events, FamilyPath base s events (doubleEntered s) ∧ AtDouble base i (doubleEntered s) ∧
      events = decodedEvents doubleArgs s ++ [instructionObservation doubleCall (doubleArguments s)] := by
  have args := double_arguments s
  have liveArgs : (doubleArguments s).status = .Running := args.live.trans ready.live
  obtain ⟨events, replay⟩ := fragment_replay local_sites.2.1 ready.pc (ready.code .wrapper) liveArgs
  have code := loaded_after_replay replay (checkStraightLine_permitted local_sites.2.1) ready.code
  have callPC : (doubleArguments s).pc = base + 516#64 := by
    rw [args.pc, ready.pc, BitVec.add_assoc]
    rfl
  have branch := fetched_call (site := 516) callPC (by decide) liveArgs (code .wrapper) local_sites.2.2.1
  have mem : (doubleEntered s).mem = s.mem := by
    rw [doubleEntered, doubleCall, call_state]
    exact args.mem
  have after : AtDouble base i (doubleEntered s) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [doubleEntered, doubleCall, call_state]
      exact ⟨args.x19.trans ready.pointers.first, args.x20.trans ready.pointers.second,
        args.x21.trans ready.pointers.dst, args.sp.trans ready.pointers.work⟩
    · rw [doubleEntered, doubleCall, call_state]
      exact liveArgs
    · rw [show ImagesLoaded base (doubleEntered s) ↔ ImagesLoaded base s from by
        unfold ImagesLoaded; rw [mem]]
      exact ready.code
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [mem]
      exacts [ready.context.perms, ready.context.readable, ready.context.modulus, ready.context.inverse]
    · rw [mem]
      exact canonical
    · rw [doubleEntered, doubleCall, call_state]
      change (doubleArguments s).pc + _ = doubleBase base
      rw [callPC, doubleBase, BitVec.add_assoc]
      rfl
    · rw [doubleEntered, doubleCall, call_state]
      exact args.src.trans ready.pointers.first
    · rw [doubleEntered, doubleCall, call_state]
      exact args.dst.trans (congrArg (· + 288#64) ready.pointers.work)
    · rw [doubleEntered, doubleCall, call_link, callPC, BitVec.add_assoc]
      rfl
  exact ⟨_, to_family_path ((replay_linked (routine := .wrapper) replay
    (checkStraightLine_permitted local_sites.2.1)).append branch), after,
    congrArg (· ++ [instructionObservation doubleCall (doubleArguments s)]) replay.decoded_events⟩

end Crypto.BlsG1Add.Standard.ARM64
