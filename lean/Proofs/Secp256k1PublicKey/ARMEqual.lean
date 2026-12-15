import Proofs.KzgFrPow.ARMFPCR
import Proofs.Secp256k1PublicKey.GeneratorBridge
import Proofs.Secp256k1PublicKey.ARMPublicTrace
import Proofs.Secp256k1PublicKey.ARMPlatform
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Secp256k1.PublicKey.ARM64

open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Arm64 (State)
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection InstructionObservation ModeledCPUABI SameCellsOn
  nonvolatile observedAccessEvent projection_read64 caller_region_contains_offset read8_of_cell)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions savedRegister decodedEvents decodedEvents_length)
open Crypto.Poly1305.ARM64 (callerLeave modeled_abi_from_saved)
open Crypto.Baseline

set_option maxRecDepth 23000
set_option maxHeartbeats 3400000

def codeRegion (base : Address) (r : Image) : Region :=
  ⟨(imagesAt base r).base, (imagesAt base r).code.length⟩

def borrowScope (base : Address) (s : State) : BorrowScope where
  shared p :=
    (input s).Contains p ∨ (constants base).Contains p ∨ ∃ r, (codeRegion base r).Contains p
  exclusive p := (frame s).Contains p ∨ (output s).Contains p

structure Call (base : Address) where
  cpu : State
  entry : Entry base cpu
  literals : TableValues base cpu
  placement : Placement base cpu
  permissions : ScopedPermissions (borrowScope base cpu) cpu.mem

abbrev Call.Environment {base : Address} (c : Call base) := BorrowEnvironment (borrowScope base c.cpu) (fun _ => True)

def OutputMatches (s t : State) : Prop :=
  match derive (inputValue s) with
  | none => ∀ p, (output s).Contains p → t.mem.cells p = s.mem.cells p
  | some bytes => ∀ i : Fin 33, t.mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i.val) = (bytes.get i).toBitVec

structure Result {base : Address} (c : Call base) (out : State) : Prop where
  status : out.readReg64 .x0 = if (derive (inputValue c.cpu)).isSome then 0#64 else 4#64
  output : OutputMatches c.cpu out
  stack : out.sp = c.cpu.sp
  returns : out.pc = c.cpu.readReg64 .lr
  registers : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  live : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  frame : ∀ p, (borrowScope base c.cpu).protected p → ¬(borrowScope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p
  upstream : OutputMatches c.cpu out → ethlibOutput (inputValue c.cpu)
    (fun i => out.mem.read8 (c.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val))
    (∀ p, (Crypto.Secp256k1.PublicKey.ARM64.output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p)

private theorem agree_result {base : Address} (c : Call base) {ideal actual : State}
    (r : Result c ideal) (cpu : CPUProjection ideal = CPUProjection actual)
    (cells : SameCellsOn (borrowScope base c.cpu).protected ideal.mem actual.mem) : Result c actual := by
  have reg (r : Arm64.Reg) : actual.readReg64 r = ideal.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun state : State => state.readReg64 r) cpu).symm
  refine ⟨(reg _).trans r.status, ?_, (congrArg State.sp cpu).symm.trans r.stack,
    (congrArg State.pc cpu).symm.trans r.returns, fun i => (reg _).trans (r.registers i),
    (congrArg State.status cpu).symm.trans r.live, ?_, ?_, fun h => ethlibOutput_of_local _ _ _ h⟩
  · have wanted := r.output
    unfold OutputMatches at wanted ⊢
    cases h : derive (inputValue c.cpu) with
    | none =>
      rw [h] at wanted
      intro p here
      exact (cells p (.inr (.inr here))).symm.trans (wanted p here)
    | some data =>
      rw [h] at wanted
      intro i
      let p := c.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val
      have inside : (output c.cpu).Contains p := caller_region_contains_offset _ c.entry.outputWrite.valid i.val i.isLt
      exact (read8_of_cell p (cells p (.inr (.inr inside))).symm).trans (wanted i)
  · have saved : nonvolatile actual = nonvolatile ideal := by
      funext i
      exact reg _
    exact ⟨saved.trans r.abi.nonvolatile, (congrArg State.sp cpu).symm.trans r.abi.stack,
      (congrArg State.vregs cpu).symm.trans r.abi.vectors, (congrArg State.fpsr cpu).symm.trans r.abi.fpsr,
      (congrArg State.tpidrEl0 cpu).symm.trans r.abi.threadPointer⟩
  · intro p owned readonly
    exact (cells p owned).symm.trans (r.frame p owned readonly)

private theorem accepted_result {base : Address} {c : Call base} {t : State} {events : List InstructionObservation}
    {data : Vector UInt8 33} (path : LinkedExecution (imagesAt base) c.cpu events t)
    (r : Accepted c.cpu t data) (reference : derive (inputValue c.cpu) = some data) : Result c t := by
  refine ⟨?_, ?_, r.stack, r.pc, r.saved, r.live, modeled_abi_from_saved (platform_frame path) r.stack r.saved, ?_, fun h => ethlibOutput_of_local _ _ _ h⟩
  · rw [reference]
    exact r.status
  · unfold OutputMatches
    rw [reference]
    exact r.output
  · intro p _ readonly
    exact r.outside p (fun hit => readonly (.inl hit)) (fun hit => readonly (.inr hit))

private theorem rejected_result {base : Address} {c : Call base} {t : State} {events : List InstructionObservation}
    (path : LinkedExecution (imagesAt base) c.cpu events t) (r : Rejected c.cpu t)
    (bad : valid (inputValue c.cpu) = false) : Result c t := by
  have reference : derive (inputValue c.cpu) = none := by simp [derive, bad]
  refine ⟨?_, ?_, r.stack, r.pc, r.saved, r.live, modeled_abi_from_saved (platform_frame path) r.stack r.saved, ?_, fun h => ethlibOutput_of_local _ _ _ h⟩
  · rw [reference]
    exact r.status
  · unfold OutputMatches
    rw [reference]
    intro p inside
    exact r.outside p (fun off => c.entry.frameOutput p ⟨off, inside⟩)
  · intro p _ readonly
    exact r.outside p (fun hit => readonly (.inl hit))

theorem scheduled_fpcr {base : Address} (c : Call base) (env : c.Environment) {out : Arm64.State}
    {events : List InstructionObservation}
    (scheduled : Crypto.ARM64.Linked.LinkedSchedule (imagesAt base) env 0 c.cpu events out)
    (fpcr : BitVec 32) : FramedSchedule (imagesAt base) env modelStep (modelEnvironment env) 0
      ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩ :=
  lift_schedule scheduled fpcr

def Executed {base : Address} (c : Call base) (env : c.Environment)
    (events : List InstructionObservation) (out : State) : Prop :=
  LinkedSchedule (imagesAt base) env 0 c.cpu events out ∧
  ∀ fpcr, FramedSchedule (imagesAt base) env modelStep (modelEnvironment env) 0
    ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩

private theorem realize {base : Address} (c : Call base) (env : c.Environment) {ideal : State}
    {events : List InstructionObservation} (path : LinkedExecution (imagesAt base) c.cpu events ideal)
    (r : Result c ideal) :
    ∃ actual, Executed c env events actual ∧ Result c actual ∧
      ∀ event ∈ events, CallAccess (borrowScope base c.cpu) (observedAccessEvent event) := by
  obtain ⟨actual, run, cpu, memory⟩ := path.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨actual, ⟨run, scheduled_fpcr c env run⟩, agree_result c r cpu memory, path.borrowed_accesses c.permissions⟩

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => borrowScope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick cpu := env.accesses tick cpu trivial
  result := Result
  stepBound _ := 4581503
  scheduled := fun {base} c env events out => Executed c env events out
  costed := fun {base} c env _ events out cost =>
    Executed c env events out ∧ cost = events.length
  samePublic := fun a b => SamePublic a.cpu b.cpu

namespace secp256k1_public_key

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    cases decision : valid (inputValue c.cpu) with
    | false =>
      obtain ⟨path, rejected⟩ := rejected_replay c.entry decision
      obtain ⟨actual, scheduled, correct, access⟩ := realize c env path (rejected_result path rejected decision)
      refine ⟨actual, _, scheduled, ?_, correct,
        fun e he a ha => (List.mem_singleton.mp ha).symm ▸ access e he⟩
      change ((decodedEvents openingCode c.cpu ++ decodedEvents gate (entered c.cpu)) ++
        decodedEvents (callerLeave 288) (tested c.cpu)).length ≤ 4581503
      simp only [List.length_append, decodedEvents_length]
      decide +kernel
    | true =>
      obtain ⟨ideal, events, data, path, accepted, reference, bound⟩ :=
        accepted_replay c.entry c.literals c.placement decision
      obtain ⟨actual, scheduled, correct, access⟩ := realize c env path (accepted_result path accepted reference)
      exact ⟨actual, events, scheduled, bound, correct, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ access e he⟩
  · intro base a b envA envB same _
    cases decision : valid (inputValue a.cpu) with
    | false =>
      obtain ⟨events, pathA, pathB⟩ := rejected_pair a.entry b.entry same decision
      obtain ⟨outA, ranA, _, _⟩ := pathA.scheduled envA a.permissions 0 a.cpu rfl (fun _ _ => rfl)
      obtain ⟨outB, ranB, _, _⟩ := pathB.scheduled envB b.permissions 0 b.cpu rfl (fun _ _ => rfl)
      exact ⟨outA, outB, events, events.length, ⟨⟨ranA, scheduled_fpcr a envA ranA⟩, rfl⟩, ⟨⟨ranB, scheduled_fpcr b envB ranB⟩, rfl⟩⟩
    | true =>
      obtain ⟨_, _, events, pathA, pathB⟩ :=
        accepted_pair a.entry b.entry a.literals b.literals a.placement b.placement same decision
      obtain ⟨outA, ranA, _, _⟩ := pathA.scheduled envA a.permissions 0 a.cpu rfl (fun _ _ => rfl)
      obtain ⟨outB, ranB, _, _⟩ := pathB.scheduled envB b.permissions 0 b.cpu rfl (fun _ _ => rfl)
      exact ⟨outA, outB, events, events.length, ⟨⟨ranA, scheduled_fpcr a envA ranA⟩, rfl⟩, ⟨⟨ranB, scheduled_fpcr b envB ranB⟩, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

#print axioms equal

end secp256k1_public_key
end Crypto.Secp256k1.PublicKey.ARM64
