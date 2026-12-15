import Proofs.Secp256k1ECDH.ARMPair
import Proofs.Secp256k1ECDH.ARMPublicTrace
import Proofs.Secp256k1ECDH.ARMPlatform
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Secp256k1.ECDH.ARM64

open Arm64 (State)
open Crypto.Secp256k1.PublicKey (valid)

open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection InstructionObservation ModeledCPUABI SameCellsOn
  nonvolatile observedAccessEvent projection_read64 caller_region_contains_offset read8_of_cell)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions savedRegister decodedEvents decodedEvents_length)
open Crypto.Poly1305.ARM64 (callerLeave modeled_abi_from_saved)
open Crypto.Baseline

attribute [local irreducible] LiftX.lift initialKey

set_option maxRecDepth 23000
set_option maxHeartbeats 3400000

def codeRegion (base : Address) (r : Image) : Region :=
  ⟨(imagesAt base r).base, (imagesAt base r).code.length⟩

def borrowScope (base : Address) (s : State) : BorrowScope where
  shared p :=
    (peerInput s).Contains p ∨ (input s).Contains p ∨ (constants base).Contains p ∨ ∃ r, (codeRegion base r).Contains p
  exclusive p := (frame s).Contains p ∨ (output s).Contains p

structure Call (base : Address) where
  cpu : State
  entry : Initial base cpu
  loader : LiftRequirements base cpu
  literals : TableValues base cpu
  placement : Placement base cpu
  permissions : ScopedPermissions (borrowScope base cpu) cpu.mem

abbrev Call.Environment {base : Address} (c : Call base) := BorrowEnvironment (borrowScope base c.cpu) (fun _ => True)

def expected (s : State) := derive (initialKey s) (inputValue s)

def statusCode : Outcome → BitVec 64
  | .invalidPeer => 5#64
  | .invalidScalar => 4#64
  | .shared _ => 0#64

def OutputMatches (s t : State) : Prop :=
  match expected s with
  | .shared bytes => ∀ i : Fin 33, t.mem.read8 (s.readReg64 .x2 + BitVec.ofNat 64 i.val) = (bytes.get i).toBitVec
  | _ => ∀ p, (output s).Contains p → t.mem.cells p = s.mem.cells p

structure Result {base : Address} (c : Call base) (out : State) : Prop where
  status : out.readReg64 .x0 = statusCode (expected c.cpu)
  output : OutputMatches c.cpu out
  stack : out.sp = c.cpu.sp
  returns : out.pc = c.cpu.readReg64 .lr
  registers : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  live : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  frame : ∀ p, (borrowScope base c.cpu).protected p → ¬(borrowScope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem agree_result {base : Address} (c : Call base) {ideal actual : State}
    (r : Result c ideal) (cpu : CPUProjection ideal = CPUProjection actual)
    (cells : SameCellsOn (borrowScope base c.cpu).protected ideal.mem actual.mem) : Result c actual := by
  have reg (r : Arm64.Reg) : actual.readReg64 r = ideal.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun state : State => state.readReg64 r) cpu).symm
  refine ⟨(reg _).trans r.status, ?_, (congrArg State.sp cpu).symm.trans r.stack,
    (congrArg State.pc cpu).symm.trans r.returns, fun i => (reg _).trans (r.registers i),
    (congrArg State.status cpu).symm.trans r.live, ?_, ?_⟩
  · have wanted := r.output
    unfold OutputMatches at wanted ⊢
    cases h : expected c.cpu with
    | invalidPeer | invalidScalar =>
      rw [h] at wanted
      intro p here
      exact (cells p (.inr (.inr here))).symm.trans (wanted p here)
    | shared data =>
      rw [h] at wanted
      intro i
      let p := c.cpu.readReg64 .x2 + BitVec.ofNat 64 i.val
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
    (r : Accepted c.cpu t data) (reference : expected c.cpu = .shared data) : Result c t := by
  refine ⟨?_, ?_, r.stack, r.pc, r.saved, r.live, modeled_abi_from_saved (platform_frame path) r.stack r.saved, ?_⟩
  · rw [reference]
    exact r.status
  · unfold OutputMatches
    rw [reference]
    exact r.output
  · intro p _ readonly
    exact r.outside p (fun hit => readonly (.inl hit)) (fun hit => readonly (.inr hit))

private theorem rejected_result {base : Address} {c : Call base} {t : State} {events : List InstructionObservation}
    (path : LinkedExecution (imagesAt base) c.cpu events t) (r : Rejected c.cpu t)
    (reference : expected c.cpu = .invalidScalar) : Result c t := by
  refine ⟨?_, ?_, r.stack, r.pc, r.saved, r.live, modeled_abi_from_saved (platform_frame path) r.stack r.saved, ?_⟩
  · rw [reference]
    exact r.status
  · unfold OutputMatches
    rw [reference]
    intro p inside
    exact r.outside p (fun off => c.entry.frameOutput p ⟨off, inside⟩)
  · intro p _ readonly
    exact r.outside p (fun hit => readonly (.inl hit))

private theorem invalid_peer_result {base : Address} {c : Call base} {t : State} {events : List InstructionObservation}
    (path : LinkedExecution (imagesAt base) c.cpu events t) (r : PeerRejected c.cpu t)
    (reference : expected c.cpu = .invalidPeer) : Result c t := by
  refine ⟨?_, ?_, r.stack, r.pc, r.saved, r.live, modeled_abi_from_saved (platform_frame path) r.stack r.saved, ?_⟩
  · rw [reference]
    exact r.status
  · unfold OutputMatches
    rw [reference]
    intro p inside
    exact r.outside p (fun off => c.entry.frameOutput p ⟨off, inside⟩)
  · intro p _ readonly
    exact r.outside p (fun hit => readonly (.inl hit))

private theorem realize {base : Address} (c : Call base) (env : c.Environment) {ideal : State}
    {events : List InstructionObservation} (path : LinkedExecution (imagesAt base) c.cpu events ideal)
    (r : Result c ideal) :
    ∃ actual, LinkedSchedule (imagesAt base) env 0 c.cpu events actual ∧ Result c actual ∧
      ∀ event ∈ events, CallAccess (borrowScope base c.cpu) (observedAccessEvent event) := by
  obtain ⟨actual, run, cpu, memory⟩ := path.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨actual, run, agree_result c r cpu memory, path.borrowed_accesses c.permissions⟩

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
  stepBound _ := LiftX.ARM64.stepBound + 4581600
  scheduled := fun {base} c env events out => LinkedSchedule (imagesAt base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (imagesAt base) env 0 c.cpu events out ∧ cost = events.length
  samePublic := fun a b => PublicInputs a.cpu b.cpu

namespace secp256k1_ecdh

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨t,events,run,ready,count⟩ := validated c.entry c.placement c.loader
    cases peer : basePoint (initialKey c.cpu) with
    | none =>
      obtain ⟨path, r⟩ := peer_rejected c.entry run ready peer
      have ref : expected c.cpu = .invalidPeer := by rw [expected,derive_eq,peer]
      obtain ⟨actual, scheduled, correct, access⟩ := realize c env path (invalid_peer_result path r ref)
      refine ⟨actual, _, scheduled, ?_, correct,
        fun e he a ha => (List.mem_singleton.mp ha).symm ▸ access e he⟩
      change (events ++ decodedEvents (callerLeave 288) t).length ≤ LiftX.ARM64.stepBound + 4581600
      rw [List.length_append,decodedEvents_length]
      change events.length + 8 ≤ LiftX.ARM64.stepBound + 4581600
      omega
    | some q =>
      letI : Prefix c.cpu := completePrefix c.cpu t events q
      have entry : Entry base c.cpu := peer_accepted c.entry run ready count peer
      cases decision : valid (inputValue c.cpu) with
      | false =>
        obtain ⟨path,r⟩ := rejected_replay entry decision
        have ref : expected c.cpu = .invalidScalar := by simp [expected,derive_eq,peer,decision]
        obtain ⟨actual, scheduled, correct, access⟩ := realize c env path (rejected_result path r ref)
        refine ⟨actual, _, scheduled, ?_, correct,
          fun e he a ha => (List.mem_singleton.mp ha).symm ▸ access e he⟩
        change ((prefixEvents c.cpu ++ decodedEvents gate (entered c.cpu)) ++
          decodedEvents (callerLeave 288) (tested c.cpu)).length ≤ LiftX.ARM64.stepBound + 4581600
        simp only [List.length_append,decodedEvents_length]
        change (prefixEvents c.cpu).length + 13 + 8 ≤ LiftX.ARM64.stepBound + 4581600
        have := entry.count
        omega
      | true =>
        obtain ⟨ideal, trace, data, path, r, ref, bound⟩ :=
          accepted_replay entry c.literals c.placement decision
        obtain ⟨actual, scheduled, correct, access⟩ := realize c env path (accepted_result path r ref)
        exact ⟨actual,trace,scheduled,bound,correct,fun e he a ha => (List.mem_singleton.mp ha).symm ▸ access e he⟩
  · intro base a b envA envB same _
    obtain ⟨_,_,events,pathA,pathB⟩ :=
      paired a.entry b.entry a.placement b.placement a.loader b.loader a.literals b.literals same
    obtain ⟨outA, ranA, _, _⟩ := pathA.scheduled envA a.permissions 0 a.cpu rfl (fun _ _ => rfl)
    obtain ⟨outB, ranB, _, _⟩ := pathB.scheduled envB b.permissions 0 b.cpu rfl (fun _ _ => rfl)
    exact ⟨outA, outB, events, events.length, ⟨ranA, rfl⟩, ⟨ranB, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

#print axioms equal

end secp256k1_ecdh
end Crypto.Secp256k1.ECDH.ARM64
