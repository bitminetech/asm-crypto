import Proofs.ARM64.SHAAuthorizedTrace
import Proofs.StatelessBaseline

namespace Crypto.ARM64.SHA
open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline

def Serial : Prop :=
  ∀ {base : Address} {s : Crypto.ARM64.CallFrame.State}
    {message : ByteList} {extent : Nat} {authority : Authority}
    (entry : CallerEntry base s.cpu message extent authority),
    ∃ out events,
      runFramed base events.length s = some (out, events) ∧
      ObservedSteps base s.cpu out.cpu events true ∧
      NativeResult s.cpu out.cpu message.bytes ∧ out.fpcr = s.fpcr ∧
      (∀ p, ¬ (callMemory base s.cpu extent).frame.Contains p →
        ¬ (callMemory base s.cpu extent).digest.Contains p → out.cpu.mem.cells p = s.cpu.mem.cells p) ∧
      ∃ digest : Vector UInt8 32,
        Crypto.ARM64.Imported.memoryBytes32 out.cpu.mem (s.cpu.readReg64 .x1) = digest.map UInt8.toBitVec ∧
        EthLib.Base.packBytes digest = EthLib.Cryptography.Hash.Sha256.Spec.hash message.bytes

def Concurrent : Prop :=
  ∀ {base message extent authority}
    (s : Crypto.ARM64.CallFrame.State) (entry : CallerEntry base s.cpu message extent authority)
    (env : Environment (accessedBytes base s.cpu message extent)) (tick : Nat),
    ∃ out events, runScheduledFramed base env events.length tick s = some (out,events) ∧
      Footprint (accessedBytes base s.cpu message extent) events ∧
      out.fpcr = s.fpcr ∧ out.cpu.fpsr = s.cpu.fpsr ∧ out.cpu.tpidrEl0 = s.cpu.tpidrEl0 ∧
      Crypto.ARM64.Imported.nonvolatile out.cpu = Crypto.ARM64.Imported.nonvolatile s.cpu ∧
      PreservedVectors s.cpu out.cpu ∧
      out.cpu.pc = s.cpu.readReg64 .x30 ∧ out.cpu.status = .Running ∧ out.cpu.sp = s.cpu.sp ∧
      out.cpu.readReg64 .x0 = 0 ∧
      Crypto.ARM64.Imported.memoryBytes32 out.cpu.mem (s.cpu.readReg64 .x1) =
        (EthLib.Cryptography.Hash.Sha256.hash32 message.bytes).map UInt8.toBitVec ∧
      EthLib.Base.packBytes (EthLib.Cryptography.Hash.Sha256.hash32 message.bytes) =
        EthLib.Cryptography.Hash.Sha256.Spec.hash message.bytes

def PublicSerial : Prop :=
  ∀ {base s t data data'}
    (entry : NativeEntry base s data) (entry' : NativeEntry base t data')
    (same : PublicInputs s t) (size : data.size = data'.size) (cost : Event → Nat),
    ∃ out other left right,
      runObserved base left.length s = some (out,left) ∧
      runObserved base right.length t = some (other,right) ∧
      left = right ∧ (left.map cost).sum = (right.map cost).sum

def ScheduledTiming : Prop :=
  ∀ {base s t message message' extent extent' authority authority'}
    (entry : CallerEntry base s message extent authority) (entry' : CallerEntry base t message' extent' authority')
    (same : PublicInputs s t) (size : message.bytes.size = message'.bytes.size)
    (env : Environment (accessedBytes base s message extent))
    (env' : Environment (accessedBytes base t message' extent'))
    (tick tick' : Nat) (cost : Event → Nat),
    ∃ out other left right,
      runScheduled base env left.length tick s = some (out,left) ∧
      runScheduled base env' right.length tick' t = some (other,right) ∧
      left = right ∧ (left.map cost).sum = (right.map cost).sum

def AuthorityPreserved : Prop :=
  ∀ {base s message extent authority}
    (entry : CallerEntry base s message extent authority)
    (env : Environment (accessedBytes base s message extent)) (tick : Nat),
    ∃ out events, runScheduled base env events.length tick s = some (out,events) ∧
      DirectionalFootprint (callMemory base s extent).image.Contains
        ((callMemory base s extent).reads message) (callMemory base s extent).scope.exclusive events ∧
      (∀ e ∈ events, ∀ j < 4, authority.executable (e.observation.pc + BitVec.ofNat 64 j)) ∧
      (∀ e ∈ events, ∀ a ∈ e.observation.accesses,
        a.WithinFootprint authority.readable authority.writable) ∧
      (∀ e ∈ events, Crypto.Baseline.CallAccess (callMemory base s extent).scope e.report)

def RaceFree : Prop :=
  ∀ {base s extent e environment}
    (call : Crypto.Baseline.CallAccess (callMemory base s extent).scope (Event.report e))
    (outside : Crypto.Baseline.EnvironmentAccess (callMemory base s extent).scope environment),
    ¬ Crypto.Baseline.DataRace (Event.report e) environment

def InstructionBound : Prop :=
  ∀ {base s message extent authority} (entry : CallerEntry base s message extent authority),
    ∃ steps : Nat,
      ∀ {t message' extent' authority'} (entry' : CallerEntry base t message' extent' authority'),
        PublicInputs s t → message.bytes.size = message'.bytes.size →
        ∀ (env : Environment (accessedBytes base t message' extent')) (tick : Nat),
          ∃ out events, runScheduled base env steps tick t = some (out, events) ∧
            events.length = steps


def Disclosure : Prop :=
  ∀ {base s message extent authority} (_ : CallerEntry base s message extent authority),
    ∀ {out events}, ObservedSteps base s out events true →
      Crypto.ARM64.Imported.memoryBytes32 out.mem (s.readReg64 .x1) =
        (EthLib.Cryptography.Hash.Sha256.hash32 message.bytes).map UInt8.toBitVec ∧
      ∀ p, ¬ (callMemory base s extent).frame.Contains p →
        ¬ (callMemory base s extent).digest.Contains p → out.mem.cells p = s.mem.cells p

private theorem disclosure : Disclosure := by
  intro base s message extent authority entry out events ran
  obtain ⟨actual, trace, _, observed, result, _, frame, _⟩ :=
    native_typed_first_return (s := ⟨s, 0⟩) entry
  have eq := (observed.first_return_unique ran).1
  exact ⟨eq ▸ result.digest, eq ▸ frame⟩

def Leaf : Prop :=
  ∀ {base s out events}, ObservedSteps base s out events true →
    ∀ e ∈ events, localInstruction e.instruction = true

private theorem local_instructions {base s out events returned}
    (path : ObservedSteps base s out events returned) :
    ∀ e ∈ events, localInstruction e.instruction = true := by
  induction path with
  | done => simp
  | step _ _ local_ _ _ ih =>
    intro e member
    rcases List.mem_cons.mp member with rfl | rest
    · exact local_
    · exact ih e rest
  | ret _ _ local_ _ =>
    intro e member
    have same := List.mem_singleton.mp member
    subst e
    exact local_

private theorem leaf : Leaf := fun path => local_instructions path

def requirements : Crypto.Baseline.Stateless.Requirements where
  referenceAndSafety := Serial ∧ AuthorityPreserved
  concurrentExecution := Concurrent ∧ AuthorityPreserved
  publicControlAndAddresses := PublicSerial
  permittedDisclosures := Disclosure
  instructionTiming := ScheduledTiming ∧ InstructionBound
  leafAndEffects := Leaf ∧ RaceFree

theorem equal : Crypto.Baseline.Stateless.Equal requirements where
  referenceAndSafety := ⟨@native_typed_first_return, @native_schedule_authorized⟩
  concurrentExecution := ⟨@native_borrowed_scheduled_framed, @native_schedule_authorized⟩
  publicControlAndAddresses := @native_serial_noninterference
  permittedDisclosures := disclosure
  instructionTiming := ⟨@native_scheduled_noninterference, @native_public_instruction_bound⟩
  leafAndEffects := ⟨leaf, @report_race_free⟩

end Crypto.ARM64.SHA
