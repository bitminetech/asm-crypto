import Proofs.X86_64.SHAConfidentiality
import Proofs.StatelessBaseline

namespace Crypto.X86_64.SHA
open X86 Crypto.Reference Crypto.Baseline

def Serial : Prop :=
  ∀ {base : Val} {s : Cpu} {message : ByteList} {extent : Nat}
    {authority : Authority} (entry : CallerEntry base s message extent authority),
    ∃ out events,
      runObserved base (nativeCallCode message.bytes).length s = some (out, events) ∧
      events.map Event.instruction = nativeCallCode message.bytes ∧ NativeResult s out message.bytes ∧
      (∀ p, ¬ (callMemory base s extent).frame.Contains p →
        ¬ (callMemory base s extent).digest.Contains p → out.mem.read p = s.mem.read p) ∧
      outputBytes out.mem (s.regs.get .rsi) = EthLib.Cryptography.Hash.Sha256.Spec.hash message.bytes

def PublicSerial : Prop :=
  ∀ {base s t out other data data' left right}
    (entry : NativeEntry base s data) (entry' : NativeEntry base t data')
    (sameInputs : PublicInputs s t) (size : data.size = data'.size)
    (l : runObserved base (nativeCallCode data).length s = some (out,left))
    (r : runObserved base (nativeCallCode data').length t = some (other,right))
    (tape : left.map Event.instruction = nativeCallCode data)
    (tape' : right.map Event.instruction = nativeCallCode data')
    (result : NativeResult s out data) (result' : NativeResult t other data'),
    left = right

def Concurrent : Prop :=
  ∀ {base s message extent authority}
    (entry : CallerEntry base s message extent authority)
    (env : Environment (protectedBytes base s extent)) (tick : Nat),
    ∃ out events, runScheduled base env (nativeCallCode message.bytes).length tick s = some (out,events) ∧
      (∃ serial, runObserved base (nativeCallCode message.bytes).length s = some (serial,events) ∧
        events.map Event.instruction = nativeCallCode message.bytes ∧ NativeResult s serial message.bytes) ∧
      out.stopped = false ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      out.regs.get .rsp = s.regs.get .rsp + 8 ∧ out.regs.get .rax = 0 ∧
      (∀ reg, ShouldPreserve reg → out.regs.get reg = s.regs.get reg) ∧
      stablePlatform out = stablePlatform s ∧
      AuthorizedTrace base s extent authority events ∧
      (∀ e ∈ events, ∀ j < e.instruction.len,
        protectedBytes base s extent (e.observation.pc + BitVec.ofNat 64 j) ∧
        authority.executable (e.observation.pc + BitVec.ofNat 64 j) ∧
        X86.canonical (e.observation.pc + BitVec.ofNat 64 j) = true) ∧
      (∀ e ∈ events, Crypto.Baseline.CallAccess (borrowScope base s extent) e.report) ∧
      outputBytes out.mem (s.regs.get .rsi) = EthLib.Cryptography.Hash.Sha256.Spec.hash message.bytes

def ScheduledTiming : Prop :=
  ∀ {base s t message message' extent extent' authority authority'}
    (entry : CallerEntry base s message extent authority) (entry' : CallerEntry base t message' extent' authority')
    (sameInputs : PublicInputs s t) (size : message.bytes.size = message'.bytes.size)
    (env : Environment (protectedBytes base s extent)) (env' : Environment (protectedBytes base t extent'))
    (tick tick' : Nat) (cost : Event → Nat),
    ∃ l r left right,
      runScheduled base env (nativeCallCode message.bytes).length tick s = some (l,left) ∧
      runScheduled base env' (nativeCallCode message'.bytes).length tick' t = some (r,right) ∧
      left = right ∧ (left.map cost).sum = (right.map cost).sum

def RaceFree : Prop :=
  ∀ {base s extent e environment}
    (call : Crypto.Baseline.CallAccess (borrowScope base s extent) (Event.report e))
    (outside : Crypto.Baseline.EnvironmentAccess (borrowScope base s extent) environment),
    ¬ Crypto.Baseline.DataRace (Event.report e) environment


def Disclosure : Prop :=
  ∀ {base s message extent authority} (_ : CallerEntry base s message extent authority),
    ∀ {out events}, runObserved base (nativeCallCode message.bytes).length s = some (out, events) →
      outputBytes out.mem (s.regs.get .rsi) =
        EthLib.Cryptography.Hash.Sha256.Spec.hash message.bytes ∧
      ∀ p, ¬ (callMemory base s extent).frame.Contains p →
        ¬ (callMemory base s extent).digest.Contains p → out.mem.read p = s.mem.read p

private theorem disclosure : Disclosure := by
  intro base s message extent authority entry out events ran
  obtain ⟨actual, trace, observed, _, _, frame, digest⟩ := native_typed_first_return entry
  rw [observed] at ran
  cases ran
  exact ⟨digest, frame⟩

def InstructionBound : Prop :=
  ∀ {base s message extent authority} (_ : CallerEntry base s message extent authority),
    ∀ (env : Environment (protectedBytes base s extent)) (tick : Nat),
      ∃ out events, runScheduled base env (nativeCallCode message.bytes).length tick s = some (out, events) ∧
        events.length = (nativeCallCode message.bytes).length

private theorem instruction_bound : InstructionBound := by
  intro base s message extent authority entry env tick
  obtain ⟨out, events, run, ⟨_, _, tape, _⟩, _⟩ := native_scheduled_first_return entry env tick
  exact ⟨out, events, run, by simpa only [List.length_map] using congrArg List.length tape⟩

def Leaf : Prop :=
  ∀ {base s message extent authority} (_ : CallerEntry base s message extent authority),
    ∀ (env : Environment (protectedBytes base s extent)) (tick : Nat),
      ∃ out events, runScheduled base env (nativeCallCode message.bytes).length tick s = some (out, events) ∧
        ∀ event ∈ events, localForm event.instruction = true

private theorem leaf : Leaf := by
  intro base s message extent authority entry env tick
  obtain ⟨out, events, run, ⟨_, _, tape, _⟩, _⟩ := native_scheduled_first_return entry env tick
  refine ⟨out, events, run, fun event member => ?_⟩
  have imageStep := List.mem_map_of_mem (f := Event.instruction) member
  rw [tape] at imageStep
  exact List.all_eq_true.mp (native_tape_local message.bytes) _ imageStep

def requirements : Crypto.Baseline.Stateless.Requirements where
  referenceAndSafety := Serial ∧ InstructionBound
  concurrentExecution := Concurrent
  publicControlAndAddresses := PublicSerial
  permittedDisclosures := Disclosure
  instructionTiming := ScheduledTiming ∧ InstructionBound
  leafAndEffects := Leaf ∧ RaceFree

theorem equal : Crypto.Baseline.Stateless.Equal requirements where
  referenceAndSafety := ⟨@native_typed_first_return, instruction_bound⟩
  concurrentExecution := @native_scheduled_first_return
  publicControlAndAddresses := @native_observed_trace_eq
  permittedDisclosures := disclosure
  instructionTiming := ⟨@native_scheduled_noninterference, instruction_bound⟩
  leafAndEffects := ⟨leaf, @report_race_free⟩

end Crypto.X86_64.SHA
