import Proofs.SHA256.AllEqual

set_option autoImplicit true

/-! Contract checked against the named profile claims in a separate Lean invocation. -/

namespace Crypto.ARM64.SHA
open Crypto.ARM64.Imported Crypto.ARM64.PlatformProfile Crypto.Reference Crypto.Baseline

example {base : Address} {s : Crypto.ARM64.CallFrame.State}
    {message : ByteList} {extent : Nat} {authority : Authority}
    (entry : CallerEntry base s.cpu message extent authority) :
    ∃ out events,
      runFramed base events.length s = some (out, events) ∧
      ObservedSteps base s.cpu out.cpu events true ∧
      NativeResult s.cpu out.cpu message.bytes ∧ out.fpcr = s.fpcr ∧
      (∀ p, ¬ (callMemory base s.cpu extent).frame.Contains p →
        ¬ (callMemory base s.cpu extent).digest.Contains p → out.cpu.mem.cells p = s.cpu.mem.cells p) ∧
      ∃ digest : Vector UInt8 32,
        Crypto.ARM64.Imported.memoryBytes32 out.cpu.mem (s.cpu.readReg64 .x1) = digest.map UInt8.toBitVec ∧
        EthLib.Base.packBytes digest = EthLib.Cryptography.Hash.Sha256.Spec.hash message.bytes :=
  Crypto.SHA256.arm64_sha_equal.referenceAndSafety.1 entry

example {base message extent authority}
    (s : Crypto.ARM64.CallFrame.State) (entry : CallerEntry base s.cpu message extent authority)
    (env : Environment (accessedBytes base s.cpu message extent)) (tick : Nat) :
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
        EthLib.Cryptography.Hash.Sha256.Spec.hash message.bytes :=
  Crypto.SHA256.arm64_sha_equal.concurrentExecution.1 s entry env tick

example {base s t data data'}
    (entry : NativeEntry base s data) (entry' : NativeEntry base t data')
    (same : PublicInputs s t) (size : data.size = data'.size) (cost : Event → Nat) :
    ∃ out other left right,
      runObserved base left.length s = some (out,left) ∧
      runObserved base right.length t = some (other,right) ∧
      left = right ∧ (left.map cost).sum = (right.map cost).sum :=
  Crypto.SHA256.arm64_sha_equal.publicControlAndAddresses entry entry' same size cost

example {base s t message message' extent extent' authority authority'}
    (entry : CallerEntry base s message extent authority) (entry' : CallerEntry base t message' extent' authority')
    (same : PublicInputs s t) (size : message.bytes.size = message'.bytes.size)
    (env : Environment (accessedBytes base s message extent))
    (env' : Environment (accessedBytes base t message' extent'))
    (tick tick' : Nat) (cost : Event → Nat) :
    ∃ out other left right,
      runScheduled base env left.length tick s = some (out,left) ∧
      runScheduled base env' right.length tick' t = some (other,right) ∧
      left = right ∧ (left.map cost).sum = (right.map cost).sum :=
  Crypto.SHA256.arm64_sha_equal.instructionTiming.1 entry entry' same size env env' tick tick' cost

example {base s message extent authority}
    (entry : CallerEntry base s message extent authority)
    (env : Environment (accessedBytes base s message extent)) (tick : Nat) :
    ∃ out events, runScheduled base env events.length tick s = some (out,events) ∧
      DirectionalFootprint (callMemory base s extent).image.Contains
        ((callMemory base s extent).reads message) (callMemory base s extent).scope.exclusive events ∧
      (∀ e ∈ events, ∀ j < 4, authority.executable (e.observation.pc + BitVec.ofNat 64 j)) ∧
      (∀ e ∈ events, ∀ a ∈ e.observation.accesses,
        a.WithinFootprint authority.readable authority.writable) ∧
      (∀ e ∈ events, Crypto.Baseline.CallAccess (callMemory base s extent).scope e.report) :=
  Crypto.SHA256.arm64_sha_equal.concurrentExecution.2 entry env tick

example {base s extent e environment}
    (call : Crypto.Baseline.CallAccess (callMemory base s extent).scope (Event.report e))
    (outside : Crypto.Baseline.EnvironmentAccess (callMemory base s extent).scope environment) :
    ¬ Crypto.Baseline.DataRace (Event.report e) environment :=
  Crypto.SHA256.arm64_sha_equal.leafAndEffects.2 (base := base) (s := s) (extent := extent) call outside

example (base : Address) (s : Arm64.State) (extent : Nat) :
    (callMemory base s extent).frame = ⟨s.sp - 128, 128⟩ ∧
    (callMemory base s extent).digest = ⟨s.readReg64 .x1, 32⟩ :=
  ⟨rfl, rfl⟩

example {base s message extent authority} (entry : CallerEntry base s message extent authority)
    (i : Fin message.bytes.size) :
    s.mem.read64 (s.readReg64 .x0 + 8) = BitVec.ofNat 64 message.offset ∧
    s.mem.read64 (s.readReg64 .x0 + 16) = BitVec.ofNat 64 message.bytes.size ∧
    s.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 (message.offset + i.val)) =
      message.bytes[i.val]!.toBitVec :=
  ⟨entry.encoded.offset, entry.encoded.count, entry.encoded.bytes i⟩

example {base s message extent authority} (entry : CallerEntry base s message extent authority) :
    ∃ steps : Nat,
      ∀ {t message' extent' authority'} (entry' : CallerEntry base t message' extent' authority'),
        PublicInputs s t → message.bytes.size = message'.bytes.size →
        ∀ (env : Environment (accessedBytes base t message' extent')) (tick : Nat),
          ∃ out events, runScheduled base env steps tick t = some (out, events) ∧
            events.length = steps :=
  Crypto.SHA256.arm64_sha_equal.instructionTiming.2 entry

example : Crypto.Baseline.Stateless.Equal Crypto.ARM64.SHA.requirements :=
  Crypto.SHA256.arm64_sha_equal

end Crypto.ARM64.SHA

namespace Crypto.X86_64.SHA
open X86 Crypto.Reference Crypto.Baseline

example {base : Val} {s : Cpu} {message : ByteList} {extent : Nat}
    {authority : Authority} (entry : CallerEntry base s message extent authority) :
    ∃ out events,
      runObserved base (nativeCallCode message.bytes).length s = some (out, events) ∧
      events.map Event.instruction = nativeCallCode message.bytes ∧ NativeResult s out message.bytes ∧
      (∀ p, ¬ (callMemory base s extent).frame.Contains p →
        ¬ (callMemory base s extent).digest.Contains p → out.mem.read p = s.mem.read p) ∧
      outputBytes out.mem (s.regs.get .rsi) = EthLib.Cryptography.Hash.Sha256.Spec.hash message.bytes :=
  Crypto.SHA256.x86_64_sha_equal.referenceAndSafety.1 entry

example {base s t out other data data' left right}
    (entry : NativeEntry base s data) (entry' : NativeEntry base t data')
    (sameInputs : PublicInputs s t) (size : data.size = data'.size)
    (l : runObserved base (nativeCallCode data).length s = some (out,left))
    (r : runObserved base (nativeCallCode data').length t = some (other,right))
    (tape : left.map Event.instruction = nativeCallCode data)
    (tape' : right.map Event.instruction = nativeCallCode data')
    (result : NativeResult s out data) (result' : NativeResult t other data') :
    left = right :=
  Crypto.SHA256.x86_64_sha_equal.publicControlAndAddresses entry entry' sameInputs size l r tape tape' result result'

example {base s t message message' extent extent' authority authority'}
    (entry : CallerEntry base s message extent authority) (entry' : CallerEntry base t message' extent' authority')
    (sameInputs : PublicInputs s t) (size : message.bytes.size = message'.bytes.size)
    (env : Environment (protectedBytes base s extent)) (env' : Environment (protectedBytes base t extent'))
    (tick tick' : Nat) (cost : Event → Nat) :
    ∃ l r left right,
      runScheduled base env (nativeCallCode message.bytes).length tick s = some (l,left) ∧
      runScheduled base env' (nativeCallCode message'.bytes).length tick' t = some (r,right) ∧
      left = right ∧ (left.map cost).sum = (right.map cost).sum :=
  Crypto.SHA256.x86_64_sha_equal.instructionTiming.1 entry entry' sameInputs size env env' tick tick' cost

example {base s message extent authority}
    (entry : CallerEntry base s message extent authority)
    (env : Environment (protectedBytes base s extent)) (tick : Nat) :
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
      outputBytes out.mem (s.regs.get .rsi) = EthLib.Cryptography.Hash.Sha256.Spec.hash message.bytes :=
  Crypto.SHA256.x86_64_sha_equal.concurrentExecution entry env tick

example {base s extent e environment}
    (call : Crypto.Baseline.CallAccess (borrowScope base s extent) (Event.report e))
    (outside : Crypto.Baseline.EnvironmentAccess (borrowScope base s extent) environment) :
    ¬ Crypto.Baseline.DataRace (Event.report e) environment :=
  Crypto.SHA256.x86_64_sha_equal.leafAndEffects.2 (base := base) (s := s) (extent := extent) call outside

example (base : Val) (s : Cpu) (extent : Nat) :
    (callMemory base s extent).frame = ⟨s.regs.get .rsp - 136, 136⟩ ∧
    (callMemory base s extent).digest = ⟨s.regs.get .rsi, 32⟩ ∧
    returnSlot s = ⟨s.regs.get .rsp, 8⟩ :=
  ⟨rfl, rfl, rfl⟩

example {base s message extent authority} (entry : CallerEntry base s message extent authority)
    (i : Fin message.bytes.size) :
    s.mem.readSize .q (s.regs.get .rdi + 8) = BitVec.ofNat 64 message.offset ∧
    (s.mem.readSize .q (s.regs.get .rdi + 16)).toNat = message.bytes.size ∧
    s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 (message.offset + i.val)) =
      (message.bytes.get! i.val).toBitVec :=
  ⟨entry.offset, entry.count, entry.bytes i⟩

example {s out data} (result : NativeResult s out data) :
    outputBytes out.mem (s.regs.get .rsi) =
      EthLib.Base.packBytes (EthLib.Cryptography.Hash.Sha256.hash32 data) :=
  result.digest

example : Crypto.Baseline.Stateless.Equal Crypto.X86_64.SHA.requirements :=
  Crypto.SHA256.x86_64_sha_equal

end Crypto.X86_64.SHA

namespace Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (memoryBytes32)
open EthLib.Cryptography.Hash.Sha256

example {base s message extent} (entry : CallerEntry base s message extent) :
    ∃ out, runUntilReturn base s (callSteps message.bytes.size) = some out ∧
      CallResult s out message ∧ FrameResult s out ∧
      digestAt s out = hash32 message.bytes ∧
      EthLib.Base.packBytes (digestAt s out) = Spec.hash message.bytes :=
  Crypto.SHA256.riscv64_equal.2.1 entry

example {base s m message extent} (entry : SailEntry base s m message extent) :
    ∃ final out, (runToReturn (callSteps message.bytes.size)).run m = .ok true final ∧
      StateAgrees final out ∧ SystemRegistersAgree m final ∧
      CallResult s out message ∧ FrameResult s out ∧ digestAt s out = hash32 message.bytes ∧
      EthLib.Base.packBytes (digestAt s out) = Spec.hash message.bytes :=
  Crypto.SHA256.riscv64_equal.2.2.1 entry

example
    {base s t left right a b n k}
    (leftEntry : SailEntry base s left a n) (rightEntry : SailEntry base t right b k)
    (publicData : SamePublicCall s t a b)
    (leftEnv : BorrowedEnvironment base s n) (rightEnv : BorrowedEnvironment base t k)
    (timing : TimingProfile) :
    ∃ leftFinal leftOut rightFinal rightOut events cost,
      runScheduled leftEnv.schedule timing 0 left s (callSteps a.bytes.size) =
        some (leftFinal,leftOut,events,cost) ∧
      runScheduled rightEnv.schedule timing 0 right t (callSteps b.bytes.size) =
        some (rightFinal,rightOut,events,cost) ∧
      StateAgrees leftFinal leftOut ∧ StateAgrees rightFinal rightOut ∧
      SystemRegistersAgree left leftFinal ∧ SystemRegistersAgree right rightFinal ∧
      CallResult s leftOut a ∧ CallResult t rightOut b ∧
      digestAt s leftOut = hash32 a.bytes ∧ digestAt t rightOut = hash32 b.bytes ∧
      EthLib.Base.packBytes (digestAt s leftOut) = Spec.hash a.bytes ∧
      EthLib.Base.packBytes (digestAt t rightOut) = Spec.hash b.bytes :=
  Crypto.SHA256.riscv64_equal.2.2.2 leftEntry rightEntry publicData leftEnv rightEnv timing

end Crypto.RISCV64.SailPort

example : Crypto.Baseline.Stateless.Equal Crypto.ARM64.NativeRequirements.requirements :=
  Crypto.ARM64.sha256.equal

example : Crypto.Baseline.Stateless.Equal Crypto.X86_64.NativeRequirements.requirements :=
  Crypto.X86_64.sha256.equal

example : Crypto.Baseline.Stateless.Equal Crypto.RISCV64.modeledRequirements :=
  Crypto.SHA256.riscv64_equal.1

namespace Crypto.ARM64.Imported

example {base s message extent authority} (entry : PermissionViewInputs base s message extent authority)
    (fpcr : BitVec 32) :
    ∃ out observations,
      SerialCallResult base s message extent authority fpcr out observations ∧
      Crypto.ARM64.CallFrame.FramedReturn base (512 + 4000 * ((message.bytes.size + 8) / 64 + 1))
        ⟨logicalState base s message, fpcr⟩ ⟨out, fpcr⟩ ∧
      out.readReg64 .x18 = s.readReg64 .x18 ∧ out.vregs = s.vregs ∧
      out.fpsr = s.fpsr ∧ out.tpidrEl0 = s.tpidrEl0 := by
  obtain ⟨out, events, result⟩ :=
    Crypto.ARM64.sha256.equal.referenceAndSafety.2 base s message extent authority fpcr entry
  exact ⟨out, events, result, result.framed, congrFun result.cpuABI.nonvolatile ⟨0, by decide⟩,
    result.cpuABI.vectors, result.cpuABI.fpsr, result.cpuABI.threadPointer⟩

end Crypto.ARM64.Imported

namespace Crypto.X86_64
open X86

example {base s message extent authority} (entry : PermissionEntry base s message extent authority) :
    ∃ out events, NativeSerial base s out message extent authority events ∧
      returnAt base (callSteps message.bytes.size) s = some out ∧
      events.length = callSteps message.bytes.size ∧
      (∀ p, fetchByte events p → authority.executable p ∧ canonical p = true) ∧
      (∀ e ∈ events, ∀ a ∈ e.2.2, ∀ p, DataByte a p → canonical p = true ∧
        if a.write then authority.writable p else authority.readable p) ∧
      platformState out = platformState s := by
  obtain ⟨out, events, result⟩ :=
    sha256.equal.referenceAndSafety.2 base s message extent authority entry
  exact ⟨out, events, result, result.returned, result.steps, result.fetch, result.data, result.platform⟩

end Crypto.X86_64
