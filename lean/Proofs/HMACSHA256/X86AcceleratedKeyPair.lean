import Proofs.HMACSHA256.X86AcceleratedKeySchedule

namespace Crypto.HMACSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open KeyProfile

inductive AcceleratedKeyTrace where
  | short (events : List Event)
  | long (front : List Event) (hash : List Crypto.X86_64.SHA.Event) (suffix : List Event)

def AcceleratedKeyTrace.length : AcceleratedKeyTrace → Nat
  | .short events => events.length
  | .long front hash suffix => front.length + hash.length + suffix.length

def AcceleratedKeyTrace.reports : AcceleratedKeyTrace → List AccessEvent
  | .short events => events.map (fun e => ReportedAccess e.1 e.2.1 e.2.2)
  | .long front hash suffix =>
    front.map (fun e => ReportedAccess e.1 e.2.1 e.2.2) ++ hash.map Crypto.X86_64.SHA.Event.report ++
      suffix.map (fun e => ReportedAccess e.1 e.2.1 e.2.2)

def AcceleratedKeyExecution (os : System) (base : Val) (s : Cpu) (input : ByteList) (extent : Nat)
    (auth : Authority) (env : Environment (acceleratedKeyScope os base s extent)) (tick : Nat)
    (out : Cpu) : AcceleratedKeyTrace → Prop
  | .short events =>
      input.bytes.size ≤ 64 ∧
      ProfileScheduledSteps (x86Key os true) base (acceleratedKeyAuthority os base s extent auth)
        env tick s events out ∧
      (∀ e ∈ events, CallAccess (acceleratedKeyScope os base s extent) (ReportedAccess e.1 e.2.1 e.2.2))
  | .long front hash suffix =>
      64 < input.bytes.size ∧
      ∃ entered after,
        ProfileScheduledSteps (x86Key os true) base (acceleratedKeyAuthority os base s extent auth)
          env tick s front entered ∧
        (∀ e ∈ front, CallAccess (acceleratedKeyScope os base s extent) (ReportedAccess e.1 e.2.1 e.2.2)) ∧
        Crypto.X86_64.SHA.runScheduled (relocatedKeyTarget os true base) (acceleratedSHAEnvironment env)
          (Crypto.X86_64.SHA.nativeCallCode input.bytes).length (tick + front.length) entered = some (after, hash) ∧
        (∀ e ∈ hash, CallAccess (acceleratedKeyScope os base s extent) e.report) ∧
        ProfileScheduledSteps (x86Key os true) base (acceleratedKeyAuthority os base s extent auth)
          env (tick + front.length + hash.length) after suffix out ∧
        (∀ e ∈ suffix, CallAccess (acceleratedKeyScope os base s extent) (ReportedAccess e.1 e.2.1 e.2.2))

private theorem sha_return (os : System) (base : Val) (tested : Cpu) (pc : tested.rip = base + 0x39#64) :
    (acceleratedSHAEnter os base tested).mem.readSize .q ((acceleratedSHAEnter os base tested).regs.get .rsp) =
      base + 0x44#64 := by
  obtain ⟨_, _, stack, pushed⟩ := accelerated_sha_registers os base tested
  rw [pushed, stack, read64_write64, pc, BitVec.add_assoc]
  rfl

def acceleratedKeyInstructionCount (os : System) (base : Val) (s : Cpu) (input : ByteList) : Nat :=
  if input.bytes.size ≤ 64 then (acceleratedKeyShortEvents base s input).length
  else
    (keyFrontEvents (acceleratedKeyModelBase base) s ++ acceleratedKeyInvokeEvents os base (s.regs.get .rsp - 56#64)).length +
      (Crypto.X86_64.SHA.nativeCallCode input.bytes).length +
      (frameReturnEvents .key (base + 0x44#64) (s.regs.get .rsp - 56#64)).length

theorem accelerated_key_pair (os : System) (base : Val) (s t : Cpu) (a b : ByteList) (extentA extentB : Nat)
    (authA authB : Authority) (callerA : AcceleratedKeyCaller os base s a extentA authA)
    (callerB : AcceleratedKeyCaller os base t b extentB authB) (same : KeyPublic s t a b)
    (envA : Environment (acceleratedKeyScope os base s extentA))
    (envB : Environment (acceleratedKeyScope os base t extentB)) (tickA tickB : Nat) :
    ∃ outA outB trace,
      AcceleratedKeyExecution os base s a extentA authA envA tickA outA trace ∧
      AcceleratedKeyExecution os base t b extentB authB envB tickB outB trace ∧
      AcceleratedKeyResult s outA a (acceleratedKeyScope os base s extentA) ∧
      AcceleratedKeyResult t outB b (acceleratedKeyScope os base t extentB) ∧
      Crypto.X86_64.SHA.stablePlatform outA = Crypto.X86_64.SHA.stablePlatform s ∧
      Crypto.X86_64.SHA.stablePlatform outB = Crypto.X86_64.SHA.stablePlatform t ∧
      trace.length = acceleratedKeyInstructionCount os base s a := by
  by_cases shortA : a.bytes.size ≤ 64
  · have shortB := same.count ▸ shortA
    obtain ⟨outA, runA, accessA, resultA, platformA⟩ :=
      accelerated_key_short_scheduled os base s a extentA authA callerA shortA envA tickA
    obtain ⟨outB, runB, accessB, resultB, platformB⟩ :=
      accelerated_key_short_scheduled os base t b extentB authB callerB shortB envB tickB
    have equal : acceleratedKeyShortEvents base s a = acceleratedKeyShortEvents base t b := by
      simp only [acceleratedKeyShortEvents, keyFrontEvents, same.stack, same.input, same.output,
        same.offset, same.count]
    rw [← equal] at runB accessB
    exact ⟨outA, outB, .short _, ⟨shortA, runA, accessA⟩, ⟨shortB, runB, accessB⟩, resultA, resultB,
      congrArg (fun p => (p.1, p.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)) platformA,
      congrArg (fun p => (p.1, p.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)) platformB,
      by simp only [acceleratedKeyInstructionCount, if_pos shortA, AcceleratedKeyTrace.length]⟩
  · have longA := Nat.lt_of_not_ge shortA
    have longB := same.count ▸ longA
    obtain ⟨testA, _, _, _, _, outA, hashA, pcA, spA, srcA, dstA, rfl, calleeA, observedA, tapeA, nativeA,
      frontA, readA, ranA, accessA, suffixA, writeA, resultA, platformA⟩ :=
      accelerated_key_long_scheduled os base s a extentA authA callerA longA envA tickA
    obtain ⟨testB, _, _, _, _, outB, hashB, pcB, spB, srcB, dstB, rfl, calleeB, observedB, tapeB, nativeB,
      frontB, readB, ranB, accessB, suffixB, writeB, resultB, platformB⟩ :=
      accelerated_key_long_scheduled os base t b extentB authB callerB longB envB tickB
    obtain ⟨inA, outAReg, stackA, _⟩ := accelerated_sha_registers os base testA
    obtain ⟨inB, outBReg, stackB, _⟩ := accelerated_sha_registers os base testB
    have sameSHA : Crypto.X86_64.SHA.PublicInputs (acceleratedSHAEnter os base testA) (acceleratedSHAEnter os base testB) := by
      refine ⟨?_, ?_, ?_, ?_, (sha_return os base testA pcA).trans (sha_return os base testB pcB).symm⟩
      · rw [stackA, stackB, spA, spB, same.stack]
      · rw [inA, inB, srcA, srcB, same.input]
      · rw [outAReg, outBReg, dstA, dstB, same.output]
      · exact calleeA.offset.trans ((congrArg (BitVec.ofNat 64) same.offset).trans calleeB.offset.symm)
    have hash : hashA = hashB :=
      Crypto.X86_64.SHA.native_observed_trace_eq calleeA.native calleeB.native sameSHA same.count
        observedA observedB tapeA tapeB nativeA nativeB
    have front :
        keyFrontEvents (acceleratedKeyModelBase base) s ++ acceleratedKeyInvokeEvents os base (s.regs.get .rsp - 56#64) =
        keyFrontEvents (acceleratedKeyModelBase base) t ++ acceleratedKeyInvokeEvents os base (t.regs.get .rsp - 56#64) := by
      simp only [keyFrontEvents, same.stack, same.input, same.output]
    have suffix :
        frameReturnEvents .key (base + 0x44#64) (s.regs.get .rsp - 56#64) =
        frameReturnEvents .key (base + 0x44#64) (t.regs.get .rsp - 56#64) := by rw [same.stack]
    rw [← front] at frontB readB ranB suffixB
    rw [← hash] at ranB accessB suffixB
    rw [← suffix] at suffixB writeB
    refine ⟨outA, outB, .long _ hashA _, ⟨longA, _, _, frontA, readA, ranA, accessA, suffixA, writeA⟩,
      ⟨longB, _, _, frontB, readB, ranB, accessB, suffixB, writeB⟩, resultA, resultB, platformA, platformB, ?_⟩
    have count := congrArg List.length tapeA
    rw [List.length_map] at count
    simp only [AcceleratedKeyTrace.length, acceleratedKeyInstructionCount, if_neg shortA, count]

end Crypto.HMACSHA256.X86_64
