import Proofs.HMACSHA256.X86ScalarKeySchedule

namespace Crypto.HMACSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open KeyProfile

inductive ScalarKeyTrace where
  | short (events : List Event)
  | long (front : List Event) (hash : List Event) (suffix : List Event)

def ScalarKeyTrace.length : ScalarKeyTrace → Nat
  | .short events => events.length
  | .long front hash suffix => front.length + hash.length + suffix.length

def ScalarKeyTrace.reports : ScalarKeyTrace → List AccessEvent
  | .short events => events.map (fun e => ReportedAccess e.1 e.2.1 e.2.2)
  | .long front hash suffix =>
    front.map (fun e => ReportedAccess e.1 e.2.1 e.2.2) ++ hash.map (fun e => ReportedAccess e.1 e.2.1 e.2.2) ++
      suffix.map (fun e => ReportedAccess e.1 e.2.1 e.2.2)

def ScalarKeyExecution (os : System) (base : Val) (s : Cpu) (input : ByteList) (extent : Nat)
    (auth : Authority) (env : Environment (profileKeyScope false os base s extent)) (tick : Nat)
    (out : Cpu) : ScalarKeyTrace → Prop
  | .short events =>
      input.bytes.size ≤ 64 ∧
      ProfileScheduledSteps (x86Key os false) base (profileKeyAuthority false os base s extent auth)
        env tick s events out ∧
      (∀ e ∈ events, CallAccess (profileKeyScope false os base s extent) (ReportedAccess e.1 e.2.1 e.2.2))
  | .long front hash suffix =>
      64 < input.bytes.size ∧
      ∃ entered after,
        ProfileScheduledSteps (x86Key os false) base (profileKeyAuthority false os base s extent auth)
          env tick s front entered ∧
        (∀ e ∈ front, CallAccess (profileKeyScope false os base s extent) (ReportedAccess e.1 e.2.1 e.2.2)) ∧
        ScheduledExecution (relocatedKeyTarget os false base) env (tick + front.length) entered hash after ∧
        (∀ e ∈ hash, CallAccess (profileKeyScope false os base s extent) (ReportedAccess e.1 e.2.1 e.2.2)) ∧
        ProfileScheduledSteps (x86Key os false) base (profileKeyAuthority false os base s extent auth)
          env (tick + front.length + hash.length) after suffix out ∧
        (∀ e ∈ suffix, CallAccess (profileKeyScope false os base s extent) (ReportedAccess e.1 e.2.1 e.2.2))

def scalarKeyInstructionCount (os : System) (base : Val) (s : Cpu) (input : ByteList) : Nat :=
  if input.bytes.size ≤ 64 then (acceleratedKeyShortEvents base s input).length
  else
    (keyFrontEvents (acceleratedKeyModelBase base) s ++ profileKeyInvokeEvents false os base (s.regs.get .rsp - 56#64)).length +
      callSteps input.bytes.size +
      (frameReturnEvents .key (base + 0x44#64) (s.regs.get .rsp - 56#64)).length

theorem scalar_key_pair (os : System) (base : Val) (s t : Cpu) (a b : ByteList) (extentA extentB : Nat)
    (authA authB : Authority) (callerA : ProfileKeyCaller false os base s a extentA authA)
    (callerB : ProfileKeyCaller false os base t b extentB authB) (same : KeyPublic s t a b)
    (envA : Environment (profileKeyScope false os base s extentA))
    (envB : Environment (profileKeyScope false os base t extentB)) (tickA tickB : Nat) :
    ∃ outA outB trace,
      ScalarKeyExecution os base s a extentA authA envA tickA outA trace ∧
      ScalarKeyExecution os base t b extentB authB envB tickB outB trace ∧
      ProfileKeyResult false s outA a (profileKeyScope false os base s extentA) ∧
      ProfileKeyResult false t outB b (profileKeyScope false os base t extentB) ∧
      platformState outA = platformState s ∧
      platformState outB = platformState t ∧
      trace.length = scalarKeyInstructionCount os base s a := by
  by_cases shortA : a.bytes.size ≤ 64
  · have shortB := same.count ▸ shortA
    obtain ⟨outA, runA, accessA, resultA, platformA⟩ :=
      profile_key_short_scheduled false os base s a extentA authA callerA shortA envA tickA
    obtain ⟨outB, runB, accessB, resultB, platformB⟩ :=
      profile_key_short_scheduled false os base t b extentB authB callerB shortB envB tickB
    have equal : acceleratedKeyShortEvents base s a = acceleratedKeyShortEvents base t b := by
      simp only [acceleratedKeyShortEvents, keyFrontEvents, same.stack, same.input, same.output,
        same.offset, same.count]
    rw [← equal] at runB accessB
    exact ⟨outA, outB, .short _, ⟨shortA, runA, accessA⟩, ⟨shortB, runB, accessB⟩, resultA, resultB,
      platformA,
      platformB,
      by simp only [scalarKeyInstructionCount, if_pos shortA, ScalarKeyTrace.length]⟩
  · have longA := Nat.lt_of_not_ge shortA
    have longB := same.count ▸ longA
    obtain ⟨testA, _, _, _, outA, hashA, pcA, spA, srcA, dstA, rfl, retA, hashEventsA,
      frontA, readA, ranA, accessA, suffixA, writeA, resultA, platformA⟩ :=
      scalar_key_long_scheduled os base s a extentA authA callerA longA envA tickA
    obtain ⟨testB, _, _, _, outB, hashB, pcB, spB, srcB, dstB, rfl, retB, hashEventsB,
      frontB, readB, ranB, accessB, suffixB, writeB, resultB, platformB⟩ :=
      scalar_key_long_scheduled os base t b extentB authB callerB longB envB tickB
    obtain ⟨inA, outAReg, stackA, _⟩ := profile_sha_registers false os base testA
    obtain ⟨inB, outBReg, stackB, _⟩ := profile_sha_registers false os base testB
    have sameSHA : SameContext (profileSHAEnter false os base testA) (profileSHAEnter false os base testB) a b := by
      refine ⟨?_, ?_, ?_, retA.trans retB.symm, same.offset, same.count⟩
      · rw [inA, inB, srcA, srcB, same.input]
      · rw [outAReg, outBReg, dstA, dstB, same.output]
      · rw [stackA, stackB, spA, spB, same.stack]
    have hash : hashA = hashB := hashEventsA.trans ((same_call_events sameSHA).trans hashEventsB.symm)
    have front :
        keyFrontEvents (acceleratedKeyModelBase base) s ++ profileKeyInvokeEvents false os base (s.regs.get .rsp - 56#64) =
        keyFrontEvents (acceleratedKeyModelBase base) t ++ profileKeyInvokeEvents false os base (t.regs.get .rsp - 56#64) := by
      simp only [keyFrontEvents, same.stack, same.input, same.output]
    have suffix :
        frameReturnEvents .key (base + 0x44#64) (s.regs.get .rsp - 56#64) =
        frameReturnEvents .key (base + 0x44#64) (t.regs.get .rsp - 56#64) := by rw [same.stack]
    rw [← front] at frontB readB ranB suffixB
    rw [← hash] at ranB accessB suffixB
    rw [← suffix] at suffixB writeB
    refine ⟨outA, outB, .long _ hashA _, ⟨longA, _, _, frontA, readA, ranA, accessA, suffixA, writeA⟩,
      ⟨longB, _, _, frontB, readB, ranB, accessB, suffixB, writeB⟩, resultA, resultB, platformA, platformB, ?_⟩
    simp only [ScalarKeyTrace.length, scalarKeyInstructionCount, if_neg shortA, hashEventsA, callEvents_length]

end Crypto.HMACSHA256.X86_64
