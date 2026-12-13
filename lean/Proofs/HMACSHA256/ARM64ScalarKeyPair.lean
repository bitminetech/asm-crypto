import Proofs.HMACSHA256.ARM64ScalarKeySchedule

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open KeyProfile

inductive ScalarKeyTrace where
  | short (events : List InstructionObservation)
  | long (front hash suffix : List InstructionObservation)

def ScalarKeyTrace.events : ScalarKeyTrace → List InstructionObservation
  | .short events => events
  | .long front hash suffix => front ++ hash ++ suffix

def ScalarKeyTrace.length (trace : ScalarKeyTrace) : Nat := trace.events.length

def ScalarKeyExecution (os : System) (base : Addr) (s : Arm64.State) (input : ByteList) (extent : Nat)
    (env : BorrowEnvironment (profileKeyScope false os base s extent) (fun _ => True))
    (tick : Nat) (out : Arm64.State) (trace : ScalarKeyTrace) : Prop :=
  (∀ e ∈ trace.events, CallAccess (profileKeyScope false os base s extent) (observedAccessEvent e)) ∧
  match trace with
  | .short events =>
      input.bytes.size ≤ 64 ∧ RoutineScheduledSteps (programAt (armKey os false) base) env tick s events out
  | .long front hash suffix =>
      64 < input.bytes.size ∧
      ∃ entered returned,
        RoutineScheduledSteps (programAt (armKey os false) base) env tick s front entered ∧
        ScheduledWords env (relocatedKeyTarget os false base) (tick + front.length)
          (wholeCallCode (BitVec.ofNat 64 input.bytes.size)) entered returned hash ∧
        RoutineScheduledSteps (programAt (armKey os false) base) env
          (tick + front.length + hash.length) returned suffix out

def scalarKeyInstructionCount (n : Nat) : Nat :=
  if n ≤ 64 then 28 + 6 * (n / 8) + 5 * (n % 8)
  else 15 + (wholeCallCode (BitVec.ofNat 64 n)).length + 7

private theorem scalar_nested_public (os : System) (base : Addr) (s t sl sr : Arm64.State)
    (a b : ByteList) (extentA extentB : Nat)
    (same : AcceleratedKeySamePublic s t a b)
    (stackL : sl.sp = s.sp - 96#64) (stackR : sr.sp = t.sp - 96#64)
    (srcL : sl.readReg64 .x0 = s.readReg64 .x0) (srcR : sr.readReg64 .x0 = t.readReg64 .x0)
    (dstL : sl.readReg64 .x1 = s.readReg64 .x1) (dstR : sr.readReg64 .x1 = t.readReg64 .x1)
    (pcL : sl.pc = base + 0x74#64) (pcR : sr.pc = base + 0x74#64)
    (entryL : CallerEntry (relocatedKeyTarget os false base) (relocatedKeyCall os false base sl) a extentA)
    (entryR : CallerEntry (relocatedKeyTarget os false base) (relocatedKeyCall os false base sr) b extentB) :
    SamePublicCall (relocatedKeyCall os false base sl) (relocatedKeyCall os false base sr) := by
  obtain ⟨sp, _, src, dst, offset, _⟩ := same
  refine ⟨?_, ?_, ?_, ?_, entryL.offsetValue.trans ((congrArg (BitVec.ofNat 64) offset).trans entryR.offsetValue.symm)⟩
  · simpa (config := {decide := true}) [relocatedKeyCall, Arm64.Reg.lr, Arm64.Reg.x0, reg_write_gpr, srcL, srcR] using src
  · simpa (config := {decide := true}) [relocatedKeyCall, Arm64.Reg.lr, Arm64.Reg.x1, reg_write_gpr, dstL, dstR] using dst
  · change sl.sp = sr.sp
    rw [stackL, stackR, sp]
  · simp [relocatedKeyCall, Arm64.Reg.lr, pcL, pcR]

theorem scalar_key_paired_first_return (os : System) (base : Addr)
    (s t : Crypto.ARM64.CallFrame.State) (a b : ByteList) (extentA extentB : Nat)
    (authA authB : Authority)
    (callerA : ProfileKeyCaller false os base s.cpu a extentA authA)
    (callerB : ProfileKeyCaller false os base t.cpu b extentB authB)
    (same : AcceleratedKeySamePublic s.cpu t.cpu a b)
    (envA : BorrowEnvironment (profileKeyScope false os base s.cpu extentA) (fun _ => True))
    (envB : BorrowEnvironment (profileKeyScope false os base t.cpu extentB) (fun _ => True))
    (tickA tickB : Nat) :
    ∃ outA outB : Crypto.ARM64.CallFrame.State, ∃ trace,
      ScalarKeyExecution os base s.cpu a extentA envA tickA outA.cpu trace ∧
      ScalarKeyExecution os base t.cpu b extentB envB tickB outB.cpu trace ∧
      AcceleratedKeyResult s outA a ∧ AcceleratedKeyResult t outB b ∧
      ProfileKeyFrameResult false os base extentA s.cpu outA.cpu ∧
      ProfileKeyFrameResult false os base extentB t.cpu outB.cpu ∧ trace.length = scalarKeyInstructionCount a.bytes.size := by
  have count := same.2.2.2.2.2
  by_cases short : a.bytes.size ≤ 64
  · have shortB := count ▸ short
    obtain ⟨outA, _, left, rfl, leftOwned, len, resultA, frameA⟩ :=
      profile_key_short_scheduled false os base s a extentA authA callerA short envA tickA
    obtain ⟨outB, _, right, rfl, rightOwned, _, resultB, frameB⟩ :=
      profile_key_short_scheduled false os base t b extentB authB callerB shortB envB tickB
    rw [← accelerated_key_short_public base same] at right rightOwned
    exact ⟨outA, outB, .short _, ⟨leftOwned, short, left⟩, ⟨rightOwned, shortB, right⟩, resultA, resultB, frameA, frameB,
      by simpa only [ScalarKeyTrace.length, ScalarKeyTrace.events, scalarKeyInstructionCount, if_pos short] using len⟩
  · have longA := Nat.lt_of_not_ge short
    have longB : 64 < b.bytes.size := count ▸ longA
    obtain ⟨testedA, _, enteredA, returnedA, afterA, outA, _, hashA, _, pcA, stkA, srcA, dstA, rfl, entryA,
      serialA, _, rfl, rfl, lenA, retLenA, frontA, ranA, suffixA, accessA, resultA, frameA⟩ :=
      scalar_key_long_scheduled os base s a extentA authA callerA longA envA tickA
    obtain ⟨testedB, _, enteredB, returnedB, afterB, outB, _, hashB, _, pcB, stkB, srcB, dstB, rfl, entryB,
      serialB, _, rfl, rfl, _, _, frontB, ranB, suffixB, accessB, resultB, frameB⟩ :=
      scalar_key_long_scheduled os base t b extentB authB callerB longB envB tickB
    have publicSHA := scalar_nested_public os base s.cpu t.cpu testedA testedB a b extentA extentB
      same stkA stkB srcA srcB dstA dstB pcA pcB entryA entryB
    have equal := (sha256_observations_equal _ _ _ a.bytes b.bytes
      (caller_entry_inputs _ _ _ _ entryA) (caller_entry_inputs _ _ _ _ entryB)
      publicSHA count afterA.cpu afterB.cpu hashA hashB serialA.trace serialB.trace).1
    have sameFront :
        acceleratedKeyLongPrefix base s.cpu ++ [profileKeyBLTrace false os base (s.cpu.sp - 96#64)] =
        acceleratedKeyLongPrefix base t.cpu ++ [profileKeyBLTrace false os base (t.cpu.sp - 96#64)] := by
      simp only [acceleratedKeyLongPrefix, acceleratedKeyClearTrace, same.1, same.2.2.1, same.2.2.2.1]
    have sameSuffix : acceleratedKeyReturnTrace base s.cpu = acceleratedKeyReturnTrace base t.cpu := by
      simp only [acceleratedKeyReturnTrace, same.1, same.2.1]
    rw [← equal] at ranB suffixB accessB
    rw [← sameFront] at frontB ranB suffixB accessB
    rw [← sameSuffix] at suffixB accessB
    refine ⟨outA, outB, .long _ hashA _, ⟨accessA, longA, enteredA, returnedA, frontA, ranA, suffixA⟩,
      ⟨accessB, longB, enteredB, returnedB, frontB, ranB, suffixB⟩, resultA, resultB, frameA, frameB, ?_⟩
    have hashLen := serial_observed_length _ _ _ _ serialA.trace
    simp only [ScalarKeyTrace.length, ScalarKeyTrace.events, scalarKeyInstructionCount, if_neg short,
      List.length_append, lenA, retLenA, hashLen]

end Crypto.HMACSHA256.ARM64
