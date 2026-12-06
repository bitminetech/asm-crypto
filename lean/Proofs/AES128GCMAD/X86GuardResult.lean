import Proofs.AES128GCMAD.X86GuardNative

namespace Crypto.AES128GCMAD.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode pushedMemory)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.AES128CTR.X86_64 (observations encrypt4_pushes_outside)
open Crypto.AES128GCMAE.X86_64 (wrapperPC wrapperStack wrapperOutputCapacity wrapperReturn wrapper_return_effect callStack)
open Crypto.Reference (gcmAD_short gcmAD_small)

set_option maxRecDepth 10000 in
private theorem exit_fragment : checkFragment exitOffset (returnCode 824#64 7) = true := by
  decide +kernel

theorem guard_rejected {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event} {status : Nat}
    (start : LinkedReplay (family base) call.authority call.cpu prior s) (pc : s.rip = wrapperPC base exitOffset)
    (live : s.ms = none) (stack : s.regs.get .rsp = wrapperStack call.cpu) (memory : s.mem = pushedMemory call.cpu 6)
    (result : s.regs.get .rax = BitVec.ofNat 64 status) (reference : call.reference = (status, none)) :
    LinkedReplay (family base) call.authority call.cpu (prior ++ observations (returnCode 824#64 7) s) (wrapperReturn s) ∧
      Result call (wrapperReturn s) := by
  have restore := wrapper_return_effect call.cpu s live stack call.link (fun _ _ => by rw [memory])
  have image := (call.images.kept call.imagesAllowed start) .wrapper
  have finished := start.append (wrapper_fragment exit_fragment pc image (call.imagesAllowed .wrapper)
    (return_grants call s live stack) restore.live)
  refine ⟨finished, ⟨restore.link, restore.stack, restore.live, restore.registers, finished.keeps_platform, ?_, ?_, ?_⟩⟩
  · rw [reference]
    exact restore.status.trans result
  · intro value output
    rw [reference] at output
    contradiction
  · intro p _ offStack _
    rw [restore.memory, memory]
    exact encrypt4_pushes_outside call.cpu p (outside_saved call p offStack)

def afterSealed (s : Cpu) : Cpu := checkedSealed (readSealed s)
def afterCapacity (s : Cpu) : Cpu := checkedCapacity (afterSealed s)
def afterLength (s : Cpu) : Cpu := checkedOutputLength (afterCapacity s)

def throughSealedEvents (s : Cpu) : List Event :=
  observations (callerEnter 824#64 7 ++ inputHeader) s ++ observations [subtractTag, checkSealed] (readSealed s)

def throughCapacityEvents (s : Cpu) : List Event :=
  throughSealedEvents s ++ observations (outputHeader ++ [subtractHeader, checkCapacity]) (afterSealed s)

def throughLengthEvents (s : Cpu) : List Event :=
  throughCapacityEvents s ++ observations [compareLength, checkLength] (afterCapacity s)

def rejectedEvents {base : Val} (call : Invocation base) : List Event :=
  if call.sealed.bytes.size < 16 then throughSealedEvents call.cpu ++ observations (returnCode 824#64 7) (afterSealed call.cpu)
  else if (wrapperOutputCapacity call.cpu).toNat < 24 then
    throughCapacityEvents call.cpu ++ observations (returnCode 824#64 7) (afterCapacity call.cpu)
  else throughLengthEvents call.cpu ++ observations (returnCode 824#64 7) (afterLength call.cpu)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4200000 in
theorem reject_before_auth {base : Val} (call : Invocation base)
    (rejected : call.sealed.bytes.size < 16 ∨ (wrapperOutputCapacity call.cpu).toNat < 24 + (call.sealed.bytes.size - 16)) :
    ∃ out, LinkedReplay (family base) call.authority call.cpu (rejectedEvents call) out ∧ Result call out := by
  obtain ⟨prologue, captured⟩ := read_sealed call
  obtain ⟨sealed, seen⟩ := check_sealed_linked call prologue captured
  have throughSealed := prologue.append sealed
  by_cases short : call.sealed.bytes.size < 16
  · have exit : (checkedSealed (readSealed call.cpu)).rip = wrapperPC base exitOffset := by simpa only [if_pos short] using seen.pc
    have reference : call.reference = (3, none) := gcmAD_short _ _ _ _ _ short
    have outcome := guard_rejected call throughSealed exit seen.live seen.stack seen.memory seen.status reference
    exact ⟨_, by simpa only [rejectedEvents, if_pos short] using outcome.1, outcome.2⟩
  have tag := Nat.le_of_not_gt short
  have tooSmall := rejected.resolve_left short
  have reference : call.reference = (1, none) := gcmAD_small _ _ _ _ _ tag tooSmall
  obtain ⟨bounds, capacity⟩ := check_capacity_linked call throughSealed seen tag
  have throughCapacity := throughSealed.append bounds
  by_cases shortHeader : (wrapperOutputCapacity call.cpu).toNat < 24
  · have exit : (checkedCapacity (checkedSealed (readSealed call.cpu))).rip = wrapperPC base exitOffset := by
      simpa only [if_pos shortHeader] using capacity.pc
    have outcome := guard_rejected call throughCapacity exit capacity.live capacity.stack capacity.memory capacity.status reference
    exact ⟨_, by simpa only [rejectedEvents, if_neg short, if_pos shortHeader] using outcome.1, outcome.2⟩
  · obtain ⟨length, ready⟩ := check_output_length_linked call throughCapacity capacity tag (Nat.le_of_not_gt shortHeader)
    have exit : (checkedOutputLength (checkedCapacity (checkedSealed (readSealed call.cpu)))).rip = wrapperPC base exitOffset := by
      simpa only [if_pos tooSmall] using ready.pc
    have outcome := guard_rejected call (throughCapacity.append length) exit ready.live ready.stack ready.memory ready.status reference
    exact ⟨_, by simpa only [rejectedEvents, if_neg short, if_neg shortHeader] using outcome.1, outcome.2⟩

set_option maxRecDepth 11000 in
theorem ready_for_auth {base : Val} (call : Invocation base) (tag : 16 ≤ call.sealed.bytes.size)
    (room : 24 + (call.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity call.cpu).toNat) :
    LinkedReplay (family base) call.authority call.cpu (throughLengthEvents call.cpu) (afterLength call.cpu) ∧
      OutputLengthChecked call (afterLength call.cpu) ∧ (afterLength call.cpu).rip = wrapperPC base 0x4f := by
  have header : 24 ≤ (wrapperOutputCapacity call.cpu).toNat := by omega
  obtain ⟨prologue, captured⟩ := read_sealed call
  obtain ⟨sealed, seen⟩ := check_sealed_linked call prologue captured
  have throughSealed := prologue.append sealed
  obtain ⟨bounds, capacity⟩ := check_capacity_linked call throughSealed seen tag
  have throughCapacity := throughSealed.append bounds
  obtain ⟨length, ready⟩ := check_output_length_linked call throughCapacity capacity tag header
  refine ⟨throughCapacity.append length, ready, ?_⟩
  simpa only [if_neg (Nat.not_lt.mpr room)] using ready.pc

end Crypto.AES128GCMAD.X86_64
