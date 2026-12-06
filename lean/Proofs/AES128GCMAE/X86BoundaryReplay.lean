import Proofs.AES128GCMAE.X86EntryGrants
import Proofs.AES128CTR.X86FrameTrace

namespace Crypto.AES128GCMAE.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.Poly1305.X86_64 (callerEnter execute_append)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.AES128CTR.X86_64 (observations observations_length observations_append DataGrants)
open Crypto.Reference (gcmRequired gcmAE_reject)

def firstGuard : List Instr := [subtractHeader, checkCapacity]
def lastGuard : List Instr := [compareCount, checkCount]

def firstCheck (s : Cpu) : Cpu := execute firstGuard (wrapperRead s)

def guardEvents (s : Cpu) : List Event :=
  (observations (callerEnter 824#64 7 ++ wrapperReadCode) s ++ observations firstGuard (wrapperRead s)) ++
    if (wrapperOutputCapacity s).toNat < 40 then [] else observations lastGuard (firstCheck s)

def rejectionEvents (s : Cpu) : List Event := guardEvents s ++ observations (returnCode 824#64 7) (wrapperGuard s)

private theorem first_grants (a : Authority) (s : Cpu) : DataGrants a firstGuard s :=
  ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

private theorem last_grants (a : Authority) (s : Cpu) : DataGrants a lastGuard s :=
  ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem exit_canonical {base : Val} (call : Invocation base) : canonical (wrapperPC base 0x202) = true :=
  (call.imagesAllowed Image.wrapper).code 0x202 (by decide +kernel) |>.1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3600000 in
theorem guard_native {base : Val} (call : Invocation base) :
    LinkedReplay (family base) call.authority call.cpu (guardEvents call.cpu) (wrapperGuard call.cpu) ∧
    (guardEvents call.cpu).length ≤ 19 := by
  let s := call.cpu
  let ready := wrapperRead s
  let first := firstCheck s
  have header := wrapper_header_read call
  have registered := wrapper_guard_effect base s call.live call.pc header (exit_canonical call)
  obtain ⟨fields, capacity, cursor⟩ := wrapper_entry_effect base s call.live call.pc header
  have readyEffect : execute (callerEnter 824#64 7 ++ wrapperReadCode) s = ready := by
    rw [execute_append]
    rfl
  have entered := wrapper_fragment checked_fragments.1 call.pc (call.images .wrapper) (call.imagesAllowed .wrapper)
    (entry_grants call) (by rw [readyEffect]; exact fields.live)
  rw [readyEffect] at entered
  have target : canonical (ready.rip + 0x1d5#64) = true := by rw [cursor, wrapper_pc_plus]; exact exit_canonical call
  obtain ⟨firstPC, firstLive⟩ := capacity_branch_effect ready fields.live target
  have branch : first.rip = if (wrapperOutputCapacity s).toNat < 40 then wrapperPC base 0x202 else wrapperPC base 0x37 := by
    change (step checkCapacity (step subtractHeader ready)).rip = _
    rw [firstPC, capacity, cursor, wrapper_pc_plus, wrapper_pc_plus]
  have firstRun := wrapper_fragment checked_fragments.2.1 cursor
    (entered.keeps_code (call.imagesAllowed .wrapper) (call.images .wrapper)) (call.imagesAllowed .wrapper)
    (first_grants call.authority ready) firstLive
  have through := entered.append firstRun
  have nextPC : ready.rip + 10#64 = wrapperPC base 0x37 := by rw [cursor, wrapper_pc_plus]
  have shape : wrapperGuard s = if first.rip = ready.rip + 10#64 then execute lastGuard first else first := rfl
  have bound : (guardEvents s).length ≤ 19 := by
    unfold guardEvents
    by_cases under : (wrapperOutputCapacity s).toNat < 40 <;>
      simp only [under, if_true, if_false, List.append_nil, List.length_append, observations_length] <;> decide +kernel
  refine ⟨?_, bound⟩
  by_cases under : (wrapperOutputCapacity s).toNat < 40
  · have apart : wrapperPC base 0x202 ≠ wrapperPC base 0x37 := by
      intro equal
      exact (by decide : 0x202#64 ≠ 0x37#64) ((BitVec.add_right_inj base).mp equal)
    have stop : wrapperGuard s = first := by rw [shape, branch, nextPC, if_pos under, if_neg apart]
    rw [stop, guardEvents, if_pos under, List.append_nil]
    exact through
  · have atCount : first.rip = wrapperPC base 0x37 := by rw [branch, if_neg under]
    have advance : first.rip = ready.rip + 10#64 := atCount.trans nextPC.symm
    have later : wrapperGuard s = execute lastGuard first := by rw [shape, if_pos advance]
    have live : (execute lastGuard first).ms = none := by rw [← later]; exact registered.1.live
    have rest := wrapper_fragment checked_fragments.2.2.1 atCount
      (through.keeps_code (call.imagesAllowed .wrapper) (call.images .wrapper)) (call.imagesAllowed .wrapper)
      (last_grants call.authority first) live
    rw [guardEvents, if_neg under, later]
    exact through.append rest

set_option maxRecDepth 10500 in
set_option maxHeartbeats 3300000 in
theorem reject_serial {base : Val} (call : Invocation base)
    (short : (wrapperOutputCapacity call.cpu).toNat < gcmRequired call.plaintext) :
    LinkedReplay (family base) call.authority call.cpu (rejectionEvents call.cpu) (executeReject call.cpu) ∧
      Result call (executeReject call.cpu) ∧ (rejectionEvents call.cpu).length ≤ 27 := by
  let s := call.cpu
  let ready := wrapperGuard s
  have tooSmall : (wrapperOutputCapacity s).toNat < 40 + (wrapperInputCount s).toNat := by
    rw [input_count call]
    change (wrapperOutputCapacity call.cpu).toNat < 40 + call.plaintext.bytes.size
    unfold gcmRequired at short
    omega
  obtain ⟨guard, bound⟩ := guard_native call
  have registered := (wrapper_guard_effect base s call.live call.pc (wrapper_header_read call) (exit_canonical call)).1
  obtain ⟨status, stack, restored, live, registers, branch, frame⟩ :=
    wrapper_reject_effect base s call.live call.pc (wrapper_header_read call) (exit_canonical call) call.link tooSmall
  have returned := wrapper_fragment checked_fragments.2.2.2.2.2.2.2.2.2.2
    branch (guard.keeps_code (call.imagesAllowed .wrapper) (call.images .wrapper)) (call.imagesAllowed .wrapper)
    (return_grants call ready registered.live registered.stack) live
  have complete := guard.append returned
  have reference : call.reference = (1, none) := gcmAE_reject call.key call.iv call.plaintext call.associated _ short
  refine ⟨complete, ⟨restored, stack, live, registers, complete.keeps_platform, ?_, ?_, ?_⟩, ?_⟩
  · rw [reference]; exact status
  · intro _ someOutput
    rw [reference] at someOutput
    contradiction
  · intro p _ off _
    exact frame p (outside_saved call p off)
  · rw [rejectionEvents, List.length_append, observations_length]
    have : (returnCode 824#64 7).length = 8 := rfl
    omega

end Crypto.AES128GCMAE.X86_64
