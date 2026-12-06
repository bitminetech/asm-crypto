import Proofs.AES128GCMAD.RISCVCompletion
import Proofs.AES128GCMAD.RISCVReject

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access Reg BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.AES128CTR.RISCV64 (observations)
open Crypto.AES128GCMAE.RISCV64 (SailPath wrapperOutputCapacity wrapperReturn)
open Crypto.Reference (gcmAD_short gcmAD_small gcmAD_wrongTag)

inductive InvocationTrace {base : Addr} (call : Invocation base) : List (List Access) → Prop
  | short (size : call.sealed.bytes.size < 16) :
      InvocationTrace call (shortEvents call.cpu ++ observations returnCode (afterTagLength call.cpu))
  | small (hasTag : 16 ≤ call.sealed.bytes.size)
      (capacity : (wrapperOutputCapacity call.cpu).toNat < 24 + (call.sealed.bytes.size - 16)) :
      InvocationTrace call (smallEvents call.cpu (decide ((wrapperOutputCapacity call.cpu).toNat < 24)) ++
        observations returnCode (afterGuards call.cpu))
  | wrong {s : CPU} {tested : List (List Access)} (hasTag : 16 ≤ call.sealed.bytes.size)
      (room : 24 + (call.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity call.cpu).toNat) (mismatch : ¬matched call)
      (checked : TagChecked call s) (events : CheckedTrace call s tested) :
      InvocationTrace call (tested ++ observations returnCode s)
  | openMessage {events : List (List Access)} (hasTag : 16 ≤ call.sealed.bytes.size)
      (room : 24 + (call.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity call.cpu).toNat) (matchTag : matched call)
      (opened : OpenTrace call events) : InvocationTrace call events

set_option maxRecDepth 11500 in
set_option maxHeartbeats 3200000 in
theorem execute_native {base : Addr} (call : Invocation base) :
    ∃ events out, NativePath call call.cpu events out ∧ Completion call out ∧ InvocationTrace call events := by
  by_cases short : call.sealed.bytes.size < 16
  · obtain ⟨read, rejected⟩ := short_native call short
    have past : NativePath call call.cpu (shortEvents call.cpu) (afterTagLength call.cpu) := by
      simpa only [List.nil_append] using (NativePath.done call.cpu).add_wrapper read
    have reference : call.reference = (3, none) := gcmAD_short _ _ _ _ _ short
    obtain ⟨native, complete⟩ := complete_rejection call past rejected.pc rejected.stack rejected.statusReg reference
      (fun p _ => congrArg (·.cells p) rejected.memory)
    exact ⟨_, _, native, complete, .short short⟩
  have tag := Nat.le_of_not_gt short
  by_cases insufficient : (wrapperOutputCapacity call.cpu).toNat < 24 + (call.sealed.bytes.size - 16)
  · obtain ⟨read, rejected⟩ := small_native call tag insufficient
    have past : NativePath call call.cpu
        (smallEvents call.cpu (decide ((wrapperOutputCapacity call.cpu).toNat < 24))) (afterGuards call.cpu) := by
      simpa only [List.nil_append] using (NativePath.done call.cpu).add_wrapper read
    have reference : call.reference = (1, none) := gcmAD_small _ _ _ _ _ tag insufficient
    obtain ⟨native, complete⟩ := complete_rejection call past rejected.pc rejected.stack rejected.statusReg reference
      (fun p _ => congrArg (·.cells p) rejected.memory)
    exact ⟨_, _, native, complete, .small tag insufficient⟩
  have room := Nat.le_of_not_gt insufficient
  by_cases accepted : matched call
  · obtain ⟨events, out, native, complete, stat⟩ := complete_open call tag room accepted
    exact ⟨events, out, native, complete, .openMessage tag room accepted stat⟩
  · obtain ⟨events, checked, past, state, observed, frame⟩ := check_native call tag room
    have pc := state.next
    rw [if_neg accepted] at pc
    have reference : call.reference = (3, none) := gcmAD_wrongTag _ _ _ _ _ tag room accepted
    obtain ⟨native, complete⟩ := complete_rejection call past pc state.stack state.status reference frame
    exact ⟨_, _, native, complete, .wrong tag room accepted state observed⟩

set_option maxRecDepth 11000 in
theorem execute_scheduled {base : Addr} (call : Invocation base) (env : Environment call) :
    ∃ events out final, SailPath env.schedule 0 call.machine call.cpu events final out ∧ Result call out final ∧
      (∀ group ∈ events, ∀ access ∈ group, CallAccess call.scope (Crypto.RISCV64.memoryEvent access)) ∧
      InvocationTrace call events := by
  obtain ⟨events, cpu, native, result, observed⟩ := execute_native call
  obtain ⟨final, out, actual, agreement, view, system⟩ :=
    native.sail env 0 (BorrowAgreement.refl _ _) call.board call.view
  have reg (r : Reg) : out.reg r = cpu.reg r := by unfold CPU.reg; rw [agreement.registers]
  refine ⟨events, out, final, actual, ⟨agreement.pc.symm.trans result.returned, (reg _).trans result.stack,
    fun i => (reg _).trans (result.saved i), fun r h => (reg r).trans (native.keeps_platform r h), view, system,
    (reg _).trans result.status, ?_, ?_⟩, native.borrowed_accesses, observed⟩
  · intro value valueEq
    obtain ⟨layout, within, encoded⟩ := result.output value valueEq
    refine ⟨layout, within, encoded.preserved layout within call.outputAccess.valid ?_⟩
    intro p inside
    exact (agreement.memory p (.inr (.inr inside))).symm
  · intro p owned offStack offWritten
    exact (agreement.memory p owned).symm.trans (result.frame p offStack offWritten)

end Crypto.AES128GCMAD.RISCV64
