import Proofs.BlsFpPow.X86StandardPublicValue
import Proofs.BlsFpPow.X86ADXPublicValue
import Proofs.AES128CTR.X86FrameTrace

namespace Crypto.BlsFpPow.X86_64.Standard
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.X25519.Mul.X86_64 (publicEvents pure_observe)
open Crypto.BlsFpPow.X86_64 (writeArgs)

theorem output_public {accelerated : Bool} {base : Val} {a b : Invocation accelerated base}
    (same : SamePublic a b) {s t : Cpu} (left : TableFrame a s) (right : TableFrame b t)
    (pcS : s.rip = base + 651#64) (pcT : t.rip = base + 651#64) :
    outputEvents s = outputEvents t := by
  have first := write_pointers s left.active
  have second := write_pointers t right.active
  have stack := left.stack.trans (same.local_stack.trans right.stack.symm)
  have dest := left.output.trans (same.output.trans right.output.symm)
  have pc := pcS.trans pcT.symm
  have prep : publicEvents writeArgs s = publicEvents writeArgs t := by
    apply pure_observe _ (by decide +kernel) pc first.active second.active
    intro op h state
    simp only [writeArgs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl
  have copied := moving_copy_public 6 first.active second.active (by rw [first.pc, second.pc, pc])
    (by rw [first.source, second.source, stack]) (by rw [first.destination, second.destination, dest])
  rw [outputEvents, outputEvents, prep, copied]

theorem output_count (s : Cpu) : (outputEvents s).length = 26 := by
  simp only [outputEvents, List.length_append, observation_count]
  decide +kernel

def returnOutput (s : Cpu) : Cpu := execute (returnCode 824#64 7) (cleared (writtenOutput s))

theorem finish_trace_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    publicEvents [zeroStatus] s ++ publicEvents (returnCode 824#64 7) (cleared s) =
    publicEvents [zeroStatus] t ++ publicEvents (returnCode 824#64 7) (cleared t) := by
  have front : publicEvents [zeroStatus] s = publicEvents [zeroStatus] t := by
    change [(s.rip, zeroStatus, [])] = [(t.rip, zeroStatus, [])]
    rw [pc]
  have rip : (cleared s).rip = (cleared t).rip := by simp [cleared, pc]
  have stack : (cleared s).regs.get .rsp = (cleared t).regs.get .rsp := by
    simp [cleared, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp), sp]
  have tail := Crypto.AES128CTR.X86_64.caller_return_public 824#64 7 rip stack
    (show (cleared s).ms = none from liveS) (show (cleared t).ms = none from liveT)
  change publicEvents (returnCode 824#64 7) (cleared s) = publicEvents (returnCode 824#64 7) (cleared t) at tail
  rw [front, tail]

theorem result_after {accelerated : Bool} {base : Val} (c : Invocation accelerated base)
    {out before : Cpu} {events : List Event}
    (value : (Crypto.BlsFpMul.X86_64.readLimbs before.mem (outputArea c.cpu).base).value = tableValue c c.exponentWords.value)
    (endCall : Returned c.cpu before out) (status : out.regs.get .rax = 0#64)
    (full : Native accelerated base c.authority c.cpu events out) : Result c out := by
  have bound : (Crypto.BlsFpMul.X86_64.readLimbs out.mem (outputArea c.cpu).base).value = tableValue c c.exponentWords.value := by
    rw [endCall.memory]
    exact value
  refine ⟨result_reference c out bound, status, endCall.pc, endCall.stack, endCall.live, endCall.saved, full.platform, ?_⟩
  intro p held external
  exact full.keeps_unwritable p (fun h => external (c.permissions.write p h))

theorem finish_paired {accelerated : Bool} {base : Val} {a b : Invocation accelerated base}
    (same : SamePublic a b) {s t : Cpu} {prior : List Event}
    (frontS : Native accelerated base a.authority a.cpu prior s) (frontT : Native accelerated base b.authority b.cpu prior t)
    (frameS : TableFrame a s) (frameT : TableFrame b t)
    (valueS : (slotWords a.cpu s 0).value = tableValue a a.exponentWords.value)
    (valueT : (slotWords b.cpu t 0).value = tableValue b b.exponentWords.value)
    (atS : s.rip = base + 651#64) (atT : t.rip = base + 651#64) :
    ∃ events, events.length = prior.length + 35 ∧
      Native accelerated base a.authority a.cpu events (returnOutput s) ∧
      Native accelerated base b.authority b.cpu events (returnOutput t) ∧
      Result a (returnOutput s) ∧ Result b (returnOutput t) := by
  obtain ⟨copyS, pcS, ls, spS, valS, linkS, savedS⟩ := copy_output_exact a frameS valueS atS (frontS.keeps_code a.wrapperRights a.image)
  obtain ⟨copyT, pcT, lt, spT, valT, linkT, savedT⟩ := copy_output_exact b frameT valueT atT (frontT.keeps_code b.wrapperRights b.image)
  have copyShared : WrapperReplay accelerated base b.authority t (outputEvents s) (writtenOutput t) :=
    (output_public same frameS frameT atS atT).symm ▸ copyT
  have preS := frontS.append (Native.ofWrapper copyS)
  have preT := frontT.append (Native.ofWrapper copyShared)
  obtain ⟨tailS, retS, statusS⟩ := finish_status_exact a pcS spS ls (preS.keeps_code a.wrapperRights a.image) linkS savedS
  obtain ⟨tailT, retT, statusT⟩ := finish_status_exact b pcT spT lt (preT.keeps_code b.wrapperRights b.image) linkT savedT
  have stack := spS.trans (same.local_stack.trans spT.symm)
  have tailShared : WrapperReplay accelerated base b.authority (writtenOutput t)
      (publicEvents [zeroStatus] (writtenOutput s) ++ publicEvents (returnCode 824#64 7) (cleared (writtenOutput s)))
      (returnOutput t) := (finish_trace_public (pcS.trans pcT.symm) stack ls lt).symm ▸ tailT
  have allS := preS.append (Native.ofWrapper tailS)
  have allT := preT.append (Native.ofWrapper tailShared)
  refine ⟨_, ?_, allS, allT, result_after a valS retS statusS allS, result_after b valT retT statusT allT⟩
  simp only [List.length_append, output_count, observation_count]
  have size : [zeroStatus].length + (returnCode 824#64 7).length = 9 := by decide +kernel
  rw [size]

end Crypto.BlsFpPow.X86_64.Standard
