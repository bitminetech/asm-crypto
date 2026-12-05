import Proofs.BlsFpPow.X86PublicValue
import Proofs.AES128CTR.X86FrameTrace

namespace Crypto.BlsFpPow.X86_64

open X86
open Crypto.Baseline (CallAccess)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event ReportedAccess Environment)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.X25519.Mul.X86_64 (publicEvents pure_observe)

theorem output_public {base : Val} {a b : Invocation base} (same : SamePublic a b) {s t : Cpu}
    (left : Evaluated a s) (right : Evaluated b t) :
    outputEvents s = outputEvents t := by
  have first := write_pointers s left.frame.active
  have second := write_pointers t right.frame.active
  have stack := left.frame.stack.trans (same.local_stack.trans right.frame.stack.symm)
  have dest := left.frame.output.trans (same.output.trans right.frame.output.symm)
  have pc := left.pc.trans right.pc.symm
  have prep : publicEvents writeArgs s = publicEvents writeArgs t := by
    apply pure_observe _ (by decide +kernel) pc first.active second.active
    intro op h state
    simp only [writeArgs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl
  have copied := moving_copy_public 6 first.active second.active (by rw [first.pc, second.pc, pc])
    (by rw [first.source, second.source, stack]) (by rw [first.destination, second.destination, dest])
  rw [outputEvents, outputEvents, prep, copied]

private theorem output_count (s : Cpu) : (outputEvents s).length = 26 := by
  simp only [outputEvents, List.length_append, observation_count]
  decide +kernel

private theorem return_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    publicEvents (returnCode 824#64 7) s = publicEvents (returnCode 824#64 7) t :=
  Crypto.AES128CTR.X86_64.caller_return_public 824#64 7 pc sp liveS liveT

private theorem return_count (s : Cpu) : (publicEvents (returnCode 824#64 7) s).length = 8 := by
  rw [observation_count]
  decide +kernel

private def returnOutput (s : Cpu) : Cpu := execute (returnCode 824#64 7) (writtenOutput s)

private theorem result_after {base : Val} (c : Invocation base) {s out before : Cpu} {events : List Event}
    (value : (Crypto.BlsFpMul.X86_64.readLimbs before.mem (outputArea c.cpu).base).value = tableValue c c.exponentWords.value)
    (endCall : Returned c.cpu before out) (full : Native base c.authority c.cpu events out) : Result c out := by
  have bound : (Crypto.BlsFpMul.X86_64.readLimbs out.mem (outputArea c.cpu).base).value = tableValue c c.exponentWords.value := by
    rw [endCall.memory]
    exact value
  refine ⟨result_reference c out bound, endCall.pc, endCall.stack, endCall.live, endCall.saved, full.platform, ?_⟩
  intro p held external
  exact full.keeps_unwritable p (fun h => external (c.permissions.write p h))

set_option maxRecDepth 16000 in
theorem finish_paired {base : Val} {a b : Invocation base} (same : SamePublic a b) {s t : Cpu} {prior : List Event}
    (frontS : Native base a.authority a.cpu prior s) (frontT : Native base b.authority b.cpu prior t)
    (left : Evaluated a s) (right : Evaluated b t) :
    ∃ events, events.length = prior.length + 34 ∧
      Native base a.authority a.cpu events (returnOutput s) ∧ Native base b.authority b.cpu events (returnOutput t) ∧
      Result a (returnOutput s) ∧ Result b (returnOutput t) := by
  obtain ⟨copyS, pcS, ls, spS, valS, linkS, savedS⟩ := copy_output_exact a left (frontS.keeps_code a.wrapperRights a.image)
  obtain ⟨copyT, pcT, lt, spT, valT, linkT, savedT⟩ := copy_output_exact b right (frontT.keeps_code b.wrapperRights b.image)
  have copyShared : WrapperReplay base b.authority t (outputEvents s) (writtenOutput t) :=
    (output_public same left right).symm ▸ copyT
  have preS := frontS.append (Native.ofWrapper copyS)
  have preT := frontT.append (Native.ofWrapper copyShared)
  obtain ⟨tailS, retS⟩ := finish_call_exact a pcS spS ls (preS.keeps_code a.wrapperRights a.image) linkS savedS
  obtain ⟨tailT, retT⟩ := finish_call_exact b pcT spT lt (preT.keeps_code b.wrapperRights b.image) linkT savedT
  have stack := spS.trans (same.local_stack.trans spT.symm)
  have tailShared : WrapperReplay base b.authority (writtenOutput t)
      (publicEvents (returnCode 824#64 7) (writtenOutput s)) (returnOutput t) :=
    (return_public (pcS.trans pcT.symm) stack ls lt).symm ▸ tailT
  have allS := preS.append (Native.ofWrapper tailS)
  have allT := preT.append (Native.ofWrapper tailShared)
  refine ⟨_, ?_, allS, allT, result_after a (s := s) valS retS allS, result_after b (s := t) valT retT allT⟩
  rw [List.length_append, List.length_append, output_count, return_count, Nat.add_assoc]

end Crypto.BlsFpPow.X86_64
