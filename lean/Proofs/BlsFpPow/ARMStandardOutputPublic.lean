import Proofs.BlsFpPow.ARMStandardOutputExact
import Proofs.BlsFpPow.ARMStandardCopyPublic

namespace Crypto.BlsFpPow.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Crypto.BlsFpPow.ARM64 (copy48 CopyAccess outputPointers output_pointers)
open Crypto.BlsG1Neg.ARM64 (pairEventsSeries)
open EthLib.Cryptography.Bls (Fp)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem output_body_paired {base dst src : Word} {s t : State}
    (pcS : s.pc = base + 444#64) (pcT : t.pc = base + 444#64)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (sp : s.sp = t.sp)
    (left : CopyAccess s dst src) (right : CopyAccess t dst src)
    (toS : pairTarget s = dst) (toT : pairTarget t = dst)
    (fromS : pairSource s = src) (fromT : pairSource t = src) :
    ∃ events, events.length = 6 ∧ LinkedExecution (imageAt base) s events (runDecoded copy48 s) ∧
      LinkedExecution (imageAt base) t events (runDecoded copy48 t) := by
  have effectS := left.effect toS fromS
  have effectT := right.effect toT fromT
  obtain ⟨_, replayS, pathS⟩ := wrapper_fragment output_copy_bytes pcS codeS (effectS.live.trans liveS)
  obtain ⟨_, replayT, pathT⟩ := wrapper_fragment output_copy_bytes pcT codeT (effectT.live.trans liveT)
  have eq := replayS.decoded_events.trans ((copy_observations left toS fromS).trans
    ((congrArg₂ (fun pc stack => pairEventsSeries 3 pc stack src dst) (pcS.trans pcT.symm) sp).trans
      ((copy_observations right toT fromT).symm.trans replayT.decoded_events.symm)))
  exact ⟨_, replayS.event_count, pathS, eq.symm ▸ pathT⟩

private theorem output_access {base : Word} (c : Invocation base) {s : State} (a : Fp)
    (entry : RoundEntry c s a 0 c.exponentWords.value) :
    let ready := runDecoded outputPointers s
    CopyAccess ready (outputArea c.cpu).base (slot c.cpu 0).base ∧
      pairTarget ready = (outputArea c.cpu).base ∧ pairSource ready = (slot c.cpu 0).base := by
  let ready := runDecoded outputPointers s
  have ptr := output_pointers s
  have work := entry.work.move ptr.memory ptr.stack
  have src : pairSource ready = (slot c.cpu 0).base := by rw [ptr.source, slot_base, entry.work.stack]; simp
  have dst : pairTarget ready = (outputArea c.cpu).base := ptr.target.trans entry.destination
  have separate : (outputArea c.cpu).Disjoint (slot c.cpu 0) := fun p h =>
    c.stackOutput p ⟨slot_in_stack c 0 h.2, h.1⟩
  refine ⟨⟨c.validOutput, slot_valid c 0, .inr separate, ?_, ?_⟩, dst, src⟩
  · intro k
    exact work.stackRead _ (slot_valid c 0) (fun _ => slot_in_stack c 0) _ (by change _ ≤ 48; have := k.isLt; omega)
  · intro k
    rw [work.writable]
    exact caller_region_write _ _ c.validOutput c.outputWrite _ _ (by change _ ≤ 48; have := k.isLt; omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem output_paired {base : Word} {c d : Invocation base} {s t : State} {a b : Fp}
    (left : RoundEntry c s a 0 c.exponentWords.value) (right : RoundEntry d t b 0 d.exponentWords.value)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (stack : c.cpu.sp = d.cpu.sp) (destination : (outputArea c.cpu).base = (outputArea d.cpu).base) :
    ∃ events, events.length = 9 ∧ LinkedExecution (imageAt base) s events (outputResult s) ∧
      LinkedExecution (imageAt base) t events (outputResult t) := by
  have pcS : s.pc = base + 436#64 := by simpa using left.pc
  have pcT : t.pc = base + 436#64 := by simpa using right.pc
  let readyS := runDecoded outputPointers s
  let readyT := runDecoded outputPointers t
  have ptrS := output_pointers s
  have ptrT := output_pointers t
  have activeS := ptrS.status.trans left.live
  have activeT := ptrT.status.trans right.live
  have sameSP := left.work.stack.trans ((congrArg (· - 912#64) stack).trans right.work.stack.symm)
  have known : PublicRegisters [] s t := ⟨pcS.trans pcT.symm, sameSP, fun _ h => (List.not_mem_nil h).elim⟩
  obtain ⟨early, prepS, pathS⟩ := wrapper_fragment output_pointer_bytes pcS codeS activeS
  obtain ⟨earlyT, prepT, pathT⟩ := wrapper_fragment output_pointer_bytes pcT codeT activeT
  have trace := (replay_public prepS prepT known (by intro h; contradiction) (by decide +kernel)).1
  have rightsS := output_access c a left
  have rightsT := output_access d b right
  have sameSlot : (slot c.cpu 0).base = (slot d.cpu 0).base := by
    rw [slot_base, slot_base]
    exact congrArg (fun sp : Word => sp - 912#64 + BitVec.ofNat 64 (48 * (0 : Slot).val)) stack
  have shared : CopyAccess readyT (outputArea c.cpu).base (slot c.cpu 0).base := by
    rw [destination, sameSlot]; exact rightsT.1
  have readyPCs : readyS.pc = base + 444#64 := by rw [ptrS.pc, pcS]; bv_omega
  have readyPCt : readyT.pc = base + 444#64 := by rw [ptrT.pc, pcT]; bv_omega
  obtain ⟨middle, count, copyS, copyT⟩ := output_body_paired readyPCs readyPCt
    (pathS.keeps_code codeS) (pathT.keeps_code codeT) activeS activeT
    (ptrS.stack.trans (sameSP.trans ptrT.stack.symm)) rightsS.1 shared rightsS.2.1
    (rightsT.2.1.trans destination.symm) rightsS.2.2 (rightsT.2.2.trans sameSlot.symm)
  have copiedPCs : (runDecoded copy48 readyS).pc = base + 468#64 := by rw [(rightsS.1.effect rightsS.2.1 rightsS.2.2).pc, readyPCs]; bv_omega
  have copiedPCt : (runDecoded copy48 readyT).pc = base + 468#64 := by rw [(rightsT.1.effect rightsT.2.1 rightsT.2.2).pc, readyPCt]; bv_omega
  have copiedLiveS := (rightsS.1.effect rightsS.2.1 rightsS.2.2).live.trans activeS
  have copiedLiveT := (rightsT.1.effect rightsT.2.1 rightsT.2.2).live.trans activeT
  have frontS := pathS.append copyS
  have frontT := pathT.append copyT
  obtain ⟨late, statusS, endS⟩ := wrapper_fragment output_status_bytes copiedPCs (frontS.keeps_code codeS) copiedLiveS
  obtain ⟨lateT, statusT, endT⟩ := wrapper_fragment output_status_bytes copiedPCt (frontT.keeps_code codeT) copiedLiveT
  have copiedSP := (rightsS.1.effect rightsS.2.1 rightsS.2.2).stack.trans
    ((ptrS.stack.trans (sameSP.trans ptrT.stack.symm)).trans (rightsT.1.effect rightsT.2.1 rightsT.2.2).stack.symm)
  have knownStatus : PublicRegisters [] (runDecoded copy48 readyS) (runDecoded copy48 readyT) :=
    ⟨copiedPCs.trans copiedPCt.symm, copiedSP, fun _ h => (List.not_mem_nil h).elim⟩
  have sameStatus := (replay_public statusS statusT knownStatus (by intro h; contradiction) (by decide +kernel)).1
  refine ⟨(early ++ middle) ++ late, ?_, frontS.append endS, trace.symm ▸ frontT.append (sameStatus.symm ▸ endT)⟩
  rw [List.length_append, List.length_append, prepS.event_count, count, statusS.event_count]
  rfl

end Crypto.BlsFpPow.ARM64.Standard
