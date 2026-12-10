import Proofs.BlsFpPow.ARMStandardZeroExact
import Proofs.BlsFpPow.ARMStandardCopyPublic

namespace Crypto.BlsFpPow.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Crypto.BlsFpPow.ARM64 (copy48 CopyAccess fullStack)
open Crypto.BlsG1Neg.ARM64 (pairEventsSeries)
open Crypto.ChaCha20.ARM64 (execute)
open EthLib.Cryptography.Bls (Fp)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem zero_body_paired {base dst src : Word} {s t : State}
    (pcS : s.pc = base + 196#64) (pcT : t.pc = base + 196#64)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (sp : s.sp = t.sp)
    (left : CopyAccess s dst src) (right : CopyAccess t dst src)
    (toS : pairTarget s = dst) (toT : pairTarget t = dst) (fromS : pairSource s = src) (fromT : pairSource t = src) :
    ∃ events, events.length = 6 ∧ LinkedExecution (imageAt base) s events (runDecoded copy48 s) ∧
      LinkedExecution (imageAt base) t events (runDecoded copy48 t) := by
  have effectS := left.effect toS fromS
  have effectT := right.effect toT fromT
  obtain ⟨_, replayS, pathS⟩ := wrapper_fragment zero_copy_bytes pcS codeS (effectS.live.trans liveS)
  obtain ⟨_, replayT, pathT⟩ := wrapper_fragment zero_copy_bytes pcT codeT (effectT.live.trans liveT)
  have eq := replayS.decoded_events.trans ((copy_observations left toS fromS).trans
    ((congrArg₂ (fun pc stack => pairEventsSeries 3 pc stack src dst) (pcS.trans pcT.symm) sp).trans
      ((copy_observations right toT fromT).symm.trans replayT.decoded_events.symm)))
  exact ⟨_, replayS.event_count, pathS, eq.symm ▸ pathT⟩

private theorem zero_access {base : Word} (c : Invocation base) {s : State}
    (work : WorkingMemory c s) (pc : s.pc = base + 184#64) :
    let ready := runDecoded (pointAtOne 184 0) s
    CopyAccess ready (slot c.cpu 0).base (oneArea base).base ∧
      pairTarget ready = (slot c.cpu 0).base ∧ pairSource ready = (oneArea base).base := by
  let ready := runDecoded (pointAtOne 184 0) s
  have ptr := one_pointers s base 184 0 pc
  have workReady := work.move ptr.memory ptr.stack
  have apart : (fullStack c.cpu).Disjoint (oneArea base) := fun p h =>
    c.constantsDisjoint p (.inr h.1) (.inl h.2)
  have separate : (slot c.cpu 0).Disjoint (oneArea base) := fun p h =>
    apart p ⟨slot_in_stack c 0 h.1, h.2⟩
  have target : pairTarget ready = (slot c.cpu 0).base := by rw [ptr.target, slot_base, work.stack]; simp
  refine ⟨⟨slot_valid c 0, c.validOne, .inr separate, ?_, ?_⟩, target, ptr.source⟩
  · intro k
    exact workReady.readable _ _ (caller_region_read _ _ c.validOne c.oneRead _ _ (by change _ ≤ 48; have := k.isLt; omega))
  · intro k
    exact workReady.stackWrite _ (slot_valid c 0) (fun _ => slot_in_stack c 0) _ (by change _ ≤ 48; have := k.isLt; omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem zero_paired {base : Word} {c d : Invocation base} {s t : State} {a b : Fp}
    (workS : WorkingMemory c s) (workT : WorkingMemory d t) (liveS : s.status = .Running) (liveT : t.status = .Running)
    (pcS : s.pc = base + 184#64) (pcT : t.pc = base + 184#64)
    (dstS : s.readReg64 .x19 = (outputArea c.cpu).base) (dstT : t.readReg64 .x19 = (outputArea d.cpu).base)
    (addrS : s.readReg64 .x20 = (exponentArea c.cpu).base) (addrT : t.readReg64 .x20 = (exponentArea d.cpu).base)
    (tableS : ∀ j : Fin 16, 0 < j.val → (Crypto.BlsFpNeg.ARM64.readWords s.mem (slot c.cpu (tableSlot j)).base).value = powerValue a j.val)
    (tableT : ∀ j : Fin 16, 0 < j.val → (Crypto.BlsFpNeg.ARM64.readWords t.mem (slot d.cpu (tableSlot j)).base).value = powerValue b j.val)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (mulS : (imageAt base .product).CodeLoaded s.mem) (mulT : (imageAt base .product).CodeLoaded t.mem)
    (stack : c.cpu.sp = d.cpu.sp) :
    ∃ outS outT events, events.length = 10 ∧ LinkedExecution (imageAt base) s events outS ∧
      LinkedExecution (imageAt base) t events outT ∧ RoundEntry c outS a 0 0 ∧ RoundEntry d outT b 0 0 := by
  let readyS := runDecoded (pointAtOne 184 0) s
  let readyT := runDecoded (pointAtOne 184 0) t
  have ptrS := one_pointers s base 184 0 pcS
  have ptrT := one_pointers t base 184 0 pcT
  have rightsS := zero_access c workS pcS
  have rightsT := zero_access d workT pcT
  have sp := workS.stack.trans ((congrArg (· - 912#64) stack).trans workT.stack.symm)
  have activeS := ptrS.status.trans liveS
  have activeT := ptrT.status.trans liveT
  obtain ⟨early, prepS, pathS⟩ := wrapper_fragment one_pointer_bytes pcS codeS activeS
  obtain ⟨earlyT, prepT, pathT⟩ := wrapper_fragment one_pointer_bytes pcT codeT activeT
  have known : PublicRegisters [] s t := ⟨pcS.trans pcT.symm, sp, fun _ h => (List.not_mem_nil h).elim⟩
  have trace := (replay_public prepS prepT known (by intro h; contradiction) (by decide +kernel)).1
  have readyPCs : readyS.pc = base + 196#64 := by rw [ptrS.pc, pcS]; bv_omega
  have readyPCt : readyT.pc = base + 196#64 := by rw [ptrT.pc, pcT]; bv_omega
  have sameSlot : (slot c.cpu 0).base = (slot d.cpu 0).base := by
    rw [slot_base, slot_base]
    exact congrArg (fun sp : Word => sp - 912#64 + BitVec.ofNat 64 (48 * (0 : Slot).val)) stack
  have shared : CopyAccess readyT (slot c.cpu 0).base (oneArea base).base := by rw [sameSlot]; exact rightsT.1
  obtain ⟨middle, count, copyS, copyT⟩ := zero_body_paired readyPCs readyPCt
    (pathS.keeps_code codeS) (pathT.keeps_code codeT) activeS activeT
    (ptrS.stack.trans (sp.trans ptrT.stack.symm)) rightsS.1 shared rightsS.2.1
    (rightsT.2.1.trans sameSlot.symm) rightsS.2.2 rightsT.2.2
  have frontS := pathS.append copyS
  have frontT := pathT.append copyT
  obtain ⟨_, _, prefixS⟩ := zero_copy_prefix_exact c a workS liveS pcS dstS addrS tableS codeS mulS
  obtain ⟨_, _, prefixT⟩ := zero_copy_prefix_exact d b workT liveT pcT dstT addrT tableT codeT mulT
  obtain ⟨_, _, entryS⟩ := finish_zero_exact c a prefixS (frontS.keeps_code codeS)
  obtain ⟨_, _, entryT⟩ := finish_zero_exact d b prefixT (frontT.keeps_code codeT)
  obtain ⟨late, jumpS, endS⟩ := wrapper_fragment zero_jump_bytes prefixS.pc (frontS.keeps_code codeS) entryS.live
  obtain ⟨lateT, jumpT, endT⟩ := wrapper_fragment zero_jump_bytes prefixT.pc (frontT.keeps_code codeT) entryT.live
  have copiedSP := prefixS.work.stack.trans ((congrArg (· - 912#64) stack).trans prefixT.work.stack.symm)
  have publicJump : PublicRegisters [] (zeroPrefixResult s) (zeroPrefixResult t) :=
    ⟨prefixS.pc.trans prefixT.pc.symm, copiedSP, fun _ h => (List.not_mem_nil h).elim⟩
  have sameJump := (replay_public jumpS jumpT publicJump (by intro h; contradiction) (by decide +kernel)).1
  refine ⟨_, _, (early ++ middle) ++ late, ?_, frontS.append endS,
    trace.symm ▸ frontT.append (sameJump.symm ▸ endT), entryS, entryT⟩
  rw [List.length_append, List.length_append, prepS.event_count, count, jumpS.event_count]
  rfl

end Crypto.BlsFpPow.ARM64.Standard
