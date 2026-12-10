import Proofs.BlsFpPow.ARMStandardCopyExact
import Proofs.AES128CTR.ARM64PublicFragment
import Proofs.BlsG1Neg.ARM64CopyTrace

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public)
open Crypto.BlsFpPow.ARM64 (copy48 CopyAccess)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Crypto.BlsG1Neg.ARM64 (pairCode pairEventsSeries series_events WordGrants)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem copy_observations {s : State} {dst src : Word} (rights : CopyAccess s dst src)
    (target : pairTarget s = dst) (source : pairSource s = src) :
    decodedEvents copy48 s = pairEventsSeries 3 s.pc s.sp src dst := by
  have grants : WordGrants s.mem (s.readReg64 .x11) (s.readReg64 .x12) 6 := by
    intro i fits
    change s.mem.canRead (pairSource s + BitVec.ofNat 64 (8 * i)) 8 = true ∧
      s.mem.canWrite (pairTarget s + BitVec.ofNat 64 (8 * i)) 8 = true
    rw [source, target]
    exact ⟨rights.readable ⟨i, fits⟩, rights.writable ⟨i, fits⟩⟩
  have seen := series_events 3 s grants
  change decodedEvents copy48 s = pairEventsSeries 3 s.pc s.sp (pairSource s) (pairTarget s) at seen
  rwa [source, target] at seen

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem scratch_copy_paired {base : Word} {c d : Invocation base} {s t : State}
    (workS : WorkingMemory c s) (workT : WorkingMemory d t)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (pcS : s.pc = base + 396#64) (pcT : t.pc = base + 396#64)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (mulS : (imageAt base .product).CodeLoaded s.mem) (mulT : (imageAt base .product).CodeLoaded t.mem)
    (stack : c.cpu.sp = d.cpu.sp) :
    ∃ events, events.length = 8 ∧ LinkedExecution (imageAt base) s events (scratchResult s) ∧
      LinkedExecution (imageAt base) t events (scratchResult t) := by
  obtain ⟨_, _, _, _, _, _, activeS, _⟩ := scratch_copy_exact c workS liveS pcS codeS mulS
  obtain ⟨_, _, _, _, _, _, activeT, _⟩ := scratch_copy_exact d workT liveT pcT codeT mulT
  let ps := runDecoded scratchPointers s
  let pt := runDecoded scratchPointers t
  have ptrS := scratch_pointers s
  have ptrT := scratch_pointers t
  have midPCs : ps.pc = base + 404#64 := by rw [ptrS.2.2.2.1, pcS]; bv_omega
  have midPCt : pt.pc = base + 404#64 := by rw [ptrT.2.2.2.1, pcT]; bv_omega
  obtain ⟨head, prepS, startS⟩ := wrapper_fragment scratch_pointer_bytes pcS codeS (ptrS.2.2.2.2.2.trans liveS)
  obtain ⟨headT, prepT, startT⟩ := wrapper_fragment scratch_pointer_bytes pcT codeT (ptrT.2.2.2.2.2.trans liveT)
  have sameStack : s.sp = t.sp := workS.stack.trans ((congrArg (· - 912#64) stack).trans workT.stack.symm)
  have known : PublicRegisters [] s t := ⟨pcS.trans pcT.symm, sameStack, fun _ h => (List.not_mem_nil h).elim⟩
  have first : head = headT := (replay_public prepS prepT known (by intro h; contradiction) (by decide +kernel)).1
  have access {c : Invocation base} {u : State} (work : WorkingMemory c u) :
      CopyAccess (runDecoded scratchPointers u) u.sp (u.sp + 48#64) := by
    have ptr := scratch_pointers u
    have moved := work.move ptr.2.2.2.2.1 ptr.2.2.1
    have dst : u.sp = (slot c.cpu 0).base := by rw [slot_base, work.stack]; simp
    have src : u.sp + 48#64 = (slot c.cpu 1).base := by rw [slot_base, work.stack]; rfl
    rw [src, dst]
    refine ⟨slot_valid c 0, slot_valid c 1, .inr (slot_separated c (by decide : (0 : Slot).val < (1 : Slot).val)), ?_, ?_⟩
    · intro i
      exact moved.stackRead _ (slot_valid c 1) (fun _ => slot_in_stack c 1) _ (by change _ ≤ 48; have := i.isLt; omega)
    · intro i
      exact moved.stackWrite _ (slot_valid c 0) (fun _ => slot_in_stack c 0) _ (by change _ ≤ 48; have := i.isLt; omega)
  obtain ⟨tail, cpS, lastS⟩ := wrapper_fragment scratch_copy_bytes midPCs (startS.keeps_code codeS) activeS
  obtain ⟨tailT, cpT, lastT⟩ := wrapper_fragment scratch_copy_bytes midPCt (startT.keeps_code codeT) activeT
  have copiedS := copy_observations (access workS) ptrS.2.1 ptrS.1
  have copiedT := copy_observations (access workT) ptrT.2.1 ptrT.1
  have second : tail = tailT := cpS.decoded_events.trans (copiedS.trans
    ((congrArg₂ (fun pc sp => pairEventsSeries 3 pc sp (sp + 48#64) sp)
      (midPCs.trans midPCt.symm) sameStack).trans (copiedT.symm.trans cpT.decoded_events.symm)))
  refine ⟨head ++ tail, ?_, ?_, ?_⟩
  · rw [List.length_append, prepS.event_count, cpS.event_count]; rfl
  · exact startS.append lastS
  · rw [first, second]; exact startT.append lastT

end Crypto.BlsFpPow.ARM64.Standard
