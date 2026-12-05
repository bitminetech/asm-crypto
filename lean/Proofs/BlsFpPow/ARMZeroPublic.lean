import Proofs.BlsFpPow.ARMZero
import Proofs.BlsFpPow.ARMCopyPublic

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Crypto.ChaCha20.ARM64 (execute)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 6500000 in
theorem zero_paired {base : Word} {c d : Invocation base} {s t : State} (left : Scanned c s) (right : Scanned d t)
    (pcS : s.pc = base + 184#64) (pcT : t.pc = base + 184#64)
    (imageS : (imageAt base .wrapper).CodeLoaded s.mem) (imageT : (imageAt base .wrapper).CodeLoaded t.mem)
    (stack : c.cpu.sp = d.cpu.sp) :
    ∃ events, events.length = 10 ∧
      LinkedExecution (imageAt base) s events (zeroState s) ∧ LinkedExecution (imageAt base) t events (zeroState t) := by
  let first := pointAtOne 184 0
  let readyS := runDecoded first s
  let readyT := runDecoded first t
  let copiedS := runDecoded copy48 readyS
  let copiedT := runDecoded copy48 readyT
  obtain ⟨ptrS, rightsS⟩ := zero_copy_access c left pcS
  obtain ⟨ptrT, rightsT⟩ := zero_copy_access d right pcT
  have sameSP := left.frame.working.stack.trans ((congrArg (· - 912#64) stack).trans right.frame.working.stack.symm)
  have readyLiveS := ptrS.status.trans left.frame.active
  have readyLiveT := ptrT.status.trans right.frame.active
  have bytes : Checked 184 first := by decide +kernel
  obtain ⟨startEvents, prepS, pathS⟩ := wrapper_fragment bytes pcS imageS readyLiveS
  obtain ⟨_, prepT, pathT⟩ := wrapper_fragment bytes pcT imageT readyLiveT
  have known : PublicRegisters [] s t := ⟨pcS.trans pcT.symm, sameSP, fun _ h => (List.not_mem_nil h).elim⟩
  have trace := (replay_public prepS prepT known (by intro h; contradiction) (by decide +kernel)).1
  have readyPCs : readyS.pc = base + BitVec.ofNat 64 CopySite.emptyPower.offset := by
    change (runDecoded (pointAtOne 184 0) s).pc = _
    rw [ptrS.pc, pcS, BitVec.add_assoc]; rfl
  have readyPCt : readyT.pc = base + BitVec.ofNat 64 CopySite.emptyPower.offset := by
    change (runDecoded (pointAtOne 184 0) t).pc = _
    rw [ptrT.pc, pcT, BitVec.add_assoc]; rfl
  have baseS : s.sp = (slot c.cpu 0).base := left.frame.working.stack.trans (slot_zero c).symm
  have baseT : t.sp = (slot d.cpu 0).base := right.frame.working.stack.trans (slot_zero d).symm
  have outSame := baseS.symm.trans (sameSP.trans baseT)
  have rights : CopyAccess readyT (slot c.cpu 0).base (oneArea base).base := by rwa [outSame]
  have destS := ptrS.target.trans baseS
  have destT := ptrT.target.trans baseT
  obtain ⟨copyEvents, copyCount, copyS, copyT⟩ := CopySite.emptyPower.paired readyPCs readyPCt (pathS.keeps_code imageS)
    (pathT.keeps_code imageT) readyLiveS readyLiveT (ptrS.stack.trans (sameSP.trans ptrT.stack.symm))
    rightsS rights destS (destT.trans outSame.symm) ptrS.source ptrT.source
  have afterS := rightsS.effect destS ptrS.source
  have afterT := rightsT.effect destT ptrT.source
  have pcAfterS : copiedS.pc = base + BitVec.ofNat 64 220 := by
    change (runDecoded copy48 readyS).pc = _
    rw [afterS.pc, readyPCs, BitVec.add_assoc]; rfl
  have pcAfterT : copiedT.pc = base + BitVec.ofNat 64 220 := by
    change (runDecoded copy48 readyT).pc = _
    rw [afterT.pc, readyPCt, BitVec.add_assoc]; rfl
  have live (u : State) : (execute zeroJump u).status = u.status := rfl
  have jumpBytes : Checked 220 [zeroJump] := by decide +kernel
  have frontS := pathS.append copyS
  have frontT := pathT.append copyT
  obtain ⟨jumpEvents, jumpS, lastS⟩ := wrapper_fragment jumpBytes pcAfterS (frontS.keeps_code imageS)
    ((live copiedS).trans (afterS.live.trans readyLiveS))
  obtain ⟨_, jumpT, lastT⟩ := wrapper_fragment jumpBytes pcAfterT (frontT.keeps_code imageT)
    ((live copiedT).trans (afterT.live.trans readyLiveT))
  have copiedStack := afterS.stack.trans (ptrS.stack.trans (sameSP.trans (ptrT.stack.symm.trans afterT.stack.symm)))
  have jumpPublic : PublicRegisters [] copiedS copiedT := ⟨pcAfterS.trans pcAfterT.symm, copiedStack,
    fun _ h => (List.not_mem_nil h).elim⟩
  have tail := (replay_public jumpS jumpT jumpPublic (by intro h; contradiction) (by decide +kernel)).1
  refine ⟨(startEvents ++ copyEvents) ++ jumpEvents, ?_, frontS.append lastS, trace.symm ▸ frontT.append (tail.symm ▸ lastT)⟩
  rw [List.length_append, List.length_append, prepS.event_count, copyCount, jumpS.event_count]
  rfl

end Crypto.BlsFpPow.ARM64
