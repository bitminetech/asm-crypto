import Proofs.BlsFpPow.ARMOutput
import Proofs.BlsFpPow.ARMCopyPublic
import Proofs.BlsFpPow.ARMReturnPublic

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
theorem output_paired {base : Word} {c d : Invocation base} {s t : State}
    (left : SeedFrame c s) (right : SeedFrame d t)
    (pcS : s.pc = base + 404#64) (pcT : t.pc = base + 404#64)
    (imageS : (imageAt base .wrapper).CodeLoaded s.mem) (imageT : (imageAt base .wrapper).CodeLoaded t.mem)
    (sp : c.cpu.sp = d.cpu.sp) (destination : (outputArea c.cpu).base = (outputArea d.cpu).base)
    (link : c.cpu.readReg64 .lr = d.cpu.readReg64 .lr) :
    ∃ events, events.length = 16 ∧ LinkedExecution (imageAt base) s events (outputState s) ∧
      LinkedExecution (imageAt base) t events (outputState t) := by
  let readyS := runDecoded outputPointers s
  let readyT := runDecoded outputPointers t
  let copiedS := runDecoded copy48 readyS
  let copiedT := runDecoded copy48 readyT
  have ptrS := output_pointers s
  have ptrT := output_pointers t
  have activeS := ptrS.status.trans left.active
  have activeT := ptrT.status.trans right.active
  have sameSP := left.working.stack.trans ((congrArg (· - 912#64) sp).trans right.working.stack.symm)
  have equalSource := (output_source left).symm.trans (sameSP.trans (output_source right))
  have known : PublicRegisters [] s t := ⟨pcS.trans pcT.symm, sameSP, fun _ h => (List.not_mem_nil h).elim⟩
  have firstCode : Checked 404 outputPointers := by decide +kernel
  obtain ⟨first, prepS, pathS⟩ := wrapper_fragment firstCode pcS imageS activeS
  obtain ⟨_, prepT, pathT⟩ := wrapper_fragment firstCode pcT imageT activeT
  have same := (replay_public prepS prepT known (by intro h; contradiction) (by decide +kernel)).1
  have sourceS := ptrS.source.trans (output_source left)
  have sourceT := ptrT.source.trans (output_source right)
  have targetS := ptrS.target.trans left.destination
  have targetT := ptrT.target.trans right.destination
  have copyRightsS := output_copy_access c left
  have copyRightsT := output_copy_access d right
  have readyPCs : readyS.pc = base + BitVec.ofNat 64 CopySite.output.offset := by
    change (runDecoded outputPointers s).pc = _
    rw [ptrS.pc, pcS, BitVec.add_assoc]; rfl
  have readyPCt : readyT.pc = base + BitVec.ofNat 64 CopySite.output.offset := by
    change (runDecoded outputPointers t).pc = _
    rw [ptrT.pc, pcT, BitVec.add_assoc]; rfl
  have sameReadyStack := ptrS.stack.trans (sameSP.trans ptrT.stack.symm)
  have sharedRights : CopyAccess readyT (outputArea c.cpu).base (slot c.cpu 0).base := by
    rwa [destination, equalSource]
  obtain ⟨middle, copyLength, copyS, copyT⟩ := CopySite.output.paired readyPCs readyPCt (pathS.keeps_code imageS)
    (pathT.keeps_code imageT) activeS activeT sameReadyStack copyRightsS sharedRights targetS
    (targetT.trans destination.symm) sourceS (sourceT.trans equalSource.symm)
  obtain ⟨_, _, copiedEffectS⟩ := CopySite.output.execute readyPCs activeS (pathS.keeps_code imageS) copyRightsS targetS sourceS
  obtain ⟨_, _, copiedEffectT⟩ := CopySite.output.execute readyPCt activeT (pathT.keeps_code imageT) copyRightsT targetT sourceT
  have frontS := pathS.append copyS
  have frontT := pathT.append copyT
  have restoredS := output_return_area c left ptrS copyS copiedEffectS
  have restoredT := output_return_area d right ptrT copyT copiedEffectT
  have copiedPCs : copiedS.pc = base + 436#64 := by
    change (runDecoded copy48 readyS).pc = _
    rw [copiedEffectS.pc, readyPCs, BitVec.add_assoc]; rfl
  have copiedPCt : copiedT.pc = base + 436#64 := by
    change (runDecoded copy48 readyT).pc = _
    rw [copiedEffectT.pc, readyPCt, BitVec.add_assoc]; rfl
  obtain ⟨last, returnLength, endS, endT⟩ := restoredS.paired restoredT copiedPCs copiedPCt (copiedEffectS.live.trans activeS)
    (copiedEffectT.live.trans activeT) (frontS.keeps_code imageS) (frontT.keeps_code imageT) sp link
  refine ⟨(first ++ middle) ++ last, ?_, frontS.append endS, same.symm ▸ frontT.append endT⟩
  rw [List.length_append, List.length_append, prepS.event_count, copyLength, returnLength]
  rfl

end Crypto.BlsFpPow.ARM64
