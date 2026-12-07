import Proofs.SHA512Blocks.X86OrdinaryFinalOutputTrace

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Ed25519.PublicKey.X86_64 (callerReturn_tracePublic)

private theorem finalRestore_observed {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    blockObservation finalRestoreCode s = blockObservation finalRestoreCode t := by
  have next (u : Cpu) (live : u.ms = none) : (step zeroStatus u).rip = u.rip + 5#64 := by
    simp [zeroStatus, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.setRip, Cpu.setReg]
  have vs := statusView s ls
  have vt := statusView t lt
  change (s.rip, zeroStatus, []) :: blockObservation _ (step zeroStatus s) =
    (t.rip, zeroStatus, []) :: blockObservation _ (step zeroStatus t)
  rw [ordinaryScalarObs, ordinaryScalarObs, pc]
  congr 1
  exact callerReturn_tracePublic 8 4
    ((next s ls).trans ((congrArg (· + 5#64) pc).trans (next t lt).symm))
    (vs.2.1.trans (sp.trans vt.2.1.symm)) vs.1 vt.1

set_option maxRecDepth 16384 in
theorem ordinaryReturnMatched {base s t m n extentS extentT a b}
    (left : CallerEntry base s m extentS a) (right : CallerEntry base t n extentT b)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    let u := finalLengthSite (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)
    let v := finalLengthSite (arbitraryFinalEntry t (ordinaryLength n)) (ordinaryLength n)
    ∃ events,
      LinkedReplay base (logicalAuthority base s m extentS) (finalEmitted u) events (arbitraryDone s (ordinaryLength m)) ∧
      LinkedReplay base (logicalAuthority base t n extentT) (finalEmitted v) events (arbitraryDone t (ordinaryLength n)) ∧
      events.length ≤ 40 := by
  have fS := ordinaryFinalReturn left
  have fT := ordinaryFinalReturn right
  have sameSP := fS.restoreSP.trans ((congrArg (fun p : Val => p - 328#64) stack).trans fT.restoreSP.symm)
  obtain ⟨_, finishS, finishT, nFinal⟩ := matchedFragment (finalFetch base) fS.placement.restore fT.placement.restore
    (finalRestore_observed fS.restoreLive fT.restoreLive (fS.restorePC.trans fT.restorePC.symm) sameSP)
  have retS := ordinaryWrapperReturn left
  have retT := ordinaryWrapperReturn right
  have retSP := fS.stack.trans ((congrArg (fun p : Val => p - 264#64) stack).trans fT.stack.symm)
  obtain ⟨_, wrapS, wrapT, nWrap⟩ := matchedFragment (wrapperFetch base) retS.restore retT.restore
    (ordinaryWrapperRestore_observed fS.live fT.live (fS.pc.trans fT.pc.symm) retSP)
  refine ⟨_, finishS.append wrapS, finishT.append wrapT, ?_⟩
  rw [List.length_append, nFinal, nWrap]
  decide +kernel

set_option maxRecDepth 16384 in
theorem ordinaryExtraBranchMatched {base s t m n extentS extentT a b}
    (left : CallerEntry base s m extentS a) (right : CallerEntry base t n extentT b)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (size : m.bytes.size = n.bytes.size) :
    let f := arbitraryFinalEntry s (ordinaryLength m)
    let g := arbitraryFinalEntry t (ordinaryLength n)
    ∃ events,
      LinkedReplay base (logicalAuthority base s m extentS) (selected f (ordinaryLength m)) events
        (finalLengthSite f (ordinaryLength m)) ∧
      LinkedReplay base (logicalAuthority base t n extentT) (selected g (ordinaryLength n)) events
        (finalLengthSite g (ordinaryLength n)) ∧ events.length ≤ 10157 := by
  let f := arbitraryFinalEntry s (ordinaryLength m)
  let g := arbitraryFinalEntry t (ordinaryLength n)
  have remS := ordinaryTailLength left
  have remT := ordinaryTailLength right
  have equal : tailLength m = tailLength n := congrArg (· % 128) size
  by_cases short : tailLength m < 112
  · have smallS : (ordinaryLength m).toNat % 128 < 112 := remS.symm ▸ short
    have smallT : (ordinaryLength n).toNat % 128 < 112 := remT.symm ▸ (equal ▸ short)
    have stopS : finalLengthSite f (ordinaryLength m) = selected f (ordinaryLength m) := if_pos smallS
    have stopT : finalLengthSite g (ordinaryLength n) = selected g (ordinaryLength n) := if_pos smallT
    exact ⟨[], stopS.symm ▸ LinkedReplay.nil _, stopT.symm ▸ LinkedReplay.nil _, by decide⟩
  · have other : ¬ tailLength n < 112 := equal ▸ short
    have longS : ¬ (ordinaryLength m).toNat % 128 < 112 := remS.symm ▸ short
    have longT : ¬ (ordinaryLength n).toNat % 128 < 112 := remT.symm ▸ other
    have stopS : finalLengthSite f (ordinaryLength m) = cleared (selected f (ordinaryLength m)) := if_neg longS
    have stopT : finalLengthSite g (ordinaryLength n) = cleared (selected g (ordinaryLength n)) := if_neg longT
    obtain ⟨events, p, q, bound⟩ := ordinaryExtraMatched left right stack (Nat.le_of_not_gt short) (Nat.le_of_not_gt other)
    exact ⟨events, stopS.symm ▸ p, stopT.symm ▸ q, bound⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem ordinaryCallMatched {base s t m n extentS extentT a b}
    (left : CallerEntry base s m extentS a) (right : CallerEntry base t n extentT b)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (input : s.regs.get .rdi = t.regs.get .rdi) (output : s.regs.get .rsi = t.regs.get .rsi)
    (offset : m.offset = n.offset) (size : m.bytes.size = n.bytes.size) :
    ∃ events,
      LinkedReplay base (logicalAuthority base s m extentS) s events (arbitraryDone s (ordinaryLength m)) ∧
      LinkedReplay base (logicalAuthority base t n extentT) t events (arbitraryDone t (ordinaryLength n)) ∧
      events.length ≤ 10008 * (m.bytes.size / 128) + 25000 := by
  obtain ⟨_, updateS, updateT, nUpdate⟩ := ordinaryUpdateMatched left right stack input offset size
  obtain ⟨_, startS, startT, nStart⟩ := ordinaryFinalizeMatched left right stack
  obtain ⟨_, markS, markT, nMark⟩ := ordinaryMarkerMatched left right stack size
  obtain ⟨_, padS, padT, nPad⟩ := ordinaryZeroMatched left right stack size
  obtain ⟨_, selectS, selectT, nSelect⟩ := ordinarySelectMatched left right stack
  obtain ⟨_, extraS, extraT, nExtra⟩ := ordinaryExtraBranchMatched left right stack size
  obtain ⟨_, lastS, lastT, nLast⟩ := ordinaryLastMatched left right stack output
  obtain ⟨_, finishS, finishT, nFinish⟩ := ordinaryReturnMatched left right stack
  have updatedS : arbitraryUpdated s (ordinaryLength m) = tailReturned (afterBlocks (updateEntry s)) (tailLength m) :=
    congrArg (tailReturned (afterBlocks (updateEntry s))) (ordinaryTailLength left)
  have updatedT : arbitraryUpdated t (ordinaryLength n) = tailReturned (afterBlocks (updateEntry t)) (tailLength n) :=
    congrArg (tailReturned (afterBlocks (updateEntry t))) (ordinaryTailLength right)
  have frontS := ((updatedS.symm ▸ updateS).append startS).append markS
  have frontT := ((updatedT.symm ▸ updateT).append startT).append markT
  refine ⟨_, (((frontS.append padS).append selectS).append extraS).append (lastS.append finishS),
    (((frontT.append padT).append selectT).append extraT).append (lastT.append finishT), ?_⟩
  simp only [List.length_append]
  omega

end Crypto.SHA512Blocks.X86_64.Caller
